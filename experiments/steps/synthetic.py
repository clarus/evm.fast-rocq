"""Offline stateless block builder. All payloads are run through the fixed ROM.

The parent state is synthetic. In particular these six system accounts are
not the public network's canonical predeploys. This explores the challenge's
wider input domain, not historical block validation.
"""
import ctypes as ct
from functools import lru_cache
import hashlib
import re
from cases import DATA
from cases import Q,U,offsets,path,unpack,write
from layout import GUEST

lib=ct.CDLL("libcrypto.so.3")
lib.EVP_Q_digest.argtypes=[ct.c_void_p,ct.c_char_p,ct.c_void_p,ct.c_char_p,ct.c_size_t,
                          ct.c_void_p,ct.POINTER(ct.c_size_t)]
lib.EVP_Q_digest.restype=ct.c_int


def keccak(x):
    out=ct.create_string_buffer(32)
    n=ct.c_size_t()
    if lib.EVP_Q_digest(None,b"KECCAK-256",None,bytes(x),len(x),out,ct.byref(n))!=1 or n.value!=32:
        raise RuntimeError("Need OpenSSL with KECCAK-256 support")
    return out.raw


def be(x):
    return x.to_bytes((x.bit_length()+7)//8,"big")


def encode(x):
    if isinstance(x,int):
        x=be(x)
    islist=isinstance(x,(list,tuple))
    buf=b"".join(map(encode,x)) if islist else bytes(x)
    if not islist and len(buf)==1 and buf[0]<128: return buf
    prefix=192 if islist else 128
    if len(buf)<56: return bytes([prefix+len(buf)])+buf
    length=be(len(buf))
    return bytes([prefix+55+len(length)])+length+buf


def rlp_fields(raw):
    # The fixture parent and legacy transaction are flat RLP lists.
    assert raw[0]>=248
    fields=[]
    off=1+raw[0]-247
    while off<len(raw):
        lead=raw[off]
        assert lead<192
        if lead<128:
            off+=1
            fields.append(bytes([lead]))
            continue
        off+=1
        n=lead-128
        if n>55:
            count=n-55
            n=int.from_bytes(raw[off:off+count],"big")
            off+=count
        fields.append(raw[off:off+n])
        off+=n
    assert encode(fields)==raw
    return fields


def trie(rows):
    """Hexary trie from raw key bytes and encoded values. Include hashed nodes."""
    if not rows: return keccak(encode(b"")),[]
    nodes=[]
    def visit(items,depth):
        def compact(path,leaf):
            flags=2*leaf+(len(path)%2)
            return bytes.fromhex(str(flags)+("" if len(path)%2 else "0")+path)
        if len(items)==1:
            k,v=items[0]
            node=[compact(k[depth:],True),v]
        else:
            i=depth
            while i<len(items[0][0]) and all(k[i:i+1]==items[0][0][i] for k,v in items):
                i+=1
            if i>depth:
                node=[compact(items[0][0][depth:i],False),visit(items,i)]
            else:
                node=[b""]*17
                for j in range(16):
                    group=[(k,v) for k,v in items if k[depth:depth+1]==f"{j:x}"]
                    if group: node[j]=visit(group,depth+1)
                for k,v in items:
                    if len(k)==depth: node[16]=v
        b=encode(node)
        if depth==0 or len(b)>=32:
            nodes.append(b)
            return keccak(b)
        return node
    assert len(set(k for k,v in rows))==len(rows)
    root=visit([(k.hex(),v) for k,v in rows],0)
    return root,nodes


EMPTY=trie([])[0]
ZERO=bytes(32)
PRECOMPILE=(14).to_bytes(20,"big")


def variable(items):
    pos=4*len(items)
    words=[]
    for b in items:
        words.append(U.pack(pos))
        pos+=len(b)
    return b"".join(words+items)


@lru_cache(maxsize=1)
def addresses():
    words=re.findall(r"^  addr_from_words\(\w+_address, (\d+), (-?\d+), (-?\d+)\);",GUEST.read_text(),re.M)
    assert len(words)==7
    return [b"".join((int(v)%(1<<(8*w))).to_bytes(w,"big") for v,w in zip(row,(4,8,8)))
            for row in words[:6]]


def push(x):
    raw=be(x)
    assert len(raw)<=32
    return bytes([95+len(raw)])+raw


def msm_code(k,scalar=None):
    """Copy one EEST point/scalar pair, double the memory buffer to k pairs,
    STATICCALL the G2 MSM precompile, and require success. No storage writes."""
    if not k: return b"\x00"
    fixture=unpack(path(29578))
    _,_,_,_,_,tx,end,*_=offsets(fixture)
    payload=rlp_fields(fixture[tx+4:end])[5]
    pair=payload[:288]
    assert payload==pair*129
    if scalar is not None: pair=pair[:256]+scalar.to_bytes(32,"big")
    p=bytearray(push(288)+b"\x61\x00\x00"+push(0)+b"\x39")
    n=1
    while n<k:
        p+=push(min(n,k-n)*288)+push(0)+push(n*288)+b"\x5e"
        n*=2
    p+=push(0)+push(0)+push(k*288)+push(0)+push(14)+b"\x5a\xfa"
    # If successful skip the revert. Hard-failure of a checked system
    # transaction would reject this candidate.
    p+=push(len(p)+6)+b"\x57\x5f\x5f\xfd\x5b\x00" if len(p)+6<256 else b""
    assert 0<len(p)<256 and p.endswith(b"\x5b\x00")
    p[4:6]=len(p).to_bytes(2,"big")
    return bytes(p)+pair


def header(blob,state,bal,txroot=EMPTY,rcroot=EMPTY,used=0,limit=120_000_000,post=None):
    # EEST case 818 provides a linked parent and the other fork constants.
    _,_,_,_,_,_,_,_,_,_,hd=offsets(blob)
    parent=rlp_fields(blob[hd+4:])
    parent[3]=state
    parent[9]=be(limit)
    parent=encode(parent)
    raw=bytearray(blob[62:62+540])
    raw[:32]=keccak(parent)
    if post is None: post=state
    raw[52:84]=post
    raw[84:116]=rcroot
    raw[116:372]=bytes(256)
    Q.pack_into(raw,412,limit)
    Q.pack_into(raw,420,used)
    for off in (436,504,508,528):
        U.pack_into(raw,off,540)
    beacon=blob[26:58]
    fields=[raw[:32],keccak(b"\xc0"),raw[32:52],post,txroot,rcroot,bytes(256),
            0,1,limit,used,12,b"",raw[372:404],bytes(8),7,EMPTY,0,0,
            beacon,hashlib.sha256(b"").digest(),keccak(bal),0]
    raw[472:504]=keccak(encode(fields))
    return raw,beacon,parent


def assemble(raw,beacon,parent,nodes,codes,bal,txs=()):
    data=variable(list(txs))
    for pos in (508,528): U.pack_into(raw,pos,540+len(data))
    pl=bytes(raw)+data+bal
    rq=U.pack(20)*5
    req=U.pack(44)+U.pack(44+len(pl))+beacon+U.pack(44+len(pl))+pl+rq
    st,cd,hd=variable(nodes),variable(codes),variable([parent])
    wit=U.pack(12)+U.pack(12+len(st))+U.pack(12+len(st)+len(cd))+st+cd+hd
    return b"\x15\x01"+U.pack(16)+U.pack(16+len(req))+Q.pack(1)+req+wit


def block(k,active=6,scalar=None,reject=False,include_pre=True):
    blob=unpack(path(818))
    programs=[msm_code(k,scalar) if i<active else b"\x00" for i in range(6)]
    addrs=addresses()
    state,nodes=trie([(keccak(a),encode([1,0,EMPTY,keccak(p)])) for a,p in zip(addrs,programs)])
    touched=addrs+([PRECOMPILE] if k and include_pre else [])
    bal=encode([[a,[],[],[],[],[]] for a in sorted(touched)])
    if reject: bal=encode([])
    raw,beacon,parent=header(blob,state,bal)
    return assemble(raw,beacon,parent,nodes,list(dict.fromkeys(programs)),bal)


def save(idx,b):
    f=DATA/"custom"/f"{idx}.input"
    f.parent.mkdir(exist_ok=True)
    write(f,b)
    return f


FULL=(1<<256)-1
DIRECT={
    100:(0,0),101:(1,1),102:(1,1,None,False,False),103:(1,6),
    104:(1,1,0),105:(1,1,FULL),106:(8,1,FULL),107:(8,6,FULL),
    108:(2,6,None,True),109:(64,1,FULL),110:(128,1,FULL),
    111:(129,1,FULL),112:(1280,6,FULL),113:(1200,6,FULL,True),
    114:(380,6,FULL),115:(350,6,FULL,True)
}

if __name__=="__main__":
    for j,args in DIRECT.items():
        print(save(j,block(*args)))
