"""Deterministic EEST and synthetic stateless inputs. InputBlob excludes framing."""
import hashlib
from pathlib import Path
import struct
from functools import lru_cache

from layout import DATA, HERE

OUT = HERE / "results"
U = struct.Struct("<I")
Q = struct.Struct("<Q")
MAX_BLOB = (1<<27)-16


@lru_cache(maxsize=1)
def fixtures():
    with (DATA/"inputs/manifest.tsv").open() as f:
        rows=[l.rstrip("\n").split("\t") for l in f]
    assert len(rows)==33614
    assert all(int(r[0].split("_")[0])==i for i,r in enumerate(rows))
    return rows


def path(i):
    return DATA / fixtures()[i][1]


def unpack(p):
    data = p.read_bytes()
    n = Q.unpack_from(data)[0]
    assert len(data)==8+((n+7)//8)*8
    return data[8:8+n]


def write(p, blob):
    with p.open("wb") as f:
        f.write(Q.pack(len(blob)))
        f.write(blob)
        f.write(bytes(-len(blob)%8))


def reader(blob):
    # GasLimit.v follows offsets even on failed SSZ parses.
    def le(i,n):
        return int.from_bytes(blob[i:i+n],"little")
    req=2+le(2,4)
    pl=req+le(req,4)
    return le(pl+412,8),le(pl+420,8)


def relative(b,base,*fields):
    return [base+U.unpack_from(b,base+i)[0] for i in fields]


def offsets(blob):
    req,wit=relative(blob,2,0,4)
    pl,vh,rq=relative(blob,req,0,4,40)
    tx,wd,bal=relative(blob,pl,504,508,528)
    st,cd,hd=relative(blob,wit,0,4,8)
    return req,wit,pl,vh,rq,tx,wd,bal,st,cd,hd


def inspect(b):
    def count(start,end):
        return U.unpack_from(b,start)[0]//4 if end>start else 0
    gas,used=reader(b)
    result=dict(gas=gas,used=used,bytes=len(b),sha256=hashlib.sha256(b).hexdigest())
    try:
        req,wit,pl,vh,rq,tx,wd,bal,st,cd,hd=offsets(b)
        if b[:2]==b"\x15\x01" and 18==req<pl<=(pl+540)<=tx<=wd<=bal<=vh<=rq<wit<st<=cd<=hd<=len(b):
            result.update(ntx=count(tx,wd),txbytes=wd-tx,nwd=(bal-wd)//44,balbytes=vh-bal,
                          requestbytes=wit-rq,witnessbytes=len(b)-wit,nodes=count(st,cd),
                          codes=count(cd,hd),headers=count(hd,len(b)))
    except struct.error:
        pass
    return result


def repeat_list(n,size,seed=0):
    # Variable-size SSZ list with n equal-sized byte strings.
    head=bytearray(n*4)
    for i in range(n):
        U.pack_into(head,i*4,n*4+i*size)
    if size:
        head.extend(bytes([seed%256])*size*n)
    return head


def extend_witness(b,n,size,kind,seed):
    """Preserve the entire payload and all old witness entries."""
    _,wit,_,_,_,_,_,_,st,cd,hd=offsets(b)
    start,end=(st,cd) if kind=="state" else (cd,hd)
    old=U.unpack_from(b,start)[0]//4 if end>start else 0
    extra=n*(4+size)
    assert len(b)+extra<=MAX_BLOB
    buf=bytearray(len(b)+extra)
    buf[:start]=b[:start]
    for i in range(old):
        U.pack_into(buf,start+4*i,U.unpack_from(b,start+4*i)[0]+4*n)
    for i in range(n):
        U.pack_into(buf,start+4*(old+i),end-start+4*n+i*size)
    buf[start+4*(old+n):end+4*n]=b[start+4*old:end]
    if seed and size:
        buf[end+4*n:end+extra]=hashlib.shake_256(str(seed).encode()).digest(size)*n
    buf[end+extra:]=b[end:]
    for i in ([4,8] if kind=="state" else [8]):
        U.pack_into(buf,wit+i,U.unpack_from(b,wit+i)[0]+extra)
    return buf


def synthetic(kind,n,size,seed):
    # SSZ schema 0x1501 with a 540-byte payload header, empty headers
    # witness and a valid offset table. Rejection follows request hashing.
    b=bytearray(62+540)
    b[:2]=b"\x15\x01"
    U.pack_into(b,2,16)
    Q.pack_into(b,10,1)
    U.pack_into(b,18,44)
    Q.pack_into(b,62+412,200_000_000)
    for off in (436,504):
        U.pack_into(b,62+off,540)
    if kind=="tx":
        b.extend(repeat_list(n,size,seed))
    U.pack_into(b,62+508,len(b)-62)
    if kind=="withdraw":
        b.extend(bytes(n*44))
    U.pack_into(b,62+528,len(b)-62)
    if kind=="bal":
        b.extend(bytes(n))
    U.pack_into(b,22,len(b)-18)
    if kind=="hashes":
        b.extend(bytes(32*n))
    U.pack_into(b,58,len(b)-18)
    req=bytearray(20)
    for i,w in enumerate([192,76,116,184,68]):
        U.pack_into(req,4*i,len(req))
        if kind=="req"+str(i):
            req.extend(bytes(n*w))
    b.extend(req)
    U.pack_into(b,6,len(b)-2)
    b.extend(U.pack(12)*3)
    assert len(b)<=MAX_BLOB
    return b


# A recipe is [family, EEST index or -1, element count, element width, seed].
def materialize(recipe):
    kind,idx,n,size,seed=recipe
    if kind=="fixture":
        return unpack(path(idx))
    if kind in ("state","code"):
        return extend_witness(unpack(path(idx)),n,size,kind,seed)
    if kind=="gas":
        b=bytearray(unpack(path(idx)))
        Q.pack_into(b,offsets(b)[2]+412,n)
        return b
    if kind=="short":
        return unpack(path(idx))[:n]
    if kind=="late":
        b=bytearray(unpack(path(idx)))
        # Retain SSZ structure and witness. Change the supplied block hash.
        b[offsets(b)[2]+472]^=1
        return extend_witness(b,n,size,"code",seed)
    if kind in ("tx","bal","withdraw","hashes","req0","req1","req2","req3","req4"):
        return synthetic(kind,n,size,seed)
    raise ValueError(kind)
