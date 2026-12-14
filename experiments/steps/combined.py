"""Synthetic stateless tests with known pre/post tries and local fixture signatures.

Only the public test scalar 1 is used. There is no wallet or RPC interface.
A schedule is a list of input lengths for the successive G2 calls in one
frame. All calls see the same repeated point from EEST #29578.
"""
from functools import lru_cache
import hashlib
from cases import path,unpack,extend_witness
from synthetic import (FULL,PRECOMPILE,EMPTY,addresses,keccak,encode,trie,
                       msm_code,push,header,assemble)

P=2**256-2**32-977
N=0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G=(0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
   0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
SENDER=keccak(b''.join(a.to_bytes(32,"big") for a in G))[-20:]
FUNDS=10**18
PRICE=7


def add(a,b):
    if a is None: return b
    x,y=a
    u,v=b
    m=(3*x*x*pow(2*y,-1,P) if a==b else (v-y)*pow(u-x,-1,P))%P
    t=(m*m-x-u)%P
    return t,(m*(x-t)-y)%P


@lru_cache(maxsize=256)
def test_tx(i,to,gas):
    body=[i,PRICE,gas,to,0,b""]
    h=keccak(encode(body+[1,0,0]))
    k=int.from_bytes(hashlib.sha256(b"offline tests only"+h).digest(),"big")%(N-1)+1
    r=None
    for bit in bin(k)[2:]:
        r=add(r,r)
        if bit=="1": r=add(r,G)
    x,y=r
    assert x<N
    s=(int.from_bytes(h,"big")+x)*pow(k,-1,N)%N
    parity=y&1
    if 2*s>N:
        parity^=1
        s=N-s
    return encode(body+[37+parity,x,s])


def code(schedule,burn=False,scalar=FULL):
    if not schedule: return b"\xfe" if burn else b"\x00"
    k=max(schedule)
    assert min(schedule)>0
    # -1 is the inexpensive all-zero pair for exercising gas boundaries
    # and trie generation without skipping any guest code.
    pair=bytes(288) if scalar==-1 else msm_code(1,scalar)[-288:]
    p=bytearray(push(288)+b"\x61\x00\x00"+push(0)+b"\x39")
    n=1
    while n<k:
        p+=push(min(n,k-n)*288)+push(0)+push(n*288)+b"\x5e"
        n*=2
    labels=[]
    for size in schedule:
        p+=push(0)+push(0)+push(size*288)+push(0)+push(14)+b"\x5a\xfa"
        # Continue only after a successful STATICCALL.
        p+=b"\x15\x61\x00\x00\x57"
        labels.append(len(p)-3)
    p+=b"\xfe" if burn else b"\x00"
    for off in labels:
        p[off:off+2]=len(p).to_bytes(2,"big")
    p+=b"\x5b\xfe"
    p[4:6]=len(p).to_bytes(2,"big")
    return bytes(p)+pair


def gas_cost(schedule,system=False):
    """Total regular gas through STOP and remaining gas needed to forward
    the last call under the 63/64 rule. Only calibrated discount tiers."""
    intrinsic=0 if system else 15000
    if not schedule: return intrinsic,0
    k=max(schedule)
    assert min(schedule)>0 and all(n in (1,2) or n>=127 for n in schedule)
    def price(n):
        return n*(22500 if n<=2 else 11790)
    copies=1+(k-1).bit_length()
    buf=54*k+(9*k)**2//512+11*copies
    used=intrinsic+buf+sum(price(n)+130 for n in schedule)+(2900 if system else 0)
    return used,(price(schedule[-1])-1)//63-16


def combined(system=(),users=(),burn=False,reject=False,extra=None,scalar=FULL,
             coin=True,limit=200_000_000,micro=None):
    """users entries are [repetitions, gas limit, gas charged, schedule]."""
    blob=unpack(path(818))
    programs={a:code(system,scalar=scalar) for a in addresses()}
    txs=[]
    receipts=[]
    running=0
    balances=[]
    nonces=[]
    touched=set(programs)
    if system: touched.add(PRECOMPILE)
    for slot,(times,gas,used,schedule) in enumerate(users):
        receiver=(0x12340000+slot).to_bytes(20,"big")
        programs[receiver]=code(schedule,burn,scalar)
        if micro:
            from micro import program
            assert burn and not schedule
            programs[receiver]=program(*micro)
        touched.update((SENDER,receiver))
        if coin: touched.add(blob[94:114])
        if schedule: touched.add(PRECOMPILE)
        for _ in range(times):
            i=len(txs)
            txs.append(test_tx(i,receiver,gas))
            running+=used
            receipts.append(encode([int(not burn),running,bytes(256),[]]))
            balances.append([i+1,FUNDS-PRICE*running])
            nonces.append([i+1,i+1])
    accounts=[(keccak(a),encode([1,0,EMPTY,keccak(p)])) for a,p in programs.items()]
    def state(tx_count,cost):
        accs=accounts.copy()
        if txs:
            accs.append((keccak(SENDER),encode([tx_count,FUNDS-PRICE*cost,EMPTY,keccak(b"")])))
        return trie(accs)
    pre,nodes=state(0,0)
    post,_=state(len(txs),running)
    bal=encode([[a,[],[],balances if a==SENDER else [],nonces if a==SENDER else [],[]]
                for a in sorted(touched)])
    # Keep the byte length constant in the late reject, including its access list.
    if reject: bal=bal[:-1]+bytes([bal[-1]^1])
    txroot=trie([(encode(i),v) for i,v in enumerate(txs)])[0]
    rcroot=trie([(encode(i),v) for i,v in enumerate(receipts)])[0]
    raw,beacon,parent=header(blob,pre,bal,txroot,rcroot,running,limit,post)
    result=assemble(raw,beacon,parent,nodes,list(dict.fromkeys(programs.values())),bal,txs)
    if extra:
        n,w,seed=extra
        result=extend_witness(result,n,w,"code",seed)
    return result
