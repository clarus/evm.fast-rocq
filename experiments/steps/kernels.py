"""Static local path costs for four selected compiled functions.

Count only paths from the section entry to a return. Exclude branches to
resource termination and exception stubs. Summarize the two leaf calls within
bls_fp_mul at their ordinary continuations after checking the link setup.
This is a local audit of a fixed ROM, not a proof of the stack or caller.
"""
from collections import Counter
import json
import re
import struct
from layout import HERE,NATIVE,GUEST,ROM
from cases import OUT
from blocks import decode


def inspect_sections():
    rom=ROM.read_bytes()
    layout={name:(int(pc),int(n)) for s,pc,n,name in
            map(str.split,(HERE/"layout.tsv").read_text().splitlines())}
    def raw(pc):
        return struct.unpack_from("<I",rom,NATIVE+pc)[0]
    def check_fn(name):
        start,n=layout[name]
        # tuples = (own steps, calls to mul64x64, calls to bls_fp_sub_raw)
        paths={}
        static=Counter()
        for pc in reversed(range(start,start+n,4)):
            w=raw(pc)
            mnemonic,_,targets=decode(w,pc)
            static[mnemonic]+=1
            if mnemonic=="jalr":
                assert (w>>7)&31==0 and w>>20==0
                paths[pc]={(1,0,0)}
                continue
            successors=[pc+4] if targets is None else targets
            child=None
            if mnemonic=="jal" and successors[0] in (layout["mul64x64"][0],layout["bls_fp_sub_raw"][0]):
                assert name=="bls_fp_mul"
                assert raw(pc-8)==0x97 and raw(pc-4)==0x00c08093 # auipc ra,0; addi ra,ra,12
                child=successors[0]
                successors=[pc+4]
            current=set()
            for dst in successors:
                if dst in (-16,layout["runtime_5"][0]): continue
                assert pc<dst<start+n,(name,pc,dst)
                for cost,muls,subs in paths[dst]:
                    current.add((cost+1,muls+(child==layout["mul64x64"][0]),
                                 subs+(child==layout["bls_fp_sub_raw"][0])))
            paths[pc]=current
        values=sorted(paths[start])
        assert values
        return dict(offset=start,words=n//4,normal=values,static=dict(static))
    records={n:check_fn(n) for n in ("mul64x64","sha256_pair","bls_fp_sub_raw","bls_fp_mul")}
    assert records["mul64x64"]["normal"]==[(61,0,0)]
    assert records["sha256_pair"]["normal"]==[(7474,0,0)]
    sub=records["bls_fp_sub_raw"]["normal"]
    assert len(sub)==1 and sub[0][1:]==(0,0)
    fp=records["bls_fp_mul"]
    assert all((m,s)==(72,1) for _,m,s in fp["normal"])
    fp["inclusive"]=sorted(set(c+61*m+sub[0][0]*s for c,m,s in fp["normal"]))
    return records


def subgroup_order():
    text=GUEST.read_text()
    words=[int(re.search(rf"st bls_c \+ {i}, (-?\d+);",text).group(1))%2**64
           for i in range(1344,1376,8)]
    n=sum(w<<64*i for i,w in enumerate(words))
    assert n.bit_count()==134 and n.bit_length()==255
    return n


def check_counts(r,sections):
    """Check the repeated full-scalar point family, excluding zero controls."""
    fn=r["functions"]
    p=r["params"]
    if p.get("scalar")==-1 or not fn.get("g2_mul"): return
    sizes=([p["pairs"]]*p["active"] if p["mode"]=="single" else
           list(p.get("system",[]))*6+
           [k for n,gas,used,sched in p.get("users",[]) for k in sched*n])
    m=sum(sizes)
    assert fn["pre_bls_g2_msm"][0]==len(sizes)
    assert fn["g2_mul"][0]==2*m
    assert fn["g2_add"][0]==391*m-len(sizes)
    assert fn["g2_double"][0]==509*m+sum(k>=2 for k in sizes)
    if min(sizes)>=2:
        assert fn["fp2_mul"][0]==8224*m-11*len(sizes)
        assert fn["fp2_sqr"][0]==2814*m
        assert fn["bls_fp_mul"][0]==30304*m-24*len(sizes)
    assert 11790*m<=r["gas"]+6*30000000
    assert fn["bls_fp_mul"][0]<=30803*m-26*len(sizes)
    for name in ("mul64x64","bls_fp_sub_raw","sha256_pair","bls_fp_mul"):
        calls,own,total=fn[name]
        paths=sections[name]["normal"]
        assert calls*paths[0][0]<=own<=calls*paths[-1][0],(name,own,calls,paths)
    fp=sections["bls_fp_mul"]
    calls,own,total=fn["bls_fp_mul"]
    assert calls*min(fp["inclusive"])<=total<=calls*max(fp["inclusive"])
    assert total-own==calls*(72*61+sections["bls_fp_sub_raw"]["normal"][0][0])


if __name__=="__main__":
    from dataset import lines
    records=inspect_sections()
    for name,v in records.items(): print(name,v["normal"],v.get("inclusive",""))
    print(hex(subgroup_order()))
    for r in lines("extended"):
        if r["class"]!="unranked": check_counts(r,records)
    (OUT/"kernels.json").write_text(json.dumps(records,indent=2))
