"""Read the append-only trials and export ranked inputs without changing the logs."""
from collections import Counter
import csv
import gzip
import hashlib
import json
from pathlib import Path
from cases import HERE,OUT,DATA,materialize,fixtures,write
from layout import ROM
from synthetic import DIRECT,block
from extended import produce

PHASES=("boot","init","copy","ssz","hash_tree","validation","witness","transaction",
        "signature","evm","precompile","finalize","output","unknown")
CLASSES=("accepted","rejected")


def lines(name):
    p=OUT/(name+".jsonl")
    if p.exists(): f=p.open()
    else: f=gzip.open(str(p)+".gz","rt")
    with f:
        for line in f:
            if line.endswith("\n"):
                yield json.loads(line)


def trials():
    yield from lines("cases")
    yield from lines("extended")


def family(r):
    if "recipe" in r: return r["recipe"][0]
    return r["params"]["mode"]


def spec(r):
    return r.get("recipe",r.get("params"))


def construct(r):
    if "params" in r: return produce(r["params"])
    kind,i,*_=r["recipe"]
    if kind=="external": return block(*DIRECT[i])
    return materialize(r["recipe"])


def csvfile(name,rows):
    rows=iter(rows)
    first=next(rows)
    with (OUT/name).open("w") as f:
        writer=csv.DictWriter(f,fieldnames=first.keys())
        writer.writeheader()
        writer.writerow(first)
        writer.writerows(rows)


def g2pairs(row):
    counts=row.get("functions",{}).get("g2_mul",[0])
    if counts[0]:
        assert counts[0]%2==0
        return counts[0]//2
    return 0


def summarize(final=True):
    counts=Counter()
    best={}
    fbest={}
    types=Counter()
    errors=[]
    unique={c:set() for c in CLASSES}
    included=set()
    td=Counter()
    seen_fixture=set()
    totals=Counter()
    unmatched=0
    progress=list(lines("progress"))
    start=progress[0]
    assert start["rom"]==hashlib.sha256(ROM.read_bytes()).hexdigest()
    if final:
        assert progress[-1]["event"]=="stop" and progress[-1]["elapsed"]>=7200
    for r in trials():
        f=family(r)
        cls=r["class"]
        track="direct" if "recipe" in r else "followup"
        counts[track+"_"+cls]+=1
        counts[track+"_"+r["status"]]+=1
        if r.get("unmatched",0): unmatched+=1
        if r.get("matches") is False: counts["prefix_mismatch"]+=1
        if r.get("status")=="error" or r.get("matches") is False: errors.append(spec(r))
        if f=="fixture":
            seen_fixture.add(r["recipe"][1])
            counts["fixture_"+cls]+=1
            if r.get("matches"): counts["prefix_match"]+=1
            if r["status"]=="gas_excluded": counts["fixture_excluded"]+=1
        if cls=="unranked": continue
        assert cls in CLASSES and r["gas"]<=200000000 and 0<=r["begin"]<=r["elapsed"]<=7200
        assert sum(r["phase"].values())==r["steps"] and all(p in PHASES for p in r["phase"])
        assert r["status"] in ("success","halt") or r["status"]=="trap" and r["trap"] not in (1,6,7)
        assert (r["status"]!="trap" and r["out"][64:66]=="01")==(cls=="accepted")
        if f=="fixture": assert r["matches"]
        unique[cls].add(r["sha256"])
        if "params" in r:
            assert sum(r["isa"].values())==r["steps"]
            assert sum(v[1] for v in r["functions"].values())==r["steps"]
        pools=["overall",track]
        if f=="fixture":
            pools.append("fixture")
            if r["sha256"] not in included:
                included.add(r["sha256"])
                for p in PHASES: td[p]+=r["phase"][p]
                td["steps"]+=r["steps"]
                td["count"]+=1
        if f in ("tx","bal","withdraw","req0","req1","req2","req3","req4","hashes"):
            pools.append("envelope")
        if "params" in r and not r["params"].get("users") or f=="external":
            pools.append("system")
        for pool in pools:
            key=pool+"_"+cls
            if r["steps"]>best.get(key,{}).get("steps",0): best[key]=r
        key=(f,cls)
        totals[key]+=r["steps"]
        types[key]+=1
        if r["steps"]>fbest.get(key,{}).get("steps",0): fbest[key]=r
    fs=fixtures()
    counts["fixture_attempts"]=len(seen_fixture)
    counts["fixture_total"]=len(fs)
    counts["unmatched_profiles"]=unmatched
    counts.update({"unique_"+k:len(v) for k,v in unique.items()})
    mem=list(lines("memory"))[-1]
    result=dict(counts=dict(counts),errors=errors,fixture_totals=dict(td),memory=mem,
                start=start,last=progress[-1],best=best)
    if final:
        assert mem["peak"]<10000000000 and not mem["events"]["oom"]
        (OUT/"summary.json").write_text(json.dumps(result,indent=2))
        csvfile("by_family.csv",(
            dict(family=k[0],outcome=k[1],trials=types[k],total_steps=totals[k],steps=r["steps"],
                 spec=json.dumps(spec(r)),gas_limit=r["gas"],gas_used_field=r["used"],
                 blob_bytes=r["bytes"],sha256=r["sha256"],**r["phase"])
            for k,r in sorted(fbest.items())))
        csvfile("records.csv",(
            dict(pool=k,steps=r["steps"],spec=json.dumps(spec(r)),elapsed_s=r["elapsed"],
                 gas_limit=r["gas"],gas_used_field=r["used"],blob_bytes=r["bytes"],
                 sha256=r["sha256"],**r["phase"]) for k,r in sorted(best.items())))
        csvfile("fixtures.csv",(
            dict(index=i,label=fs[i][0],origin=fs[i][6],outcome=c,steps=best["fixture_"+c]["steps"])
            for c in CLASSES for i in [best["fixture_"+c]["recipe"][1]]))
        export(best)
    return result


def export(best):
    dest=HERE/"winners"
    dest.mkdir(exist_ok=True)
    for k,r in best.items():
        if k.startswith("followup"): continue
        b=construct(r)
        assert len(b)==r["bytes"] and hashlib.sha256(b).hexdigest()==r["sha256"]
        if len(b)<2**20:
            write(dest/(k+".input"),b)
        else:
            from cases import Q
            data=Q.pack(len(b))+b+bytes(-len(b)%8)
            (dest/(k+".input.gz")).write_bytes(gzip.compress(data,compresslevel=3,mtime=0))
        out=DATA/"custom"/(r.get("ident","none")+".out")
        if out.exists():
            buf=out.read_bytes()
            assert hashlib.sha256(buf).hexdigest()==r["output_sha256"]
            (dest/(k+".output.gz")).write_bytes(gzip.compress(buf,mtime=0))
        (dest/(k+".json")).write_text(json.dumps(r,indent=2))


if __name__=="__main__":
    import sys
    s=summarize("--preview" not in sys.argv)
    print(s["counts"])
    for k,r in sorted(s["best"].items()):
        print(k,r["steps"],str(spec(r))[:76])
