"""Final consistency checks across the independent layers and timelines."""
import csv
import hashlib
import gzip
import json
import struct
from pathlib import Path
from cases import HERE,OUT,DATA
from dataset import lines,CLASSES,PHASES,csvfile
from combined import gas_cost
from kernels import inspect_sections,check_counts


def check_archives(summary):
    dest=HERE/"winners"
    for key,r in summary["best"].items():
        if key.startswith("followup"): continue
        assert json.loads((dest/(key+".json")).read_text())==r
        f=dest/(key+".input")
        stream=open if f.exists() else gzip.open
        if not f.exists(): f=Path(str(f)+".gz")
        with stream(f,"rb") as src:
            length=struct.unpack("<Q",src.read(8))[0]
            assert length==r["bytes"]
            digest=hashlib.sha256()
            remaining=length
            while remaining:
                data=src.read(min(remaining,1<<20))
                assert data
                digest.update(data)
                remaining-=len(data)
            assert src.read()==bytes(-length%8)
            assert digest.hexdigest()==r["sha256"]
        if "output_sha256" in r:
            buf=gzip.decompress((dest/(key+".output.gz")).read_bytes())
            assert len(buf)==65536 and buf[:80].hex()==r["out"]
            assert hashlib.sha256(buf).hexdigest()==r["output_sha256"]


def split_gas(r):
    p=r["params"]
    nsystem=sum(p["system"])*6
    system,held=gas_cost(p["system"],True)
    assert system+held<=30000000
    regular=nuser=0
    for cnt,limit,charged,schedule in p["users"]:
        assert 0<limit<=16777216
        gas,reserve=gas_cost(schedule)
        assert charged==gas and limit>=gas+reserve
        for _ in range(cnt):
            assert regular+limit<=r["gas"]
            regular+=gas
            nuser+=sum(schedule)
    assert regular==r["used"]
    pairs=nuser+nsystem
    calls=len(p["system"])*6+sum(n*len(s) for n,_,_,s in p["users"])
    assert r["functions"]["pre_bls_g2_msm"][0]==calls
    assert r["functions"]["g2_mul"][0]==2*pairs
    assert 2*pairs==r["trace_hits"]+r["trace_misses"]
    assert r["ops"]["250"][0]==calls
    assert 11790*pairs<=system*6+regular
    return dict(system_pairs=nsystem,user_pairs=nuser,pairs=pairs,msm_calls=calls,
                regular=regular,system_per_call=system,
                charged_precompile=pairs*11790,framing=regular+6*system-pairs*11790)


def audit():
    s=json.loads((OUT/"summary.json").read_text())
    check_archives(s)
    assert s["last"]["event"]=="stop" and s["last"]["elapsed"]>=7200
    assert s["start"]["duration"]==7200
    assert not s["errors"] and s["counts"]["unmatched_profiles"]==0
    assert s["counts"]["prefix_match"]+s["counts"]["fixture_excluded"]==33614
    assert s["last"]["counts"]["halt"]==s["counts"]["direct_halt"]
    assert all(int(r["memory.max"])<=9500000000 and r["memory.swap.max"]=="0"
               and r["events"]["oom"]==0 and r["peak"]<10**10 for r in lines("memory"))
    a,b=[s["best"]["overall_"+k] for k in CLASSES]
    assert a["status"]==b["status"]=="halt"
    assert a["out"][64:66]=="01" and b["out"][64:66]=="00" and b["out"][140:142]=="76"
    assert a["steps"]+54==b["steps"]
    assert a["params"]|dict(reject=True)==b["params"]
    assert a["bytes"]==b["bytes"] and a["used"]==b["used"]
    assert a["ops"]==b["ops"]
    assert {k:b["phase"][k]-a["phase"][k] for k in PHASES if a["phase"][k]!=b["phase"][k]}=={
        "init":81,"validation":-27}
    assert b["functions"]["runtime_5"][1]==81
    with (OUT/"merkle.csv").open() as merkle:
        rows=list(csv.DictReader(merkle))
        assert len(rows)==112
        for r in rows:
            assert int(r["observed_total"])==int(r["baseline_calls"])+int(r["predicted_extra"])
            assert int(r["own_steps"])==7474*int(r["observed_total"])
    sections=inspect_sections()
    for r in lines("extended"):
        assert r["class"] in CLASSES
        check_counts(r,sections)
        if r["params"].get("system") and r["params"].get("scalar")!=-1:
            split_gas(r)
    gas=split_gas(a)
    for r in lines("large_checks"):
        assert sum(r["phase"].values())==r["steps"]==sum(r["isa"].values())
        assert sum(v[1] for v in r["functions"].values())==r["steps"]
    raw=list(lines("large_checks"))
    for cls in CLASSES:
        top=s["best"]["direct_"+cls]
        assert any(r["steps"]==top["steps"] and r["sha256"]==top["sha256"] for r in raw)
    src={r["sha256"]:r for r in lines("source_checks")}
    assert len(list(lines("source_checks")))==17
    for r in src.values(): assert r["events"]==r["mmio"]
    for r in list(lines("cpu_checks"))+list(lines("pair_checks")):
        if "sha256" in r:
            x=src[r["sha256"]]
        else:
            x=next((x for x in src.values() if x["recipe"]==r["recipe"]),None)
            if x is None: continue
        assert x["steps"]==r["steps"] and x["output_sha256"]==r["output_sha256"]
    fn=a["functions"]
    csvfile("hot_functions.csv",(dict(function=name,calls=calls,own=own,inclusive=total,
                                       own_percent=100*own/a["steps"],inclusive_percent=100*total/a["steps"])
           for name,(calls,own,total) in sorted(fn.items(),key=lambda x:-x[1][1])))
    csvfile("instructions.csv",(dict(instruction=name,count=count,percent=100*count/a["steps"])
                               for name,count in sorted(a["isa"].items(),key=lambda x:-x[1])))
    print("All checks passed.")
    print("Pair",a["steps"],b["steps"],"gas and calls",gas)
    d=dict(gas=gas,field_calls=fn["bls_fp_mul"][0],field_steps=fn["bls_fp_mul"][2],
           residual=a["steps"]-fn["bls_fp_mul"][2],calibration_count=len(json.loads(
           (OUT/"calibration.json").read_text())),checks={name:len(list(lines(name))) for name in
           ("source_checks","cpu_checks","pair_checks","trace_checks","large_checks")})
    (OUT/"audit.json").write_text(json.dumps(d,indent=2))


if __name__=="__main__":
    audit()
