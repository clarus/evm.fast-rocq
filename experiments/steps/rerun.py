"""Recreate the search from the saved schedule in a clean results directory.

Pass the original results path as the single argument. Inputs are regenerated
locally, with timings allowed to diverge depending on available CPU throughput.
"""
import json
from pathlib import Path
import subprocess as sp
import sys
import time
from cases import HERE,OUT,DATA
from search import group


def main():
    group()
    old=Path(sys.argv[1]).resolve()
    assert old!=OUT and not (OUT/"cases.jsonl").exists()
    inputs=(old/"followups.jsonl").read_text().splitlines()
    out=DATA/"followups.jsonl"
    if out.exists(): raise FileExistsError("Use a fresh benchmark data directory")
    sp.run([sys.executable,"synthetic.py"],check=True)
    (OUT/"followups.jsonl").write_text("\n".join(inputs)+"\n")
    lanes={}
    for line in (old/"extended.jsonl").read_text().splitlines():
        r=json.loads(line)
        s=r["params"]
        if "initial_traces" in r:
            if s.get("reject"): continue
            s["paired"]=True
        if s["mode"]=="single": name="single"
        elif s["mode"] in ("micro","signatures"): name="micro"
        elif s.get("scalar")==-1: name="zero"
        elif s.get("extra"): name="extra"
        elif s.get("paired"): name="pair"
        elif s.get("system"): name="mixed"
        else: name="users"
        lanes.setdefault(name,[]).append((r["begin"],s))
    plan=[(200,"data",inputs[:4]),(230,"data",inputs[4:11]),(405,"data",inputs[11:16]),
          (3550,"data",inputs[16:22]),(4250,"data",inputs[22:24]),(5960,"data",inputs[24:])]
    for jobs in lanes.values():
        jobs.sort(key=lambda t:t[0])
        plan.append((jobs[0][0],"lane",[json.dumps(s) for t,s in jobs]))
    main=sp.Popen([sys.executable,"search.py"])
    while not (OUT/"progress.jsonl").is_file() or not (OUT/"progress.jsonl").stat().st_size:
        assert main.poll() is None
        time.sleep(.25)
    t0=json.loads((OUT/"progress.jsonl").open().readline())["monotonic"]
    tasks=[sp.Popen([sys.executable,"resources.py","--watch"])]
    for when,kind,args in sorted(plan):
        time.sleep(max(0,t0+when-time.monotonic()))
        if kind=="data":
            with out.open("a") as f: f.write("\n".join(args)+"\n")
        else:
            tasks.append(sp.Popen([sys.executable,"extended.py",*args]))
    assert main.wait()==0
    for p in tasks:
        if p.wait()!=0:
            print("A follow-up did not complete",p.args[1],file=sys.stderr)


if __name__=="__main__":
    main()
