"""Independent execution of the extracted Pancake evaluator on tractable examples."""
import os
import hashlib
import json
from pathlib import Path
import re
import subprocess as sp
from tempfile import TemporaryDirectory
from cases import HERE,OUT,DATA,materialize,write
from synthetic import DIRECT,block
from combined import combined
from search import group

exe=DATA/"source-model/_build/default/tools/eest-runner/src/eest_runner.exe"
tests=[("fixture",i,0,0,0) for i in (2801,818,4370)]
tests.extend(("tx",-1,n,1,1) for n in (0,1,5,21,85))
tests.extend((s,818,64,136,1) for s in ("state","code","late"))
tests.extend([("external",100,0,0,0),("user",0,0,0,0),("fixture",0,0,0,0),
              ("external",104,0,0,0),("user",1,0,0,0),("user",1,0,0,1)])


def blob(r):
    if r[0]=="external": return block(*DIRECT[r[1]])
    if r[0]=="user":
        return combined(users=[[1,90000,37695,[1]]] if r[1] else [[1,30000,15000,[]]],
                        reject=bool(r[4]))
    return materialize(r)


def main():
    group()
    assert exe.exists()
    with TemporaryDirectory(dir=DATA) as td,(OUT/"source_checks.jsonl").open("w") as log:
        f=Path(td)/"test.input"
        src=Path(td)/"pan.out"
        dst=Path(td)/"rv.out"
        for r in tests:
            b=blob(r)
            write(f,b)
            row=json.loads(sp.check_output(["./run","--output",str(dst)],input=str(f)+"\n",
                                            text=True,cwd=HERE))
            proc=sp.run([exe,f,src],env={**os.environ,"SPIKE_OUTPUT_LEN":"65536"},
                        capture_output=True,text=True,timeout=1400)
            assert proc.returncode==0 and row["status"]=="halt",proc.stderr
            assert src.read_bytes()==dst.read_bytes() and src.stat().st_size==65536,r
            clock,events,secs=re.search(r"clock=(\d+) events=(\d+) secs=([\d.]+)",proc.stderr).groups()
            rec=dict(recipe=r,sha256=hashlib.sha256(b).hexdigest(),steps=row["steps"],
                     outcome=row["class"],clock=int(clock),events=int(events),
                     mmio=row["mmio"],seconds=float(secs),
                     output_sha256=hashlib.sha256(src.read_bytes()).hexdigest())
            print(json.dumps(rec),file=log,flush=True)
            print(r,clock,events,secs,row["steps"],row["mmio"],flush=True)


if __name__=="__main__":
    main()
