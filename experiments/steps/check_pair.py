"""Independent check of the cross-block cache with small complete G2 calls."""
import hashlib
import json
from pathlib import Path
import subprocess as sp
from tempfile import TemporaryDirectory
from cases import HERE,OUT,DATA,write
from check_cpu import cpu
from combined import combined
from calibrate import verify
from search import group


def main():
    group()
    with TemporaryDirectory(dir=DATA) as td,(OUT/"pair_checks.jsonl").open("w") as log:
        f=Path(td)/"test.input"
        src=Path(td)/"direct.out"
        dst=Path(td)/"pair.out"
        with sp.Popen(["./pair","--profile","--output",str(dst)],stdin=sp.PIPE,
                      stdout=sp.PIPE,cwd=HERE,text=True) as p:
            for reject in (False,True):
                buf=combined(users=[[1,90000,37695,[1]]],reject=reject)
                write(f,buf)
                raw=json.loads(sp.check_output(["./run","--profile","--output",str(src)],
                                               cwd=HERE,input=str(f)+"\n",text=True))
                p.stdin.write(str(f)+"\n")
                p.stdin.flush()
                row=json.loads(p.stdout.readline())
                for k in raw.keys()-{"seconds","slow"}:
                    assert raw[k]==row[k],k
                verify([raw,row])
                assert row["trace_hits"]==2*reject
                assert row["trace_misses"]==2*(not reject)
                steps,stop,output=cpu(f)
                assert steps==row["steps"] and stop==64
                assert src.read_bytes()==dst.read_bytes()==output
                rec=dict(reject=reject,steps=steps,output_sha256=hashlib.sha256(output).hexdigest(),
                         sha256=hashlib.sha256(buf).hexdigest(),hits=row["trace_hits"],
                         misses=row["trace_misses"])
                print(json.dumps(rec),file=log,flush=True)
                print(rec,flush=True)
            p.stdin.close()


if __name__=="__main__":
    main()
