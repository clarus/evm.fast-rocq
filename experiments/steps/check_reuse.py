"""Direct and traced profiles must coincide, including the full host output."""
from calibrate import verify
from cases import HERE,OUT,DATA
import json
import hashlib
import subprocess as sp
from tempfile import TemporaryDirectory


def compare(i,p):
    def one(name):
        out=p/(name+".out")
        row=json.loads(sp.check_output([f"./{name}","--profile","--output",str(out)],
                       cwd=HERE,text=True,input=f"{DATA}/custom/{i}.input\n"))
        verify([row])
        row["output_sha256"]=hashlib.sha256(out.read_bytes()).hexdigest()
        return row
    raw=one("run")
    replay=one("reuse")
    for k in raw.keys()-{"seconds","slow"}:
        assert raw[k]==replay[k],(i,k,raw[k],replay[k])
    return dict(id=i,steps=raw["steps"],class_name=raw["class"],output=raw["output_sha256"],
                direct_s=raw["seconds"],trace_s=replay["seconds"],hits=replay["trace_hits"],
                misses=replay["trace_misses"],steps_reused=replay["trace_steps"])


if __name__=="__main__":
    with TemporaryDirectory(dir=DATA) as td,(OUT/"trace_checks.jsonl").open("w") as f:
        from pathlib import Path
        import sys
        for i in (list(map(int,sys.argv[1:])) or [106,108,107,110]):
            row=compare(i,Path(td))
            print(json.dumps(row),file=f,flush=True)
            print(row,flush=True)
