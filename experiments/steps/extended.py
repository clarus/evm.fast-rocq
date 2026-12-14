"""Follow-up campaign. Only complete executions within the original time window rank."""
import hashlib
import select
import json
from pathlib import Path
import subprocess as sp
import sys
import time
from cases import HERE,OUT,DATA,inspect,write
from synthetic import FULL,block
from search import group,usage
from calibrate import verify


def produce(params):
    mode=params["mode"]
    if mode=="single":
        return block(params["pairs"],params["active"],FULL,params["reject"])
    from combined import combined
    return combined(**{k:v for k,v in params.items() if k!="mode"})


def execute(spec,pool=None):
    t0=json.loads((OUT/"progress.jsonl").open().readline())["monotonic"]
    start=time.monotonic()
    assert 0<start-t0<7200
    cg=group()
    info=dict(params=spec,begin=start-t0)
    b=produce(spec)
    ident=spec["id"] if "id" in spec else hashlib.sha256(b).hexdigest()[:14]
    info.update(inspect(b))
    f=DATA/"custom"/f"{ident}.input"
    write(f,b)
    out=f.with_suffix(".out") if pool is None else pool[1]
    left=t0+7200-time.monotonic()
    if left>0:
        try:
            if pool is None:
                row=json.loads(sp.check_output(["./reuse","--profile","--output",str(out)],cwd=HERE,
                                       input=str(f)+"\n",text=True,timeout=left))
            else:
                p=pool[0]
                p.stdin.write(str(f)+"\n")
                p.stdin.flush()
                if not select.select([p.stdout],[],[],left)[0]:
                    p.terminate()
                    raise sp.TimeoutExpired("paired replay",left)
                row=json.loads(p.stdout.readline())
                f.with_suffix(".out").write_bytes(out.read_bytes())
            verify([row])
            assert row["gas"]==info["gas"] and row["bytes"]==info["bytes"]
            assert row["unmatched"]==0 and row["status"] in ("halt","trap")
            row["output_sha256"]=hashlib.sha256(out.read_bytes()).hexdigest()
        except (sp.SubprocessError,AssertionError) as e:
            row={"class":"unranked","status":"error","error":str(e),"steps":0}
    else:
        row={"class":"unranked","status":"limit","steps":0}
    info.update(row,ident=ident,elapsed=time.monotonic()-t0,usage=usage(cg))
    if info["elapsed"]>7200: info["class"]="unranked"
    with (OUT/"extended.jsonl").open("a") as log:
        print(json.dumps(info,separators=(",",":")),file=log)
    print(spec,info["class"],row["steps"],row.get("trace_misses"),row.get("seconds"),flush=True)


def paired(spec):
    from tempfile import TemporaryDirectory
    with TemporaryDirectory(dir=DATA) as td:
        out=Path(td)/"output.bin"
        with sp.Popen(["./pair","--profile","--output",str(out)],stdin=sp.PIPE,stdout=sp.PIPE,
                      cwd=HERE,text=True) as p:
            try:
                for reject in (False,True):
                    execute(dict(spec,reject=reject),(p,out))
                    if p.poll() is not None: break
            finally:
                p.stdin.close()
                try:
                    p.wait(timeout=10)
                except sp.TimeoutExpired:
                    p.terminate()


if __name__=="__main__":
    for raw in sys.argv[1:]:
        options=json.loads(raw)
        if options.pop("paired",False): paired(options)
        else: execute(options)
