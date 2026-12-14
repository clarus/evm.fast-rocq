"""Profile the large direct trials again with trace reuse and compare inner counts."""
import hashlib
import json
from pathlib import Path
import subprocess as sp
from tempfile import TemporaryDirectory
from calibrate import verify
from dataset import lines,OUT,DATA,construct,write
from search import group


def main():
    group()
    path=OUT/"large_checks.jsonl"
    finished={r["recipe"][1] for r in lines("large_checks")} if path.exists() else set()
    jobs={i for i in range(112,116)}-finished
    records=[r for r in lines("cases") if r["recipe"][0]=="external" and
             r["recipe"][1] in jobs and r["class"]!="unranked"]
    with TemporaryDirectory(dir=DATA) as td,path.open("a") as log:
        f=Path(td)/"test.input"
        out=Path(td)/"verify.out"
        for r in records:
            b=construct(r)
            assert hashlib.sha256(b).hexdigest()==r["sha256"]
            write(f,b)
            row=json.loads(sp.check_output(["./reuse","--profile","--output",str(out)],text=True,
                                          input=str(f)+"\n"))
            verify([row])
            for k in row.keys()&r.keys()-{"seconds","slow"}:
                assert r[k]==row[k],k
            row.update(recipe=r["recipe"],sha256=r["sha256"],direct_seconds=r["seconds"],
                       output_sha256=hashlib.sha256(out.read_bytes()).hexdigest())
            print(json.dumps(row,separators=(",",":")),file=log,flush=True)
            print(r["recipe"],r["steps"],row["trace_misses"],row["trace_hits"],flush=True)


if __name__=="__main__":
    main()
