"""Differential checks before the search. No score or certificate is inferred."""
import json
import subprocess as sp
from tempfile import TemporaryDirectory
from cases import HERE,OUT,DATA,fixtures,materialize,write,inspect


def batch(paths,*args):
    run=sp.run(["./run",*args],cwd=HERE,text=True,input="".join(str(p)+"\n" for p in paths),
               stdout=sp.PIPE,check=True)
    records=[json.loads(line) for line in run.stdout.splitlines()]
    assert len(records)==len(paths)
    return records


def verify(records):
    for row in records:
        n=row["steps"]
        assert sum(row["phase"].values())==n
        assert sum(c[1] for c in row["functions"].values())==n
        assert sum(row["isa"].values())==n
        if n:
            assert row["phase"]["boot"]==23077 and row["unmatched"]==0


def main():
    OUT.mkdir(exist_ok=True)
    cases=[("fixture",i,0,0,0) for i in (0,818,4370,4374,29974,*range(2801,2809),2810)]
    cases += [("gas",818,n,0,0) for n in (0,200000000,200000001)]
    cases += [(k,818,257,64,1) for k in ("state","code","late")]
    cases += [("tx",-1,n,1,1) for n in (0,1,5,21,85)]
    cases += [(k,-1,12,0,0) for k in ("withdraw","bal","req0","req4","hashes")]
    with TemporaryDirectory(dir=DATA) as td:
        paths=[]
        for i,r in enumerate(cases):
            p=DATA/td/f"{i}.input"
            write(p,materialize(r)); paths.append(p)
        fast=batch(paths,"--profile")
        slow=batch(paths,"--profile","--slow")
        verify(fast); verify(slow)
        for r,a,b in zip(cases,fast,slow):
            for key in a.keys()-{"seconds","slow"}:
                assert a[key]==b[key],(r,key)
            assert a["gas"]==inspect(materialize(r))["gas"]
            if r[0]=="fixture":
                assert a["out"].startswith(fixtures()[r[1]][2]),r
            if r[0]=="gas":
                assert (a["status"]=="gas_excluded")==(r[2]>200000000)
            if r[0]=="tx":
                # n=1+4+...+4^k one-byte leaves cause 2n leaf hashes and
                # n container hashes in addition to the empty list's mix-in.
                base=fast[cases.index(("tx",-1,0,1,1))]["functions"]["sha256_pair"][0]
                assert a["functions"]["sha256_pair"][0]-base==3*r[2]
            a["recipe"]=r
        for i in (1,5,19):
            n=fast[i]["steps"]
            for cap,expected in [(n-1,"limit"),(n,"halt")]:
                row=batch([paths[i]],"--limit",str(cap))[0]
                assert row["status"]==expected and row["steps"]==cap
        (OUT/"calibration.json").write_text(json.dumps(fast))
        print(f"{len(fast)} differential profiles, 6 terminal clock boundaries passed")


if __name__=="__main__":
    main()
