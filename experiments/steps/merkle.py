"""Independent SHA-256 call prediction for the uniform list experiments."""
from pathlib import Path
from tempfile import TemporaryDirectory
from cases import HERE,OUT,DATA,materialize,write
from calibrate import batch,verify
import csv


def progressive(n):
    count=0
    peak=0
    height=0
    while n:
        take=min(n,1<<height)
        depth=(take-1).bit_length()
        width=1<<depth
        count+=width-1+height-depth+1
        peak=max(peak,32*width)
        n-=take
        height+=2
    return count,peak


def delta(n,w):
    return n*(progressive((w+31)//32)[0]+1)+progressive(n)[0]


def main():
    cut=sum(4**i for i in range(11))+(1<<20)
    assert cut==2446677
    for n in (cut,cut+1):
        extra=delta(n,33)
        peak=progressive(n)[1]
        print(n,extra,extra*7474,peak,85*n+peak)
    cases=[("tx",-1,n,w,1) for n in (0,1,2,3,5,7,9,13,16,21,22,32,63,85)
           for w in (0,1,32,33,65,136,161,512)]
    with TemporaryDirectory(dir=DATA) as td:
        paths=[]
        for i,c in enumerate(cases):
            f=Path(td)/f"{i}.input"
            write(f,materialize(c))
            paths.append(f)
        profiles=batch(paths,"--profile")
    verify(profiles)
    base=profiles[0]["functions"]["sha256_pair"][0]
    with (OUT/"merkle.csv").open("w") as f:
        out=csv.writer(f)
        out.writerow(["elements","width","baseline_calls","predicted_extra","observed_total","own_steps"])
        for c,r in zip(cases,profiles):
            n,w=c[2:4]
            calls,own,total=r["functions"]["sha256_pair"]
            assert r["status"]=="halt" and calls==base+delta(n,w) and own==total==7474*calls
            out.writerow([n,w,base,delta(n,w),calls,own])
    print("Validated",len(cases),"profiles")


if __name__=="__main__":
    main()
