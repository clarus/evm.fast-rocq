"""Replay a winner with no network, external fixtures or extracted evaluator."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import subprocess as sp
from tempfile import TemporaryDirectory
from layout import HERE, ROM
from cases import unpack
from calibrate import verify


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("winner",help="name in winners/ without extension")
    parser.add_argument("--direct",action="store_true",help="no trace reuse, potentially many hours")
    parser.add_argument("--regenerate",action="store_true",help="requires converted fixtures")
    opt=parser.parse_args()
    base=HERE/"winners"
    ref=json.loads((base/(opt.winner+".json")).read_text())
    assert hashlib.sha256(ROM.read_bytes()).hexdigest()=="2ce35ede086b882d8ab68c4b1a1486919a5f4e475cffeaf43b0a85c59f78ce6d"
    with TemporaryDirectory() as td:
        p=base/(opt.winner+".input")
        if not p.exists():
            buf=gzip.decompress(Path(str(p)+".gz").read_bytes())
            p=Path(td)/"test.input"
            p.write_bytes(buf)
        b=unpack(p)
        assert hashlib.sha256(b).hexdigest()==ref["sha256"]
        if opt.regenerate:
            from dataset import construct
            assert b==construct(ref)
        exe="./reuse" if ref.get("trace_hits") and not opt.direct else "./run"
        out=Path(td)/"result.out"
        r=json.loads(sp.check_output([exe,"--profile","--output",str(out)],cwd=HERE,
                                     input=str(p)+"\n",text=True))
        verify([r])
        for k in ("status","class","steps","gas","bytes","out","phase","ops","mmio","trap",
                  "unmatched","functions","isa"):
            if k in ref:
                assert r[k]==ref[k],k
        if "output_sha256" in ref:
            assert hashlib.sha256(out.read_bytes()).hexdigest()==ref["output_sha256"]
            assert gzip.decompress((base/(opt.winner+".output.gz")).read_bytes())==out.read_bytes()
        print(f'{r["class"]}  {r["steps"]:,} steps  {exe}  {r["seconds"]:.2f} seconds')


if __name__=="__main__":
    main()
