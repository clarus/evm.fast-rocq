"""Recover section and host interface metadata from the official Rocq release."""
import hashlib
import json
from pathlib import Path
import re
import struct

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
DATA = ROOT / ".artifacts/step-data"
ROM = ROOT / "submission/rom.bin"
GUEST = ROOT / "source/stateless-pancaketh/Guest/guest-software.pp.pnk"
BASE = ROOT / "source/init-e-baseline"
NATIVE = 4208
SIZE = 979140


def layout():
    manifest = json.loads((BASE / "MANIFEST.json").read_text())
    cfg = (BASE / "CompilerConfigLiteral.lean").read_bytes()
    rom = ROM.read_bytes()
    assert hashlib.sha256(rom).hexdigest() == manifest["rom_sha256"] == (
        "2ce35ede086b882d8ab68c4b1a1486919a5f4e475cffeaf43b0a85c59f78ce6d")
    assert hashlib.sha256(cfg).hexdigest() == manifest["compiler_config_sha256"]
    assert hashlib.sha256(rom[NATIVE:NATIVE+SIZE]).hexdigest() == manifest["native_sha256"]
    guest = GUEST.read_text()
    assert hashlib.sha256(guest.encode()).hexdigest() in (GUEST.parents[1] / "REVISION").read_text()
    fns = re.findall(r"^fun \S+ (\w+)\(", guest, re.M)
    assert len(fns) == len(set(fns)) == 813 and fns[-1] == "main"
    # SourceOrder.v puts main first. The backend reserves sections through 64.
    names = {i+65:n for i,n in enumerate([fns[-1]]+fns[:-1])}
    cfgtext = cfg.decode().split("secPosLen := ")[1].split("]")[0]
    sections = [tuple(map(int,m)) for m in re.findall(r"\((\d+), (\d+), (\d+)\)", cfgtext)]
    assert [s for s,p,n in sections if s>=65] == list(names)
    starts = {p:s for s,p,n in sections}
    nextpos = 0
    calls = set()
    for s,p,n in sections:
        assert p == nextpos and n%4 == 0
        nextpos += n
        for pc in range(p,p+n,4):
            w = struct.unpack_from("<I",rom,NATIVE+pc)[0]
            if w&127 == 111:
                jump = -(w>>31<<20) + (w>>12&255)*4096 + (w>>20&1)*2048 + (w>>21&1023)*2
                target = pc+jump
                dst = starts.get(target,starts.get(target-16,0))
                if dst>=65 and dst!=s and s>=65:
                    calls.add((names[s],names[dst]))
    assert nextpos == SIZE
    bodies = re.split(r"^fun \S+ \w+\(",guest,flags=re.M)[1:]
    body = dict(zip(fns,bodies))
    bad = sorted((s,d) for s,d in calls if not re.search(r"\b"+d+r"\s*\(",body[s]))
    if bad:
        raise ValueError(f"{len(bad)} unexpected inter-function edges, e.g. {bad[:8]}")
    meta = (ROOT / "theories/Baseline/Metadata.v").read_text()
    mmio = [list(map(int,re.findall(r":= (?:n2w )?(\d+)",line)))
            for line in meta.splitlines() if "lab_to_target.entry_pc :=" in line]
    ops = re.findall(r"SharedMem (Mapped\w+)",meta.split("Definition baselineMmio")[0])
    assert len(ops)==len(mmio)==15
    with (HERE/"layout.tsv").open("w") as f:
        for s,p,n in sections:
            print(s,p,n,names.get(s,"runtime_"+str(s)),sep="\t",file=f)
    with (HERE/"io.tsv").open("w") as f:
        for op,(pc,width,a,off,r,end) in zip(ops,mmio):
            assert end == pc+4 and off == 0 and width in [0,1]
            word = struct.unpack_from("<I",rom,NATIVE+pc)[0]
            assert ((word>>15)&31) == a
            write = op=="MappedWrite"
            assert word&127 == (35 if write else 3)
            assert ((word>>(20 if write else 7))&31)==r
            print(pc,width or 8,a,r,int(write),sep="\t",file=f)
    print(f"checked {len(fns)} functions, {len(calls)} distinct direct call edges, {len(ops)} MMIO sites")


if __name__ == "__main__":
    layout()
