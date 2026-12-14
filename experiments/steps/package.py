"""Bundle the experiment without the host-specific build tree or executables."""
from pathlib import Path
import hashlib
import sys
import zipfile
from layout import HERE,ROOT


def bundle(out=ROOT.parent/"evm-fast-study.zip"):
    paths=[p for p in HERE.iterdir() if p.suffix in
           (".md",".cpp",".hpp",".py",".v",".sh",".tex") or
           p.name in ("Makefile",".gitignore")]
    for directory in ("results","figures","winners"):
        paths.extend(p for p in (HERE/directory).iterdir() if p.is_file())
    names=set()
    report=HERE.parent/"pdf-reports/2026-12-14-steps.pdf"
    paths.extend([report,HERE.parent/"working-notes/2026-12-14-steps.md"])
    with zipfile.ZipFile(out,"w",compression=zipfile.ZIP_DEFLATED,compresslevel=7) as z:
        records=[]
        for p in sorted(paths):
            name=str(p.relative_to(ROOT))
            assert name not in names and not p.is_symlink()
            names.add(name)
            z.write(p,name)
            with p.open("rb") as f: digest=hashlib.file_digest(f,"sha256").hexdigest()
            records.append(digest+"  "+name)
        z.writestr("SHA256SUMS","\n".join(records)+"\n")
    with zipfile.ZipFile(out) as z:
        assert z.testzip() is None
        assert str(report.relative_to(ROOT)) in z.namelist()
    print(out,out.stat().st_size,"bytes",len(names),"members plus SHA256SUMS")


if __name__=="__main__":
    bundle(Path(sys.argv[1])) if len(sys.argv)>1 else bundle()
