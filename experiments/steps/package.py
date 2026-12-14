"""Bundle the experiment without the host-specific build tree or executables."""
from pathlib import Path
import hashlib
import zipfile
from layout import HERE,ROOT


def bundle():
    paths=[p for p in HERE.iterdir() if p.suffix in
           (".md",".cpp",".hpp",".py",".v",".sh",".tex",".pdf") or
           p.name in ("Makefile",".gitignore")]
    for directory in ("results","figures","winners"):
        paths.extend(p for p in (HERE/directory).iterdir() if p.is_file())
    names=set()
    out=ROOT.parent/"evm-fast-study.zip"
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
        assert "experiments/steps/report.pdf" in z.namelist()
    print(out,out.stat().st_size,"bytes",len(names),"members plus SHA256SUMS")


if __name__=="__main__":
    bundle()
