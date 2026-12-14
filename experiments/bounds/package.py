"""Bundle the proof, report and evidence. Exclude build products and scratch files."""
import zipfile, subprocess, sys
from pathlib import Path
from rebuild import ROOT
def package(output):
    subprocess.run([sys.executable,'audit.py'],cwd=ROOT,check=True)
    names=['README.md','report.tex','run.sh','replay.sh','audit.py',
           'figures.py','rebuild.py','export_results.py','package.py','sources.sha256','.gitignore']
    files=[ROOT/n for n in names]+list(ROOT.glob('*.tsv'))
    files.extend([ROOT.parent/'pdf-reports/2026-12-14-bounds.pdf',
                  ROOT.parent/'working-notes/2026-12-14-bounds.md',
                  ROOT.parent/'working-notes/2026-12-14-bounds.tsv'])
    for d,pattern in (('proof','*.v'),('licenses','*.txt'),('figures','*.pdf'),('evidence','*')):
        files+=[p for p in (ROOT/d).glob(pattern) if p.is_file()]
    with zipfile.ZipFile(output,'w',zipfile.ZIP_DEFLATED,compresslevel=8) as z:
        for f in sorted(files):
            assert f.is_file() and not f.is_symlink(),f
            z.write(f,str(f.relative_to(ROOT.parent.parent)))
    with zipfile.ZipFile(output) as z:
        assert z.testzip() is None
        print(len(z.namelist()),'files in',output)
if __name__=='__main__':package(sys.argv[1])
