"""Run from experiments/bounds after a build, with compiled .glob data present."""
import re,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from rebuild import selection, parsed, CORE,AUX,obj
names,targets=selection(CORE+AUX,check=True)
seen=set()
for k in names:
    f=obj(k)
    deps={x for ns,a in parsed(f.with_suffix('.v')) if ns=='Candidate' for x in a.split()}
    actual=set(re.findall(r'^R\d+:\d+ Candidate\.(\w+) <> <> lib$',f.with_suffix('.glob').read_text(),re.M))
    assert deps==actual and deps<=seen,(k,deps-actual,actual-deps)
    assert f.stat().st_mtime>=f.with_suffix('.v').stat().st_mtime,k
    seen.add(k)
print(len(names),'consistent module import lists, topologically sorted, all objects up to date with their sources')
