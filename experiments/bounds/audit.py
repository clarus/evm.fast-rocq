"""Cross-check archived replay coverage and the dependency graph against the sources."""
import hashlib, re, csv, gzip
from pathlib import Path
from rebuild import ROOT, CORE, AUX, selection, obj
def evidence(name):
    with gzip.open(ROOT / 'evidence' / (name+'.txt.gz'), 'rt') as f:
        return f.read()
def main():
    core=set(selection(CORE)[0])
    names,targets=selection(CORE+AUX)
    names=set(names)
    digests={Path(p).stem:h for h,p in (s.split() for s in (ROOT/'sources.sha256').read_text().splitlines())}
    assert {f.stem for f in (ROOT/'proof').glob('*.v')}==set(digests)==names
    for n,h in digests.items():
        p=obj(n).with_suffix('.v')
        assert hashlib.sha256(p.read_bytes()).hexdigest()==h,n
        assert not re.search(r'^\s*(?:Admitted\s*\.|Axiom\s|Parameter\s|admit\s*\.)',p.read_text(),re.M),n
    summary=[]
    checked=set()
    assumptions=set()
    trusted=set()
    aux=set(selection(AUX)[0])
    path_entries=set()
    pieces=['piece'+str(i) for i in range(6)]
    for g in ['exact','tighter','trace','counted','extra','boot','projection']+pieces:
        s=evidence(g)
        assert 'Exit status: 0' in s and 'CONTEXT SUMMARY' in s,g
        asserted=set(re.findall(r'^Checking library: Candidate\.(\w+)$',s,re.M))
        if g=='exact':
            assert not re.search('^Admitting library:',s,re.M)
            trusted.update(re.findall(r'^Checking library: (\S+)$',s,re.M))
        if g in ('extra','boot','projection') or g in pieces:
            assumptions.update(re.findall(r'^Admitting library: (\S+)$',s,re.M))
        else:
            timed=next(x for x in s.splitlines() if 'Command being timed:' in x)
            deps=set(selection(re.findall(r'Candidate\.(\w+)',timed))[0])
            assert '-norec' not in timed and '-admit' not in timed
            if g=='exact': assert deps==asserted,(deps-asserted,asserted-deps)
            asserted=deps
        assert asserted
        if g in pieces:
            assert not path_entries.intersection(asserted)
            path_entries.update(asserted)
        new=asserted-checked
        checked.update(asserted)
        duration=re.search(r'Elapsed .*?\): (\S+)',s)[1]
        rss=int(re.search(r'Maximum resident set size \(kbytes\): (\d+)',s)[1])
        summary.append((g,len(asserted),len(new),duration,rss))
    assert path_entries==aux,(path_entries-aux,aux-path_entries)
    assert checked==names,(checked-names,names-checked)
    assert not (assumptions-trusted-{'Candidate.'+k for k in checked}),assumptions-trusted-{'Candidate.'+k for k in checked}
    print('Gate, modules, newly covered, elapsed, peak KiB')
    for row in summary: print(*row)
    print('Sources match. All',len(core),'core and',len(names-core),'auxiliary modules covered.')
    print('Source lines',sum(len(obj(n).with_suffix('.v').read_bytes().splitlines()) for n in names))
    print('Coverage test only. Use rebuild.py check for a fresh kernel replay.')
if __name__=='__main__':main()
