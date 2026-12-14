"""Rebuild checked proof sources serially. Run inside a memory-capped scope."""
import argparse, hashlib, re, subprocess as sp
from pathlib import Path
from graphlib import TopologicalSorter
ROOT=Path(__file__).resolve().parent
PROJECT=ROOT.parent.parent
CORE='InputProjection CompactReport RecordProof CompleteInputs Explicit NumericWitness ProfileScore Grid EveryBlock SlimScore TracePeak AllROM LimitROM FinalScore SmartLimit NewLimit FinalBudget Msm InputCap'.split()
AUX='Inventory Examples Executed'.split()
BASE='ExactMaximum Main'.split()
SOURCE='TracePeak BoundsROM BoundFormula TightJoint FinalBudget StrideTotals Msm InputCap'.split()
def parsed(path):
    data=path.read_text()
    while '(*' in data:
        tmp=re.sub(r'\(\*(?:(?!\(\*|\*\)).)*\*\)',' ',data,flags=re.S)
        if tmp==data:raise ValueError(path)
        data=tmp
    return re.findall(r'\bFrom\s+(\S+)\s+Require\s+(?:(?:Import|Export)\s+)?([\w.\s]+?)\.(?=\s|$)',data)
def selection(roots,check=False):
    graph={}
    trusted=set()
    work=list(roots)
    while work:
        name=work.pop()
        if name in graph:continue
        if not re.fullmatch('[A-Za-z0-9_]+',name):raise ValueError(name)
        graph[name]=[]
        path=ROOT/'proof'/(name+'.v')
        for ns,items in parsed(path):
            for item in items.split():
                prefix,*extra=ns.split('.')
                if prefix=='Candidate':
                    graph[name].append(item)
                    work.append(item)
                elif prefix in ('Galette','InitE'):
                    rel=Path('galette-theories' if prefix=='Galette' else 'theories',*extra,*item.split('.'))
                    if check and not (PROJECT/rel.with_suffix('.v')).exists():
                        matches=list((PROJECT/rel.parent).rglob(rel.name+'.v'))
                        if len(matches)!=1:raise ValueError((rel,matches))
                        rel=matches[0].relative_to(PROJECT).with_suffix('')
                    trusted.add(str(rel)+'.vo')
                elif prefix!='Stdlib':raise ValueError(ns)
    return list(TopologicalSorter(graph).static_order()),sorted(trusted)
def obj(name):
    return ROOT/'proof'/(name+'.vo')
def fingerprint(names,out):
    with open(out,'w') as f:
        for name in sorted(names):
            p=ROOT/'proof'/(name+'.v')
            print(hashlib.sha256(p.read_bytes()).hexdigest(),' proof/'+p.name,file=f)
def run(*args,log=None):
    if log is not None:
        print(log.name,flush=True)
        with log.open('w') as f: sp.run(args,cwd=ROOT,stdout=f,stderr=sp.STDOUT,check=True)
    else: sp.run(args,cwd=ROOT,check=True)
def step(mode,roots,log):
    run('/usr/bin/time','-v','bash','run.sh',mode,*roots,log=log)
def mods(names):return ['Candidate.'+x for x in names]
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action',choices=['plan','deps','compile','check','audit','extra','manifest'])
    parser.add_argument('--aux',action='store_true',help='also build native accounting studies')
    parser.add_argument('--full',action='store_true',help='build all modules in this archive')
    parser.add_argument('--root',nargs='+',help='use these proof roots instead of default')
    args=parser.parse_args()
    roots=args.root or CORE+(AUX if args.aux else [])
    if args.full:roots=[p.stem for p in sorted((ROOT/'proof').glob('*.v'))]
    names,targets=selection(roots,check=args.action in ('plan','deps'))
    print(len(names),'local modules and',len(targets),'trusted imports or resolved targets',flush=True)
    if args.action=='plan':
        print(*names)
        print(*targets,sep='\n')
        return
    logs=ROOT/'checks'
    logs.mkdir(exist_ok=True)
    if args.action=='deps':
        run('bash','run.sh','trusted',*targets)
    if args.action=='compile':
        for name in names:step('compile',[name],logs/(name+'.txt'))
    if args.action=='manifest':fingerprint(names,ROOT/'sources.sha256')
    if args.action in ('check','audit'):step(args.action,mods(roots),logs/(args.action+'.txt'))
    if args.action=='extra':
        earlier=set(selection(BASE+SOURCE)[0])
        more=[k for k in names if k not in earlier]
        print('Checking',len(more),'additional modules',*more,flush=True)
        opts=[y for k in mods(more) for y in ('-norec',k)]
        step('audit',opts,logs/'extra.txt')
if __name__=='__main__':main()
