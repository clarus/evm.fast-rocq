"""Reproduce the two compiler data tables printed by Rocq."""
from pathlib import Path
import csv, re, sys, gzip
from collections import Counter
def table(filename):
    return list(csv.DictReader(open(filename+'.tsv'),delimiter='\t'))
def output(filename,rows):
    with open(filename+'.tsv','w') as f:
        writer=csv.DictWriter(f, fieldnames=rows[0].keys(),delimiter='\t',lineterminator='\n')
        writer.writeheader()
        writer.writerows(rows)
def readlog(name):
    if len(sys.argv)>1: return (Path(sys.argv[1])/(name+'.txt')).read_text()
    with gzip.open('evidence/'+name+'.txt.gz','rt') as f:return f.read()
stock={int(r['index']):r for r in table('stack')}
data=re.findall(r'\((\d+), \((\d+), \((\d+), (\d+)\)\)\)',readlog('TariffTable'))
costs=[]
for i,n,d,p in data:
    k,u,t,fee=map(int,(i,n,d,p))
    r=stock[k]
    assert u<=3807+fee and t<=3807
    costs.append(dict(index=k,name=r['name'],original=r['units'],units=u,loop=t,premium=fee))
assert len(costs)==len(stock)==820 and sum(x['premium']>0 for x in costs)==18
output('tariff',costs)
fees=table('fees')
assert len(fees)==813 and sum(int(x['maximum']) for x in fees)==1688541
versions=[]
for module,label in [('PhaseTable','auto'),('PrefixCost','prefix'),('FixedTable','fixed'),('PreciseDecode','refined'),('HalfTable','half'),('NarrowTable','final')]:
    rows=re.findall(r'Some \d+|None',max(re.findall(r'= \[([\s\d;SomeNn]+)\]',readlog(module)),key=len))
    assert len(rows)==len(fees)
    prices=[dict(function=f['function'],source_ticks=c[5:] if c!='None' else 'open') for f,c in zip(fees,rows)]
    output(label,prices)
    versions.append(dict(module=module,covered=sum(c!='None' for c in rows),**{r['function']:r['source_ticks'] for r in prices if r['function'] in ('input_blob','ssz_split_var_list','decode_bytes_list','decode_host_input')}))
output('decoder',versions)
counts=Counter(int(r['strategy']) for r in table('strides'))
assert sum(counts.values())==252 and counts[0]==45 and counts[5]==15
print('Maximum loop cost',max(x['loop'] for x in costs),'prices',len(costs),'strategies',counts)
# Measured clocks are descriptive data, never inputs to Rocq proofs.
import json
samples=[]
for line in Path('evidence/source_checks.jsonl').read_text().splitlines():
    d=json.loads(line)
    k=d['clock']
    n=d['steps']
    price=5072256*k+5186101
    assert n<=price
    samples.append(dict(sha256=d['sha256'],recipe=json.dumps(d['recipe']),outcome=d['outcome'],ticks=k,steps=n,ceiling=price,
                        observed_ratio=round(n/k,3),ceiling_over_measured=round(price/n,3)))
output('calibration',samples)
ref=4742878338226802743171638543342138896
bound=171504882327449394932453567860
cutoff=(ref-1-5186101)//5072256
assert cutoff==935062886854843829485664474217
assert 27654480*bound+29126096==ref
assert 5072256*bound+5186101==869916668414699158142507204304478261
assert cutoff-5502930250==935062886854843829480161543967
assert 5072256*cutoff+5186101==ref-2929243
assert 5072256*5502930250+5186101==27912270983330101
assert (cutoff-1374869)//1688541==553769725967473593762699
assert (cutoff-1374869)//1367253==683898946906566545829969
assert 557057+8*(31272665088+134283264)==251256143873
assert 8*134217712+64==1073741760
rows=list(csv.DictReader(open('evidence/hot_functions.csv')))
field=next(x for x in rows if x['function']=='bls_fp_mul')
assert int(field['inclusive'])==8171583068892
assert 8381*int(field['calls'])-int(field['inclusive'])==113591796
assert 8812180923291-int(field['inclusive'])==640597854399
print('Cross-checked benchmark arithmetic and',len(samples),'calibration profiles')
