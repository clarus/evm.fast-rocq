"""Generate vector plots from the archived proof outputs and step study."""
import csv,json,math
from pathlib import Path
import matplotlib as mpl
mpl.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.ticker import FixedLocator
from matplotlib.patches import FancyBboxPatch
from matplotlib.transforms import blended_transform_factory
from collections import Counter
import numpy as np
ink='#142E43'
blue='#285892'
green='#007B76'
gray='#536C7F'
light='#D8E4EA'
rust='#AB461B'
mpl.rcParams.update({'font.family':'DejaVu Sans','font.size':9,'text.color':ink,
 'axes.labelcolor':ink,'axes.titlecolor':ink,'xtick.color':gray,'ytick.color':ink,
 'axes.edgecolor':light,'axes.linewidth':.8,'axes.spines.top':False,'axes.spines.right':False,
 'xtick.major.size':0,'ytick.major.size':0,'axes.axisbelow':True,'axes.titleweight':'bold',
 'axes.titlesize':10,'axes.labelsize':9,'grid.color':light,'grid.linewidth':.6,'pdf.fonttype':42})
def save(fig,key):
    Path('figures').mkdir(exist_ok=True)
    fig.savefig('figures/'+key+'.pdf',bbox_inches='tight',pad_inches=.05,metadata={'CreationDate':None})
    plt.close(fig)
def tab(n):
    return list(csv.DictReader(open(n+'.tsv'),delimiter='\t'))
def horizontal(key,labels,values,colors,xmax,unit,fmt):
    fig,ax=plt.subplots(figsize=(6.8,1.88),layout='constrained')
    ys=np.arange(len(labels))[::-1]
    ax.barh(ys,values,height=.57,color=colors)
    ax.set_yticks(ys,labels)
    for j,x in zip(ys,values):
        ax.text(x+xmax*.013,j,fmt(x),va='center',fontsize=8.6)
    ax.set_xlabel(unit)
    ax.set_xlim(0,xmax)
    ax.grid(axis='x')
    save(fig,key)
horizontal('slope',['Lean reference','First Rocq transfer','Stack entry charges','Word entry charges'],
 [27.65448,12.17781,6.34032,5.072256],[gray,blue,blue,green],33,
 'Million target steps per additional source tick',lambda x:f'{x:.3f}')
dec=tab('decoder')
labels=['Generic counters','Fixed call sizes','32-bit offsets','One failure','Header cap']
ds=[int(d['decode_host_input']) for d in dec if d['module']!='PrefixCost']
fig,ax=plt.subplots(figsize=(6.8,2.25),layout='constrained')
x=np.arange(5)
ax.set_yscale('log')
ax.set_yticks([1e9,1e12,1e15,1e18,1e21])
ax.set_ylim(3e8,5e22)
ax.plot(x,ds,color=blue,lw=2,marker='o',ms=6)
ax.scatter(4,ds[-1],s=56,color=green,zorder=3)
ax.set_xticks(x,labels,fontsize=8.2)
ax.grid(axis='y')
ax.set_xlim(-.44,4.44)
ax.set_ylabel('Decoder ceiling in source ticks')
for j,v in enumerate(ds):
    ax.text(j,v*4,f'{v:.2e}'.replace('e+0','e').replace('e+','e'),ha='center',weight='bold',color=green if j==4 else ink)
save(fig,'decoder')
tf=tab('tariff')
fig,(l,r)=plt.subplots(1,2,figsize=(7,2.52),layout='constrained',gridspec_kw={'width_ratios':[1.45,1]})
rows=sorted([t for t in tf if int(t['premium'])],key=lambda t:-int(t['premium']))[:6]
ys=np.arange(6)[::-1]
l.barh(ys,[3807]*6,color=blue,height=.57)
l.barh(ys,[int(t['premium']) for t in rows],left=3807,height=.57,color=green)
l.set_yticks(ys,[t['name'] for t in rows],fontsize=8)
l.set_xlim(0,8400)
l.set_title('A   Entry charge',loc='left')
l.set_xticks([0,3807,7564],['0','3,807','7,564'])
l.set_xlabel('Base (blue) plus premium (green)',fontsize=8)
l.grid(axis='x')
r.set_title('B   Repeat costs',loc='left')
for y,t in zip(ys,rows):
    z=int(t['loop'])
    r.barh(y,z,color=rust if z>3500 else blue,height=.57)
    r.text(z+105,y,f'{z:,}',va='center',fontsize=8)
r.set_yticks(ys,[])
r.set_xlim(0,5500)
r.axvline(3807,color=rust,lw=1,ls='--')
r.set_xticks([0,2000,3807],['0','2,000','3,807'])
r.grid(axis='x')
r.set_xlabel('Maximum loop body charge',fontsize=8)
save(fig,'premiums')
fees=sorted(tab('fees'),key=lambda f:-int(f['maximum']))
fig,ax=plt.subplots(figsize=(6.9,2.3),layout='constrained')
for j,row in enumerate(fees[:7][::-1]):
    v=int(row['maximum'])
    ax.barh(j,v-1000,left=1000,height=.55,color=green if j>4 else blue)
    ax.text(v*1.12,j,f'{v:,}',va='center',fontsize=8)
ax.set_xscale('log')
ax.set_xlim(1e3,7e6)
ax.set_xticks([1e3,1e4,1e5,1e6],['1,000','10,000','100,000','1,000,000'])
ax.set_yticks(range(7),[r['function'] for r in fees[:7][::-1]],fontsize=8)
ax.set_xlabel('Largest charge per turn, in source ticks (log scale)')
ax.grid(axis='x')
save(fig,'fees')
ms=[json.loads(line) for line in open('evidence/source_checks.jsonl')]
fig,ax=plt.subplots(figsize=(6.85,2.85),layout='constrained')
grid=np.geomspace(300,4e6,100)
ax.loglog(grid,5072256*grid+5186101,color=blue,lw=1.8,label='Proved transfer ceiling')
ax.axhline(8812180923345,color=rust,lw=1.1,ls='--',label='Largest observed block')
for kind,shape,co in [('accepted','o',green),('rejected','s',rust)]:
    xx=[d['clock'] for d in ms if d['outcome']==kind]
    yy=[d['steps'] for d in ms if d['outcome']==kind]
    ax.scatter(xx,yy,s=27,marker=shape,color=co,label=kind.capitalize()+' sample',zorder=3,edgecolor='white',linewidth=.4)
ax.annotate('One signed G2 call',xy=(2538503,282254905),xytext=(2e5,3e9),ha='center',fontsize=8,arrowprops={'arrowstyle':'->','color':gray,'lw':.7})
ax.set_xlabel('Source ticks')
ax.set_ylabel('RISC-V steps')
ax.set_ylim(2e4,1.3e14)
ax.set_yticks([1e5,1e7,1e9,1e11,1e13])
ax.set_xlim(250,6e6)
ax.grid()
ax.legend(loc='lower center',bbox_to_anchor=(.5,1),ncol=2,frameon=False,fontsize=8.3)
save(fig,'scatter')
ph=list(csv.DictReader(open('evidence/phase_examples.csv')))
fig,ax=plt.subplots(figsize=(7,1.98),layout='constrained')
items=[('hash_tree','Request root',blue),('witness','Witness','#6C50A0'),('signature','Signatures','#BB601D'),('evm','EVM','#267492'),('precompile','Precompile',green)]
chosen=[ph[i] for i in [2,3,4,5,6]]
ys=np.arange(len(chosen))[::-1]
start=np.zeros(len(chosen))
for col,name,color in items:
    vs=np.array([int(p[col])/int(p['total']) for p in chosen])
    ax.barh(ys,vs,left=start,color=color,label=name,height=.64)
    start+=vs
ax.barh(ys,1-start,left=start,color='#CEDBE1',height=.64,label='Other')
ax.set_xlim(0,1)
ax.set_xticks([0,.25,.5,.75,1],['0','25%','50%','75%','100%'])
ax.set_yticks(ys,['8,192 transactions','8,192 code entries','512 signed transfers','EXP control','Largest acceptance'],fontsize=8)
ax.legend(loc='lower center',bbox_to_anchor=(.44,1),ncol=3,frameon=False,fontsize=8,columnspacing=1.05)
save(fig,'phases')
print('Source measurements',len(ms),'steps / tick',min(d['steps']/d['clock'] for d in ms),max(d['steps']/d['clock'] for d in ms))
