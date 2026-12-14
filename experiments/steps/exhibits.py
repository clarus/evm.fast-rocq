"""Derived CSVs and vector figures. Raw measurements are retained separately."""
from collections import Counter
import csv
import json
import math
import os
from pathlib import Path
import statistics
import sys
from cases import HERE,OUT,DATA,fixtures
from dataset import lines,csvfile,family,CLASSES,PHASES,summarize,spec
from micro import items
from search import controls
from kernels import check_counts,inspect_sections

os.environ.setdefault("MPLCONFIGDIR",str(DATA/"mpl-cache"))
import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import FixedLocator,FuncFormatter,NullLocator
import numpy as np

PLOTS=HERE/"figures"
INK="#142e43"
DARK="#344d60"
TEAL="#007b76"
OCHRE="#c35427"
MUTED="#617689"
BLUE="#275fa4"
GREY="#dae2e6"
PALE="#eff4f6"
mpl.rcParams.update({"font.family":"DejaVu Sans","font.size":9,"text.color":INK,
     "axes.labelcolor":DARK,"axes.titlecolor":INK,"xtick.color":DARK,"ytick.color":DARK,
     "axes.edgecolor":GREY,"axes.linewidth":0.65,"axes.spines.top":False,
     "axes.spines.right":False,"xtick.major.size":0,"ytick.major.size":0,
     "axes.titleweight":"bold","axes.titlesize":10,"axes.labelsize":9,
     "xtick.labelsize":8.4,"ytick.labelsize":8.4,"axes.axisbelow":True,
     "grid.color":GREY,"grid.linewidth":0.55,"pdf.fonttype":42,"pdf.compression":9,
     "legend.frameon":False,"legend.fontsize":8,"figure.facecolor":"white"})


def save(fig,name):
    PLOTS.mkdir(exist_ok=True)
    fig.savefig(PLOTS/(name+".pdf"),bbox_inches="tight",pad_inches=0.045,dpi=240,
                metadata={"CreationDate":None,"Creator":"evm.fast step study"})
    plt.close(fig)


def controls_plots(small):
    fig,axes=plt.subplots(1,2,figsize=(7.1,2.2),layout="constrained")
    for ax,fam,xs,threshold,title,color in [
        (axes[0],"tx",[0,1,32,33,64,129,512,1024],33,"A   Transaction list · request root",TEAL),
        (axes[1],"code",[0,1,32,135,136,137,271,272],136,"B   Extra code · witness work",BLUE)]:
        metric="hash_tree" if fam=="tx" else "witness"
        rows=[small[(fam,-1 if fam=="tx" else 818,8192,w,1)] for w in xs]
        y=[r["phase"][metric]/1e6 for r in rows]
        x=np.arange(len(xs))
        ax.bar(x,y,color=[color if w>=threshold else "#95b6c3" for w in xs],width=.73)
        ax.set_xticks(x,[str(w) for w in xs],fontsize=7.8)
        ax.set_xlabel("Bytes per element")
        ax.set_title(title,loc="left",pad=10)
        ax.grid(axis="y")
        ax.set_ylim(0,1.18*max(y))
        for i,v in enumerate(y):
            ax.text(i,v+0.023*max(y),f"{v:.0f}",ha="center",fontsize=7.6)
        ax.set_ylabel("Million steps" if ax==axes[0] else "")
    save(fig,"boundaries")


def micro_plot(ext):
    data=[]
    for r in ext:
        if family(r)!="micro": continue
        name,n=r["params"]["micro"]
        op=items[name][0]
        calls,self_,total=r["ops"][str(op)]
        assert n==calls and r["class"]=="accepted"
        data.append(dict(instruction=name,opcode=f"0x{op:02x}",calls=n,
                         dispatcher=self_/n,inclusive=total/n,whole_block=r["steps"]))
    data.sort(key=lambda i:i["inclusive"])
    assert len(data)==len(items)
    csvfile("opcodes.csv",data)
    fig,ax=plt.subplots(figsize=(6.75,3.8))
    for j,d in enumerate(data):
        a,b=d["dispatcher"],d["inclusive"]
        ax.plot([a,b],[j,j],color="#95b6c3",lw=1.4)
        ax.scatter(a,j,c=MUTED,s=12,marker="s",zorder=3,label="Dispatcher alone" if j==0 else None)
        ax.scatter(b,j,c=OCHRE if b>8000 else TEAL,s=22,zorder=3,
                   label="With all callees" if j==0 else None)
        ax.text(b*1.22,j,f"{b:,.0f}",va="center",fontsize=7.6,color=DARK)
    ax.set_xscale("log")
    ax.set_xlim(20,1900000)
    ax.set_ylim(-.9,len(data)-.3)
    ax.set_yticks(range(len(data)),[d["instruction"] for d in data])
    ax.set_xticks([100,1000,10000,100000,1000000],["100","1k","10k","100k","1M"])
    ax.xaxis.set_minor_locator(NullLocator())
    ax.grid(axis="x")
    ax.set_xlabel("Mean target steps per dispatch   ·   logarithmic scale")
    ax.spines["left"].set_visible(False)
    ax.legend(loc="lower right",bbox_to_anchor=(.99,.02))
    save(fig,"opcodes")


def progress_plot(direct,ext):
    fig,axes=plt.subplots(1,2,figsize=(7.15,2.1),sharey=True,layout="constrained")
    data=[]
    for ax,cls in zip(axes,CLASSES):
        for rows,label,color in ((direct,"Direct",BLUE),(ext,"Follow-up",OCHRE)):
            x=[];y=[]
            for r in sorted((r for r in rows if r["class"]==cls),key=lambda r:r["elapsed"]):
                if not y or r["steps"]>y[-1]:
                    x.append(r["elapsed"]/60)
                    y.append(r["steps"])
                    data.append(dict(track=label,outcome=cls,minute=x[-1],steps=y[-1],
                                     spec=json.dumps(spec(r))))
            if not x: continue
            ax.step(x+[120],y+[y[-1]],where="post",color=color,lw=1.9,label=label)
            ax.scatter(x,y,c=color,s=12,zorder=3)
        ax.set_xlim(-2,122)
        ax.set_ylim(8e7,1.8e13)
        ax.set_yscale("log")
        ax.set_yticks([1e8,1e9,1e10,1e11,1e12,1e13],["100M","1B","10B","100B","1T","10T"])
        ax.yaxis.set_minor_locator(NullLocator())
        ax.set_xticks([0,30,60,90,120])
        ax.set_xlabel("Minutes of active search")
        ax.grid(axis="y")
        ax.set_title("A   Accepted" if cls=="accepted" else "B   Rejected",loc="left")
    axes[0].set_ylabel("Largest completed count")
    axes[1].legend(loc="lower right",ncol=2,columnspacing=1.2,handlelength=1.5)
    csvfile("frontier.csv",data)
    save(fig,"frontier")


def fixtures_plot(data):
    fig,ax=plt.subplots(figsize=(6.95,2.9))
    valid=[r for r in data if r["class"]=="accepted" and r["used"]>0]
    groups=[
        ("Other",MUTED,lambda r:r["phase"]["precompile"]*2<=r["steps"] and
                                r["phase"]["signature"]*2<=r["steps"]),
        ("Signature > 50%",BLUE,lambda r:r["phase"]["signature"]*2>r["steps"]),
        ("Precompile > 50%",OCHRE,lambda r:r["phase"]["precompile"]*2>r["steps"])]
    for name,color,cond in groups:
        sub=[r for r in valid if cond(r)]
        ax.scatter([r["used"] for r in sub],[r["steps"] for r in sub],
                  color=color,s=8 if name=="Other" else 10,alpha=.55,linewidths=0,
                  rasterized=True,label=name)
    ax.set_yscale("log");ax.set_xscale("log")
    ax.set_xlabel("Gas used in accepted fixtures   ·   positive values only")
    ax.set_ylabel("Target steps")
    ax.set_xticks([1e4,1e5,1e6,1e7,1e8],["10k","100k","1M","10M","100M"])
    ax.set_yticks([1e6,1e7,1e8,1e9,1e10,1e11],["1M","10M","100M","1B","10B","100B"])
    for axis in (ax.xaxis,ax.yaxis): axis.set_minor_locator(NullLocator())
    ax.grid()
    ax.legend(loc="upper left",markerscale=1.8)
    save(fig,"fixtures")


def mix_plot(subset):
    names=["Setup","SSZ","Request\nroot","Witness","Block\nchecks","Tx","Sig.","EVM","Precomp.","Finish"]
    cols=[["boot","init","copy","output"],["ssz"],["hash_tree"],["witness"],
          ["validation"],["transaction"],["signature"],["evm"],["precompile"],["finalize"]]
    values=[]
    rows=[]
    for name,r in subset:
        p=r["phase"]
        nums=[sum(p[k] for k in c) for c in cols]
        assert sum(nums)==r["steps"]
        values.append([100*i/r["steps"] for i in nums])
        rows.append(dict(sample=name,total=r["steps"],**p))
    csvfile("phase_examples.csv",rows)
    fig,ax=plt.subplots(figsize=(6.6,1.98))
    cmap=mpl.colors.LinearSegmentedColormap.from_list("phase",["#f0f4f6","#7bbdb8","#005c60"])
    ax.imshow(np.sqrt(np.array(values)/100),aspect="auto",cmap=cmap,vmin=0,vmax=1)
    ax.set_xticks(range(len(cols)),names,fontsize=7.8)
    ax.set_yticks(range(len(subset)),[k for k,_ in subset],fontsize=8)
    ax.xaxis.tick_top()
    for i,vals in enumerate(values):
        for j,v in enumerate(vals):
            if v<.05: label="·"
            elif v<1: label="<1"
            elif v>=99.5 and v<100: label=">99"
            else: label=f"{v:.0f}"
            ax.text(j,i,label,ha="center",va="center",fontsize=8,color="white" if v>50 else INK)
    ax.spines[:].set_visible(False)
    for i in range(len(cols)-1): ax.axvline(i+.5,c="white",lw=1)
    for i in range(len(subset)-1): ax.axhline(i+.5,c="white",lw=1)
    save(fig,"mix")


def series(direct,ext,s):
    if (OUT/"fixtures.csv").exists():
        with (OUT/"fixtures.csv").open() as meta:
            labels={int(row["index"]):row["label"] for row in csv.DictReader(meta)}
    else:
        labels={i:row[0] for i,row in enumerate(fixtures())}
    pub=[r for r in direct if family(r)=="fixture" and r["class"] in CLASSES]
    small_keys=set(controls())
    small={tuple(r["recipe"]):r for r in direct if tuple(r["recipe"]) in small_keys}
    by_id={r["recipe"][1]:r for r in pub}
    csvfile("controls.csv",(dict(family=k[0],base=k[1],n=k[2],width=k[3],seed=k[4],
             steps=r["steps"],status=r["status"],outcome=r["class"],bytes=r["bytes"],**r["phase"])
             for k,r in sorted(small.items()) if "phase" in r))
    sig=sorted((r for r in ext if family(r)=="signatures"),key=lambda r:r["ntx"])
    csvfile("signatures.csv",(dict(n=r["ntx"],gas=r["used"],steps=r["steps"],
                                    **r["phase"]) for r in sig))
    qr=[]
    for cls in CLASSES:
        rows=[r for r in pub if r["class"]==cls]
        steps=sorted(r["steps"] for r in rows)
        top=max(rows,key=lambda r:r["steps"])
        qr.append(dict(outcome=cls,samples=len(rows),positive=sum(r["used"]>0 for r in rows),
               unique=len(set(r["sha256"] for r in rows)),p50=steps[math.ceil(.5*len(rows))-1],
               p95=steps[math.ceil(.95*len(rows))-1],p99=steps[math.ceil(.99*len(rows))-1],
               maximum=steps[-1],index=top["recipe"][1],label=labels[top["recipe"][1]]))
    csvfile("quantiles.csv",qr)
    best=s["best"]
    subset=[("Fixture 818",by_id[818]),("Empty blob",by_id[2801]),
            ("8,192 × 33 B",small["tx",-1,8192,33,1]),
            ("8,192 × 136 B",small["code",818,8192,136,1]),
            ("512 signed txs",sig[-1]),("Full EXP",next(r for r in ext if r["params"].get("micro")==["EXP full",64])),
            ("Largest accept",best["overall_accepted"])]
    mix_plot(subset)
    controls_plots(small)
    micro_plot(ext)
    fixtures_plot(pub)
    progress_plot(direct,ext)


def main():
    preview="--preview" in sys.argv
    summary=summarize(False) if preview else json.loads((OUT/"summary.json").read_text())
    # Only small column subsets are retained for the large fixture sweep.
    direct=[]
    for r in lines("cases"):
        for k in ("out","ops","seconds"): r.pop(k,None)
        direct.append(r)
    ext=list(lines("extended"))
    sections=inspect_sections()
    for r in ext:
        if r["class"] in CLASSES: check_counts(r,sections)
    series(direct,ext,summary)


if __name__=="__main__":
    main()
