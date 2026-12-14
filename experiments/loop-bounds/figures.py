"""Rebuild the paper's vector figures from the audited tables and the previous profile."""
import csv
import json
import math
from pathlib import Path
import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
import re

ROOT = Path(__file__).resolve().parent
FIG = ROOT / "figures"
FIG.mkdir(exist_ok=True)
DATA = ROOT / "results"
STEPS = ROOT.parent / "steps"
INK = "#162F46"
GRAY = "#476477"
TEAL = "#00766F"
MINT = "#DAEFEB"
BLUE = "#325B97"
FAINT = "#EDF3F7"
RUST = "#A94920"
SAND = "#F9EADF"
LINE = "#CBD8E0"
mpl.rcParams.update({
    "font.family": "DejaVu Sans", "font.size": 9, "pdf.fonttype": 42, "text.color": INK,
    "xtick.color": GRAY, "ytick.color": GRAY, "axes.labelcolor": GRAY, "axes.edgecolor": LINE,
    "axes.spines.top": False, "axes.spines.right": False, "axes.spines.left": False,
    "xtick.major.size": 0, "ytick.major.size": 0, "axes.axisbelow": True,
    "grid.color": LINE, "grid.linewidth": .65,
})


def table(name):
    with (DATA / (name + ".tsv")).open() as stream:
        return list(csv.DictReader(stream, delimiter="\t"))



D = json.loads((DATA / "summary.json").read_text())


def save(fig, name):
    fig.savefig(FIG / (name+".pdf"), metadata={"CreationDate":None,"ModDate":None})
    plt.close(fig)


def bars():
    fig, ax = plt.subplots(figsize=(6.55,1.55))
    fig.subplots_adjust(left=.265, right=.985, bottom=.08, top=.97)
    vals = [D[k] for k in ("lean_reference","starting_K","narrow_K")]
    pct = [100*v/vals[0] for v in vals]
    y = [2,1,0]
    ax.set_xlim(0,101)
    ax.set_xticks([])
    ax.spines["bottom"].set_visible(False)
    ax.set_yticks(y, ["Lean reference","Earlier target","Revised target"], color=INK)
    ax.barh(y,[100]*3, height=.69, color=FAINT)
    ax.barh(y,pct,height=.69,color=[GRAY,BLUE,TEAL])
    for h,v,k in zip(y,pct,vals):
        ax.text(2,h,f"{k/10**36:.4f} × 10³⁶",va="center",color="white",weight="bold")
        ax.text(v-2,h, f"{v:.2f}%",va="center",ha="right",color="white")
    save(fig,"targets")


def layers():
    fig, axes=plt.subplots(1,2,figsize=(6.55,2.1))
    fig.subplots_adjust(left=.05,right=.96,bottom=.02,top=.76,wspace=.31)
    with (STEPS/"results/hot_functions.csv").open() as inp:
        profile=list(csv.DictReader(inp))
    actual=[float(v["own_percent"]) for v in profile[:2]]
    formal=[100*int(v["riscv_steps"])/D["narrow_K"] for v in reversed(table("layers")[3:5])]
    for ax,vals,labels,title in zip(axes, [actual,formal],
            [["mul64x64","bls_fp_mul","All other code"],["Small loops","Large loops","Other terms"]],
            ["Measured exclusive steps","Conditional ceiling"]):
        vals=vals+[100-sum(vals)]
        ax.set_title(title,loc="left",fontsize=10,color=INK,weight="bold",pad=10)
        ax.axis("off")
        ax.set_xlim(0,100);ax.set_ylim(-.3,3.8)
        offset=0
        for i,(v,l,col) in enumerate(zip(vals,labels,[TEAL,BLUE,GRAY])):
            ax.barh(3.2,v,left=offset,color=col,height=.88)
            offset+=v
            ax.scatter(2,2-i,c=col,s=25,marker="s")
            ax.text(8,2-i,l,va="center")
            ax.text(99,2-i,f"{v:.2f}%" if v>.01 else "<0.01%",va="center",ha="right",weight="bold")
    save(fig,"shares")


def sensitivity():
    data=table("frontier")
    plus=[int(r["priced"])-int(data[0]["priced"]) for r in data[1:6]]
    minus=[int(data[-1]["priced"])-int(r["priced"]) for r in data[6:11]]
    order=sorted(range(5),key=lambda j:-minus[j])
    labels=["Table truncation","Trie deletion","Trie encoding","Witness decoding","Frame loop"]
    fig,ax=plt.subplots(figsize=(6.55,2.75))
    fig.subplots_adjust(left=.235,right=.99,top=.82,bottom=.13)
    for shift,values,color,label in [(0.18,plus,TEAL,"Gain when added alone"),(-.18,minus,BLUE,"Loss when omitted")]:
        ax.barh([4-j+shift for j in range(5)],[values[k] for k in order],height=.32,color=color,label=label)
        for j,k in enumerate(order):
            ax.text(values[k]+.6,4-j+shift,str(values[k]),color=color,va="center",weight="bold",fontsize=8)
    ax.set_xlim(0,41);ax.set_xticks([0,10,20,30,40]);ax.grid(axis="x")
    ax.set_yticks(range(4,-1,-1),[labels[k] for k in order],color=INK)
    ax.legend(ncols=2,loc="upper left",bbox_to_anchor=(-.04,1.26),fontsize=8.6,frameon=False)
    save(fig,"sensitivity")


def handlers():
    modules=["DispatchMap","StackMap","LoadMap","MemoryMap","StorageMap","AccountMap"]
    labels=["Initial dispatch","Jumps and swaps","Arithmetic, loads, PUSH","Memory and copies","Transient load","Account operations"]
    fig,ax=plt.subplots(figsize=(6.55,2.56))
    fig.subplots_adjust(left=.31,right=.985,top=.82,bottom=.03)
    for j,key in enumerate(modules):
        src=(ROOT/"proof"/(key+".v")).read_text()
        n=int(re.search(r"\(87%nat,(\d+)%nat,List.map fst pending\)",src)[1])
        extra=int("install extended additional" in src)
        for start,count,color,label in [(0,n,TEAL,"Shared rules"),(n,extra,BLUE,"Bounded PUSH"),(n+extra,87-n-extra,SAND,"Open")]:
            ax.barh(5-j,count,left=start,color=color,height=.68,label=label if j==0 else None)
        ax.text(1.7,5-j,str(n+extra),color="white",va="center",weight="bold")
        ax.text(85.3,5-j,str(87-n-extra),color=RUST,va="center",ha="right",weight="bold")
    ax.set_yticks(range(5,-1,-1),labels,color=INK,fontsize=8.4)
    ax.set_xlim(0,87);ax.set_xticks([])
    ax.spines["bottom"].set_visible(False)
    ax.legend(ncols=3,loc="upper left",bbox_to_anchor=(-.05,1.26),fontsize=8.2,frameon=False,columnspacing=1.2)
    save(fig,"handlers")


def charges():
    rows=table("residual")
    data=[int(r["charge_per_turn"]) for r in rows]
    fig,ax=plt.subplots(figsize=(6.55,2.2))
    fig.subplots_adjust(left=.098,right=.965,top=.94,bottom=.24)
    ax.set_yscale("log")
    ax.set_yticks([1,1e3,1e6,1e9,1e12])
    ax.set_ylim(.6,1e12)
    ax.grid(axis="y")
    for j,(sign,col,name) in enumerate([(True,RUST,"Original weight above 654"),(False,TEAL,"Original weight at most 654")]):
        idx=[i for i,r in enumerate(rows) if (int(r["original_weight"])>654)==sign]
        ax.scatter([i+1 for i in idx],[data[i] for i in idx],s=15,c=col,label=name,lw=0)
    ax.set_xlim(-2,168)
    ax.set_xticks([1,25,50,75,100,125,150,165])
    ax.set_xlabel("Residual sites ranked by charge per visit")
    ax.legend(loc="upper right",frameon=False,fontsize=8.5)
    save(fig,"charges")


def headroom():
    fig, ax=plt.subplots(figsize=(6.55,2.65))
    fig.subplots_adjust(left=.14,right=.965,top=.93,bottom=.22)
    limit=D["mixed_limit"]
    allowance=limit-1367253*D["aggregate_frames"]-233505*D["tx"]
    x=[0,allowance/26130/1e25]
    y=[allowance/654/1e27,0]
    ax.fill_between(x,y,color=MINT)
    ax.plot(x,y,color=TEAL,lw=1.6)
    bx=D["large"]/1e25
    by=D["residual_budget"]/1e27
    ax.vlines(bx,0,D["max_residual"]/1e27,colors=GRAY,lw=1,linestyles="--")
    ax.scatter([bx],[by],color=BLUE,s=36,zorder=3)
    ax.scatter([bx],[D["max_residual"]/1e27],color=RUST,s=36,zorder=3)
    ax.text(bx+.09,by-.01,"Revised target",va="center",color=BLUE,weight="bold",size=8.6)
    ax.text(bx+.09,D["max_residual"]/1e27+.08,"Threshold at fixed H",color=RUST,weight="bold",size=8.6)
    ax.text(2.4,1.00,"Above reference",ha="center",color=GRAY)
    ax.set_xlim(0,3.65);ax.set_ylim(0,1.51)
    ax.set_xlabel(r"Large-loop visits  $H$  ($10^{25}$)")
    ax.set_ylabel(r"Residual  $R$  ($10^{27}$)")
    ax.grid(alpha=.45)
    save(fig,"headroom")


if __name__ == "__main__":
    bars()
    layers()
    sensitivity()
    handlers()
    charges()
    headroom()
