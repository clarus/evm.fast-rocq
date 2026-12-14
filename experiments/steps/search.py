"""Two-hour local search. No live RPCs. The clock starts after preflight."""
from collections import Counter,deque
from concurrent.futures import ThreadPoolExecutor,wait,FIRST_COMPLETED
from datetime import datetime,timezone
import hashlib
import json
import os
from pathlib import Path
import random
import subprocess as sp
import threading
import time

from cases import HERE,OUT,DATA,MAX_BLOB,fixtures,materialize,write,inspect,path
from layout import ROM

SEED=20261214
DURATION=7200
WORKERS=6
local=threading.local()
procs=[]
lock=threading.Lock()
clock=time.monotonic
utc=lambda:datetime.now(timezone.utc).isoformat()


def group():
    name=Path("/proc/self/cgroup").read_text().strip().split("::")[-1]
    d=Path("/sys/fs/cgroup"+name)
    for cg in (d,*d.parents):
        if (cg/"memory.max").exists():
            lim=(cg/"memory.max").read_text().strip()
            if lim!="max" and int(lim)<=9_500_000_000 and (cg/"memory.swap.max").read_text().strip()=="0":
                return cg
    raise RuntimeError("Run within a cgroup capped at 9500000000 bytes or less, swap disabled")


def usage(cg):
    stats=dict(l.split() for l in (cg/"memory.stat").read_text().splitlines())
    return dict(anon=int(stats["anon"]),file=int(stats["file"]),
                current=int((cg/"memory.current").read_text()),
                peak=int((cg/"memory.peak").read_text()),
                events={k:int(v) for k,v in (l.split() for l in (cg/"memory.events").read_text().splitlines())})


def create_worker():
    p=sp.Popen(["./run"],cwd=HERE,text=True,bufsize=1,stdin=sp.PIPE,stdout=sp.PIPE)
    with lock:
        procs.append(p)
    local.p=p
    local.tmp=DATA/f"work-{p.pid}.input"
    return p


def measure(job,end):
    k,idx,n,w,seed=job
    started=clock()
    result=dict(recipe=job,begin=round(started-end+DURATION,5))
    if k=="external":
        source=DATA/"custom"/f"{idx}.input"
        from cases import unpack
        buf=unpack(source)
    else:
        buf=materialize(job)
        source=path(idx) if k=="fixture" else None
    info=inspect(buf)
    result.update(info)
    if info["gas"]>200000000:
        result.update(status="gas_excluded",steps=0,**{"class":"unranked"})
        return result
    p=getattr(local,"p",None)
    if p is None or p.poll() is not None:
        p=create_worker()
    if not source:
        source=local.tmp
        write(source,buf)
    del buf
    if clock()>=end:
        return None
    p.stdin.write(str(source)+"\n")
    p.stdin.flush()
    line=p.stdout.readline()
    if not line:
        raise RuntimeError(f"runner stopped, code {p.wait()}")
    row=json.loads(line)
    assert row["gas"]==info["gas"] and row["bytes"]==info["bytes"]
    assert row["steps"]==sum(row["phase"].values())
    if k=="fixture":
        result["matches"]=row["out"].startswith(fixtures()[idx][2])
        if not result["matches"]: row["class"]="unranked"
    if k in ("code","state") and row["class"]=="accepted":
        result["same_payload_result"]=row["out"].startswith(fixtures()[idx][2])
        if not result["same_payload_result"]: row["class"]="unranked"
    result.update(row)
    result["elapsed"]=round(clock()-end+DURATION,5)
    return result


def fjob(i):
    return ("fixture",i,0,0,0)


def controls():
    for k in ["state","code","late"]:
        for n in [0,1,16,128,1024,8192]:
            yield k,818,n,64,1
    for k in ["tx","withdraw","req0","req1","req2","req3","req4","hashes","bal"]:
        for n in [0,1,5,21,85,341,1365,5461,21845]:
            yield k,-1,n,1,1
    for w in [0,1,32,33,64,129,512,1024,4096,65536]:
        for n in (128,1024,8192):
            if (w+4)*n<20_000_000:
                yield "tx",-1,n,w,1
    for n in [2**k+d for k in (3,7,10,14) for d in (-1,0,1)]:
        yield "tx",-1,n,1,1
    for w in [0,1,32,135,136,137,271,272,408,1024,8192]:
        for k in ("state","code"):
            if k=="code" or w<=1024:
                yield k,818,8192,w,1
    for n in [2,18,256,601,602,603,1024,2048,3000,3228]:
        yield "short",818,n,0,0


def large():
    # Keep both the input window and the guest allocation ceiling in view.
    for n in (32768,131072,524288):
        for k in ("tx","withdraw","req0","req4"):
            yield k,-1,n,1,1
        for w in (33,129):
            yield "tx",-1,n,w,1
    for k,n,w in [("bal",32_000_000,1),("hashes",1_000_000,1),
                  ("code",524260,136),("state",1048540,64),("code",262100,408),
                  ("late",524260,136),("tx",1500000,33),("withdraw",1600000,1),
                  ("tx",2500000,1),("tx",2000000,33),("tx",3200000,1),
                  ("withdraw",2750000,1),("req0",690000,1),("tx",2150000,33),
                  ("tx",3600000,1),("tx",3700000,0),("withdraw",2840000,1),
                  ("tx",2200000,33),("req4",1800000,1),("bal",80_000_000,1)]:
        yield k,818 if k in ("code","state","late") else -1,n,w,1


def combinations(best):
    # Rebuild just the witness of high-cost accepted fixtures at fixed gas.
    for n,w in [(64,136),(4096,64),(131000,272),(524240,136),
                (1048500,64),(262100,408),(524220,180),(131000,952)]:
        for i in best[:4]:
            yield "code",i,n,w,2
    for i in best[:3]:
        yield "state",i,524240,136,3
        yield "late",i,524240,136,3


def main():
    os.chdir(HERE)
    cg=group()
    for f in ("run","blocks.tsv","layout.tsv","io.tsv","results/calibration.json"):
        assert Path(f).is_file()
    fs=fixtures()
    rand=random.Random(SEED)
    todo=list(range(len(fs)))
    rand.shuffle(todo)
    priority=[818,0,4370,2801,29476,29475,4084,29920,30083,30236,30,3771,3772,18458]
    # Spread the expensive precompile fixtures across the sweep.
    seeds=deque(map(fjob,priority+[i for i in todo if i not in priority]))
    small=deque(controls())
    big=deque(large())
    held=deque()
    mix=deque()
    seen=set()
    bestseeds={}
    byfamily={}
    leaders={}
    counts=Counter()
    def choose(secs):
        if held:
            return held.popleft()
        if secs<1200 and seeds:
            return seeds.popleft()
        if small:
            return small.popleft()
        if seeds and (secs>=3000 or rand.random()<0.45):
            return seeds.popleft()
        if big and (secs<3000 or not mix or rand.random()<0.45):
            return big.popleft()
        if mix:
            return mix.popleft()
        if seeds:
            return seeds.popleft()
        # Adaptive refinements. Choose a high-ranking recipe and perturb
        # element count or width. Out-of-budget trials are recorded separately.
        top=sorted(bestseeds,key=bestseeds.get,reverse=True)[:12] or [818]
        if rand.random()<0.50:
            i=rand.choice(top[:4] if rand.random()<0.7 else top)
            n,w=rand.choice([(1048512,64),(524240,136),(262112,408),(131040,952),(65510,1904)])
            if rand.random()<0.5:
                n=int(n*rand.uniform(0.94,1.0))
            w+=rand.choice([0,0,1,4,8,-1])
            return "code",i,n,w,rand.randrange(1,10000)
        if rand.random()<0.8 and "rejected" in leaders:
            k,i,n,w,_=leaders["rejected"]["recipe"]
            if k in ("tx","withdraw","req0","req4","bal") and n>1000:
                n=int(n*rand.uniform(0.995,1.020))
                width={"tx":4+w,"withdraw":44,"req0":192,"req4":68,"bal":1}[k]
                return k,-1,min(n,(MAX_BLOB-1024)//width),w,rand.randrange(1,256)
        w=rand.choice([1,1,33,33,65,161,513])
        n=int(min((MAX_BLOB-1024)//(w+4),219_000_000//(52+w))*rand.uniform(0.87,1.02))
        return "tx",-1,min(n,(MAX_BLOB-1024)//(w+4)),w,rand.randrange(1,256)

    log=(OUT/"cases.jsonl").open("x",buffering=1)
    events=(OUT/"progress.jsonl").open("x",buffering=1)
    def event(data):
        print(json.dumps(data,separators=(",",":")),file=events)
    t0=clock()
    end=t0+DURATION
    event(dict(event="start",utc=utc(),monotonic=t0,duration=DURATION,workers=WORKERS,
               seed=SEED,rom=hashlib.sha256(ROM.read_bytes()).hexdigest(),cgroup=str(cg),
               memory_max=int((cg/"memory.max").read_text()),**usage(cg)))
    last=-30
    mixed=False
    pool=ThreadPoolExecutor(max_workers=WORKERS)
    inflight={}
    try:
        while clock()<end:
            elapsed=clock()-t0
            if elapsed-last>=30:
                last=elapsed
                event(dict(event="progress",utc=utc(),elapsed=elapsed,counts=dict(counts),
                           active=list(inflight.values()),best={k:v["steps"] for k,v in leaders.items()},
                           **usage(cg)))
                # Optional manually selected follow-ups (data, never commands).
                extras=DATA/"followups.jsonl"
                if extras.exists():
                    for line in extras.read_text().splitlines():
                        try:
                            job=tuple(json.loads(line))
                            if len(job)==5 and job not in seen and job not in held:
                                held.append(job)
                        except (ValueError,TypeError):
                            pass
            if not mixed and (elapsed>=3000 or (not big and not seeds)):
                mixed=True
                mix.extend(combinations(sorted(bestseeds,key=bestseeds.get,reverse=True)[:5]))
            while len(inflight)<WORKERS and clock()<end:
                job=choose(elapsed)
                if job in seen: continue
                seen.add(job)
                inflight[pool.submit(measure,job,end)]=job
            done,_=wait(inflight,timeout=max(0,min(2,end-clock())),return_when=FIRST_COMPLETED)
            for future in done:
                job=inflight.pop(future)
                try:
                    row=future.result()
                    if row is None or row.get("elapsed",0)>DURATION:
                        event(dict(event="unfinished",recipe=job))
                        continue
                except Exception as e:
                    row=dict(recipe=job,status="error",error=str(e),steps=0,**{"class":"unranked"})
                row.setdefault("elapsed",round(clock()-t0,5))
                print(json.dumps(row,separators=(",",":")),file=log)
                st=row["status"]
                counts[st]+=1
                cls=row["class"]
                if cls=="unranked": continue
                counts[cls]+=1
                k,i,n,w,seed=job
                if k=="fixture" and cls=="accepted": bestseeds[i]=row["steps"]
                if row["steps"]>byfamily.get((cls,k),0):
                    byfamily[cls,k]=row["steps"]
                    event(dict(event="family",elapsed=row["elapsed"],recipe=job,rank=cls,steps=row["steps"]))
                if row["steps"]>leaders.get(cls,{}).get("steps",0):
                    leaders[cls]=row
                    event(dict(event="record",elapsed=row["elapsed"],recipe=job,rank=cls,steps=row["steps"]))
                    (OUT/f"{cls}.json").write_text(json.dumps(row,indent=2))
    finally:
        finish=clock()
        for p in procs:
            if p.poll() is None: p.terminate()
        pool.shutdown(wait=True,cancel_futures=True)
        for p in procs: p.wait()
        event(dict(event="stop",utc=utc(),monotonic=finish,elapsed=finish-t0,
                   unfinished=list(inflight.values()),counts=dict(counts),**usage(cg)))
        log.close(); events.close()


if __name__=="__main__":
    main()
