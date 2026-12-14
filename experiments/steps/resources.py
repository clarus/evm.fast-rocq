"""Capture the parent slice high water mark, including all its child services."""
from cases import OUT
from search import usage,group,utc
import sys
import time
import json


def snapshot():
    cg=group()
    # Invoke directly in the parent slice, not inside the smaller search service.
    assert cg.name=="evmfast.slice"
    props={k:(cg/k).read_text().strip() for k in ("memory.max","memory.swap.max","memory.high")}
    t0=json.loads((OUT/"progress.jsonl").open().readline())["monotonic"]
    row=dict(utc=utc(),elapsed=time.monotonic()-t0,path=str(cg),**props,**usage(cg))
    with (OUT/"memory.jsonl").open("a") as f:
        print(json.dumps(row,separators=(",",":")),file=f)
    return row


if __name__=="__main__":
    row=snapshot()
    if "--watch" in sys.argv:
        while row["elapsed"]<7200:
            time.sleep(min(60,7200-row["elapsed"]))
            row=snapshot()
    print(row)
