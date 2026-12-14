"""Independent RV64 CPU check with the same memory map and terminal convention."""
import hashlib
import json
import subprocess as sp
from tempfile import TemporaryDirectory
from pathlib import Path
import unicorn as uc
from cases import HERE,OUT,DATA,materialize,write
from layout import ROM

PC=0x80000000
ENTRY=PC+4208
OUTBUF=0xa0410000


def cpu(p):
    u=uc.Uc(uc.UC_ARCH_RISCV,uc.UC_MODE_RISCV64)
    u.mem_map(PC,0x100000,uc.UC_PROT_READ|uc.UC_PROT_EXEC)
    u.mem_write(PC,ROM.read_bytes())
    u.mem_map(0x40000000,1<<27,uc.UC_PROT_READ)
    u.mem_write(0x40000008,p.read_bytes())
    u.mem_map(OUTBUF,65536,uc.UC_PROT_READ|uc.UC_PROT_WRITE)
    # Pages for ordinary RAM are allocated only on first access.
    def unmapped(q,access,address,size,value,unused):
        assert 0xa0000000<=address<0x7e0000000
        q.mem_map(address&~4095,4096,uc.UC_PROT_READ|uc.UC_PROT_WRITE)
        return True
    u.hook_add(uc.UC_HOOK_MEM_READ_UNMAPPED|uc.UC_HOOK_MEM_WRITE_UNMAPPED,unmapped)
    steps=0
    stop=None
    def block(q,addr,size,unused):
        nonlocal steps,stop
        if ENTRY-64<=addr<ENTRY:
            stop=ENTRY-addr
            steps+=1
            q.emu_stop()
        else:
            assert size>0 and size%4==0,(hex(addr),size)
            steps+=size//4
            if steps>1_000_000_000: raise RuntimeError("CPU check budget")
    u.hook_add(uc.UC_HOOK_BLOCK,block)
    u.emu_start(PC,PC+0x100000)
    assert stop in (16,48,64),stop
    return steps,stop,bytes(u.mem_read(OUTBUF,65536))


def main():
    controls=[("fixture",i,0,0,0) for i in [818,2801,0,4370,29974]]
    controls += [("short",818,1,0,0),("tx",-1,21,1,1),("state",818,257,64,1),
                 ("late",818,257,64,1),("gas",818,200000000,0,0),("external",100,0,0,0)]
    with TemporaryDirectory(dir=DATA) as td,(OUT/"cpu_checks.jsonl").open("w") as results:
        for recipe in controls:
            p=Path(td)/"test.input"
            out=Path(td)/"direct.out"
            if recipe[0]=="external":
                p=DATA/"custom"/f"{recipe[1]}.input"
            else:
                write(p,materialize(recipe))
            row=json.loads(sp.check_output(["./run","--output",str(out)],cwd=HERE,text=True,
                                           input=str(p)+"\n"))
            steps,stop,buf=cpu(p)
            assert steps==row["steps"] and out.read_bytes()==buf,(recipe,steps,row["steps"])
            assert {64:"halt",48:"trap",16:"success"}[stop]==row["status"]
            result=dict(recipe=recipe,unicorn=uc.__version__,steps=steps,terminal=stop,
                        output_sha256=hashlib.sha256(buf).hexdigest())
            print(json.dumps(result),file=results,flush=True)
            print(recipe,steps,flush=True)


if __name__=="__main__":
    main()
