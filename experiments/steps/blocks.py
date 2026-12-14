"""Static fast path for the unchanged ROM, System V AMD64, little endian.

One leaf per native basic block. Arguments are the register array, RAM base
and highest safe eight-byte RAM offset. Return the next *guest* PC. No host
branch target or instruction bytes are taken from the benchmark inputs.
Only the encodings actually found in this fixed binary are supported.
"""
import struct
from layout import HERE, ROM, NATIVE, SIZE, layout

BASE = 0x80000000 + NATIVE


def sx(n, bits):
    return n - ((n >> (bits-1)) << bits)


def reg(i):
    return f"{8*i}(%rdi)"


def decode(w, pc):
    """Return mnemonic, host instructions, static successors or None."""
    op, d, f, a, b, hi = w&127, w>>7&31, w>>12&7, w>>15&31, w>>20&31, w>>25
    imm = sx(w>>20,12)
    out = []
    read = f"movq {reg(a)},%rax"
    if op in (3,35):
        # Restrict native memory operations to ordinary RAM. Shared accesses
        # are intercepted in C++ before reaching these instructions.
        if op==35:
            imm = sx(hi*32+d,12)
        out += [read, "movl $0xa0000000,%ecx", "subq %rcx,%rax",
                f"addq ${imm},%rax", "cmpq %rdx,%rax", "ja .Lbad"]
        if op==3:
            name,asm = {3:("ld","movq"),4:("lbu","movzbq")}[f]
            out += [f"{asm} (%rsi,%rax),%rax"]
        else:
            name,asm = {3:("sd","movq %rcx"),0:("sb","movb %cl")}[f]
            out += [f"movq {reg(b)},%rcx",f"{asm},(%rsi,%rax)"]
            return name,out,None
    elif op in (23,55):
        name = "auipc" if op==23 else "lui"
        v = sx(w>>12,20)*4096 + (pc if op==23 else 0)
        out = [f"movq $0x{v%(1<<64):x},%rax"]
    elif op==19:
        out = [read]
        if f in (1,5):
            name,asm = {(1,0):("slli","shlq"),(5,0):("srli","shrq"),(5,16):("srai","sarq")}[f,w>>26]
            out += [f"{asm} ${imm&63},%rax"]
        else:
            name,asm = {0:("addi","addq"),4:("xori","xorq"),6:("ori","orq"),7:("andi","andq")}[f]
            out += [f"{asm} ${imm},%rax"]
    elif op==51:
        out = [read]
        if (hi,f)==(0,3):
            name="sltu"
            out += [f"cmpq {reg(b)},%rax","setb %al","movzbq %al,%rax"]
        elif (hi,f)==(1,3):
            name="mulhu"
            out += ["movq %rdx,%r8",f"mulq {reg(b)}","movq %rdx,%rax","movq %r8,%rdx"]
        elif hi==0 and f in (1,5):
            name,asm={1:("sll","shlq"),5:("srl","shrq")}[f]
            out += [f"movq {reg(b)},%rcx",f"{asm} %cl,%rax"]
        else:
            name,asm={(0,0):("add","addq"),(32,0):("sub","subq"),(0,4):("xor","xorq"),
                      (0,6):("or","orq"),(0,7):("and","andq"),(1,0):("mul","imulq")}[hi,f]
            out += [f"{asm} {reg(b)},%rax"]
    elif op==111:
        assert d==0
        j = -(w>>31<<20)+(w>>12&255)*4096+(w>>20&1)*2048+(w>>21&1023)*2
        return "jal",[f"movl ${pc+j},%eax"],[pc+j]
    elif op==103:
        assert d==0 and f==0
        return "jalr",[read,f"addq ${imm},%rax","andq $-2,%rax"],[]
    elif op==99:
        j = -(w>>31<<12)+(d&1)*2048+(hi&63)*32+(d&30)
        name,cond = {0:("beq","e"),1:("bne","ne"),4:("blt","l"),5:("bge","ge"),
                     6:("bltu","b"),7:("bgeu","ae")}[f]
        return name,[read,f"cmpq {reg(b)},%rax",f"movl ${pc+4},%eax",
                     f"movl ${pc+j},%ecx",f"cmov{cond} %rcx,%rax"],[pc+4,pc+j]
    else:
        raise ValueError(f"{w:x} at {pc:x}")
    if d:
        out += [f"movq %rax,{reg(d)}"]
    return name,out,None


def generate():
    layout()
    code = ROM.read_bytes()[NATIVE:NATIVE+SIZE]
    leaders = {int(l.split()[1]) for l in (HERE/"layout.tsv").read_text().splitlines()}
    io = {int(l.split()[0]) for l in (HERE/"io.tsv").read_text().splitlines()}
    leaders |= io | {i+4 for i in io}
    for i in range(0,SIZE,4):
        w = struct.unpack_from("<I",code,i)[0]
        _,_,targets = decode(w,BASE+i)
        if targets is not None:
            leaders.add(i+4)
            leaders.update(t-BASE for t in targets if t>=BASE)
    leaders.add(SIZE)
    assert all(0<=i<=SIZE and i%4==0 for i in leaders)
    with open("blocks.S","w") as f,open("blocks.tsv","w") as tab:
        def emit(*lines):
            f.write("\n".join(lines)+"\n")
        emit(".text",".Lbad:","xor %eax,%eax","ret")
        for i in range(0,SIZE,4):
            w = struct.unpack_from("<I",code,i)[0]
            name,asm,targets = decode(w,BASE+i)
            if i in leaders:
                start=i
                emit(f".Lb{i}:")
            if i in io:
                name,asm = "mmio",["jmp .Lbad"]
            emit(*asm)
            if i+4 in leaders:
                if targets is None:
                    emit(f"movl ${BASE+i+4},%eax")
                emit("ret")
            print(start,i,name,sep="\t",file=tab)
        emit('.section .data.rel.ro,"aw",@progbits',".balign 8",".globl fastblocks","fastblocks:")
        for i in range(0,SIZE,4):
            emit(f".quad .Lb{i}" if i in leaders and i not in io else ".quad 0")
        emit('.section .note.GNU-stack,"",@progbits')
    print(f"{len(leaders)-1} compiled blocks")


if __name__=="__main__":
    generate()
