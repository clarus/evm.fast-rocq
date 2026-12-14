"""Fixed-count opcode probes with an identical fee envelope and receipt.

The final exceptional halt burns the remaining regular gas, so the complete
block itself should still pass, with receipt status zero. Measure only actual
dispatch calls of the requested opcode. No loop overhead is subtracted.
"""
from synthetic import FULL,push

# Each fragment returns to an empty stack. List the operand pushes in order.
items={
    "JUMPDEST":(0x5b,(),0),
    "PUSH0":(0x5f,(),1),
    "ADD":(0x01,(FULL,7),1),
    "MUL":(0x02,(FULL,FULL-2),1),
    "DIV":(0x04,((1<<129)+7,FULL),1),
    "SDIV":(0x05,((1<<111)+3,1<<255),1),
    "ADDMOD":(0x08,((1<<254)-9,FULL-2,FULL),1),
    "MULMOD":(0x09,((1<<254)-9,FULL-2,FULL),1),
    "EXP byte":(0x0a,(255,3),1),
    "EXP full":(0x0a,(FULL,3),1),
    "AND":(0x16,(FULL,FULL-2),1),
    "SHL":(0x1b,(FULL,137),1),
    "KECCAK 32":(0x20,(32,0),1),
    "KECCAK 136":(0x20,(136,0),1),
    "KECCAK 1024":(0x20,(1024,0),1),
    "CALLDATALOAD":(0x35,(0,),1),
    "MLOAD":(0x51,(0,),1),
    "MSTORE":(0x52,(FULL,0),0),
    "MCOPY":(0x5e,(1024,0,1024),0),
}


def program(name,n):
    op,operands,pops=items[name]
    seq=b"".join(push(x) for x in operands)+bytes([op])+b"\x50"*pops
    return seq*n+b"\xfe"


if __name__=="__main__":
    from extended import execute
    for name in items:
        execute(dict(mode="micro",users=[[1,5000000,5000000,[]]],burn=True,micro=[name,64]))
    for n in [1,2,4,8,16,32,64,128,256,512]:
        execute(dict(mode="signatures",users=[[n,30000,15000,[]]]))
