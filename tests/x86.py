"""The instructions of machine S as x86-64 bytes, and their names in the records of `model/Main.lean`.

An instruction is `(op, a, b, c)` with registers by their number; addresses are `[b + c]`."""
import struct

REGS = "rax rcx rdx rbx rsp rbp rsi rdi r8 r9 r10 r11 r12 r13 r14 r15".split()
ALU = [0x01, 0x29, 0x21, 0x09, 0x31, None]          # add sub and or xor imul
COND = [0x4, 0x5, 0x2, 0x3, 0xC, 0xD]               # e ne b ae l ge
FLAGS = 0x8D5                                       # cf pf af zf sf of


def rex(reg=0, rm=0, w=1):
    return bytes([0x40 | w << 3 | (reg >> 3) << 2 | rm >> 3])


def rr(op, reg, rm):
    return rex(reg, rm) + op + bytes([0xC0 | (reg & 7) << 3 | rm & 7])


def rm(op, reg, base, disp, prefix=b""):
    sib = b"\x24" if base & 7 == 4 else b""
    return prefix + rex(reg, base) + op + bytes([0x80 | (reg & 7) << 3 | base & 7]) + sib + struct.pack("<i", disp)


def movi(r, v):
    return rex(0, r) + bytes([0xB8 | r & 7]) + struct.pack("<Q", v)


def encode(i, rel=0):
    """The bytes of `i`; a jump goes `rel` bytes past its own end."""
    op, a, b, c = i
    if op == "movi": return movi(a, b)
    if op == "mov": return rr(b"\x89", b, a)
    if op == "load": return rm(b"\x8B", a, b, c)
    if op == "store": return rm(b"\x89", a, b, c)
    if op == "alu": return rr(b"\x0F\xAF", b, c) if a == 5 else rr(bytes([ALU[a]]), c, b)
    if op == "div": return rr(b"\xF7", 6, a)
    if op == "cmp": return rr(b"\x39", b, a)
    if op == "jmp": return b"\xE9" + struct.pack("<i", rel)
    if op == "jcc": return bytes([0x0F, 0x80 | COND[a]]) + struct.pack("<i", rel)
    if op == "xchg": return rm(b"\x87", a, b, c)
    if op == "cmpxchg": return rm(b"\x0F\xB1", a, b, c, b"\xF0")
    if op == "mfence": return b"\x0F\xAE\xF0"
    if op == "lfence": return b"\x0F\xAE\xE8"
    if op == "setcc": return rex(0, a, 0) + bytes([0x0F, 0x90 | COND[b], 0xC0 | a & 7])
    raise ValueError(op)


def record(i):
    return " ".join(str(x) for x in i)


def state(rip, flags, regs, mem):
    """A state record; `mem` holds `(address, value, durable value)`."""
    return " ".join(str(x) for x in [rip, flags & FLAGS, *regs, len(mem), *(y for m in mem for y in m)])
