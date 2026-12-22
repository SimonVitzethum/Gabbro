#!/usr/bin/env python3
"""Single instructions of S on the processor this runs on, from random and corner-case states.

    isa.py run [--count N] > RUN       one record per instruction: state before, instruction, state after
    isa.py judge RUN ANSWERS           read the answers of model/Main.lean; exit 1 where S disagrees"""
import argparse, collections, ctypes, mmap, pathlib, random, struct, sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1]))
from x86 import FLAGS, encode, record, rex, state

M64 = 2 ** 64 - 1
CORNERS = [0, 1, 2, 15, 16, 127, 128, 255, 256, 2 ** 31 - 1, 2 ** 31, 2 ** 32, 2 ** 63 - 1, 2 ** 63, 2 ** 63 + 1, M64 - 1, M64]
IN, OUT, DATA = 0, 256, 1024                                      # offsets in the page after the code


def generate(rng, base):
    word = lambda: rng.choice([rng.choice(CORNERS), rng.getrandbits(64), rng.getrandbits(rng.randint(1, 64))])
    regs, r = [word() for _ in range(16)], lambda: rng.randrange(16)
    data = [rng.getrandbits(8) for _ in range(24)]
    op = rng.choice("movi mov load store alu alu alu div cmp cmp jmp jcc xchg cmpxchg mfence lfence setcc".split())
    a, b, c = r(), r(), 0
    if op == "movi": b = word()
    elif op == "alu": a, b, c = rng.randrange(6), r(), r()
    elif op == "div":
        if a in (0, 2): a = 3
        regs[a] = regs[a] or 1
        regs[2] = regs[2] % regs[a]                               # the quotient fits: no trap
    elif op == "cmp" and rng.random() < .3: regs[b] = regs[a]
    elif op == "jmp": a, b = 7, 0
    elif op == "jcc": a, b = rng.randrange(6), 7
    elif op == "setcc": b = rng.randrange(6)
    elif op in ("load", "store", "xchg", "cmpxchg"):
        disp = rng.randint(-2 ** 31, 2 ** 31 - 1)
        regs[b] = (base + DATA + rng.randint(0, 16) - disp) & M64
        if op == "cmpxchg" and rng.random() < .5 and b != 0:
            at = (regs[b] + disp - base - DATA) & M64
            regs[0] = int.from_bytes(bytes(data[at:at + 8]), "little")
        return (op, a, b, disp & M64), disp, regs, data
    return (op, a, b, c), None, regs, data


def program(i, disp, code, page):
    """Load the state at `page`, run `i`, store the state after it."""
    out, at = bytearray(b"\x53\x55\x41\x54\x41\x55\x41\x56\x41\x57"), lambda o: page + o

    def slot(op, r, o):                                           # mov r, [rip + o] and back
        out.extend(rex(r) + bytes([op, (r & 7) << 3 | 5]))
        out.extend(struct.pack("<i", at(o) - (code + len(out) + 4)))

    def flags(op, o):                                             # push / pop [rip + o]
        out.extend({"push": b"\xFF\x35", "pop": b"\x8F\x05"}[op])
        out.extend(struct.pack("<i", at(o) - (code + len(out) + 4)))
    slot(0x89, 4, IN + 200)
    flags("push", IN + 128); out.extend(b"\x9D")
    for r in range(16): slot(0x8B, r, IN + 8 * r)
    mark = b"\x48\xC7\x05"                                        # mov qword [rip + o], 1
    out.extend(encode(i if disp is None else (*i[:3], disp), rel=11))
    out.extend(mark + struct.pack("<ii", at(OUT + 136) - (code + len(out) + 11), 1))
    for r in range(16): slot(0x89, r, OUT + 8 * r)
    slot(0x8B, 4, IN + 200)
    out.extend(b"\x9C"); flags("pop", OUT + 128)
    out.extend(b"\x41\x5F\x41\x5E\x41\x5D\x41\x5C\x5D\x5B\xC3")
    return bytes(out)


def main_run(a):
    rng = random.Random(a.seed)
    m = mmap.mmap(-1, 8192, prot=mmap.PROT_READ | mmap.PROT_WRITE | mmap.PROT_EXEC)
    code = ctypes.addressof(ctypes.c_char.from_buffer(m)); page = code + 4096
    call = ctypes.CFUNCTYPE(None)(code)
    for n in range(a.count):
        i, disp, regs, data = generate(rng, page)
        flags = rng.getrandbits(12) & FLAGS
        text = program(i, disp, code, page)
        m[:len(text)] = text
        m[4096:4096 + 136] = struct.pack("<17Q", *regs, flags | 0x202)
        m[4096 + OUT:4096 + OUT + 144] = bytes(144)
        m[4096 + DATA:4096 + DATA + 24] = bytes(data)
        call()
        got = struct.unpack("<18Q", m[4096 + OUT:4096 + OUT + 144])
        after = m[4096 + DATA:4096 + DATA + 24]
        cells = lambda now: [(page + DATA + k, now[k], 0) for k in range(24)] if disp is not None else []
        print("isa", f"{n}:{i[0]}", record(i), state(5, flags, regs, cells(data)),
              state(6 if got[17] else 7, got[16], got[:16], cells(after)))


def judge(run, path):
    count, bad = collections.Counter(), 0
    if [x.split(None, 2)[1] for x in open(run)] != [x.split(None, 2)[1] for x in open(path)]:
        sys.exit("not measured: records without an answer")
    for line in open(path):
        w = line.split()
        if w[0] != "isa" or w[2] not in ("ok", "DIFFERS"): sys.exit(f"not measured: {line}")
        count[w[1].split(":")[1]] += 1
        if w[2] != "ok":
            bad += 1
            if bad <= 20: print(line.strip())
    print(", ".join(f"{k} {v}" for k, v in sorted(count.items())))
    print(f"{sum(count.values())} instructions, {bad} differ from S")
    return 1 if bad or not count else 0


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    s = p.add_subparsers(dest="cmd", required=True)
    r = s.add_parser("run"); r.add_argument("--count", type=int, default=5000); r.add_argument("--seed", type=int, default=1)
    j = s.add_parser("judge"); j.add_argument("run"); j.add_argument("answers")
    a = p.parse_args()
    sys.exit(main_run(a) if a.cmd == "run" else judge(a.run, a.answers))
