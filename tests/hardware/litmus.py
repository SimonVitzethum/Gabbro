#!/usr/bin/env python3
"""Litmus tests on the processor this runs on.

    litmus.py run [--random N] [--iterations N] > RUN      run the programs, print records and observed outcomes
    litmus.py judge RUN MODEL                              compare with the answers of model/Main.lean

An outcome the processor shows and the model does not allow refutes the memory model of S (exit 1)."""
import argparse, collections, ctypes, mmap, os, pathlib, random, struct, sys, threading

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1]))
from x86 import encode, movi, record

BLOCK, CELLS, X, Y = 320, 4, 4096, 4096 + 64
RBP = 5
W = lambda cell, r: ("store", r, RBP, cell)
R = lambda r, cell: ("load", r, RBP, cell)
I = lambda r, v: ("movi", r, v, 0)
XCHG = lambda r, cell: ("xchg", r, RBP, cell)
F = ("mfence", 0, 0, 0)
CAS = lambda r, cell: ("cmpxchg", r, RBP, cell)

CLASSIC = {
    "SB": [[I(3, 1), W(X, 3), R(0, Y)], [I(3, 1), W(Y, 3), R(0, X)]],
    "SB+mfence": [[I(3, 1), W(X, 3), F, R(0, Y)], [I(3, 1), W(Y, 3), F, R(0, X)]],
    "SB+xchg": [[I(3, 1), XCHG(3, X), R(0, Y)], [I(3, 1), XCHG(3, Y), R(0, X)]],
    "SB+one-fence": [[I(3, 1), W(X, 3), F, R(0, Y)], [I(3, 1), W(Y, 3), R(0, X)]],
    "SB+forward": [[I(3, 1), W(X, 3), R(1, X), R(0, Y)], [I(3, 1), W(Y, 3), R(1, Y), R(0, X)]],
    "MP": [[I(3, 1), W(X, 3), W(Y, 3)], [R(0, Y), R(1, X)]],
    "LB": [[I(3, 1), R(0, X), W(Y, 3)], [I(3, 1), R(0, Y), W(X, 3)]],
    "S": [[I(3, 2), I(2, 1), W(X, 3), W(Y, 2)], [I(3, 1), R(0, Y), W(X, 3)]],
    "R": [[I(3, 1), W(X, 3), W(Y, 3)], [I(3, 2), W(Y, 3), R(0, X)]],
    "2+2W": [[I(3, 1), I(2, 2), W(X, 3), W(Y, 2)], [I(3, 1), I(2, 2), W(Y, 3), W(X, 2)]],
    "CoRR": [[I(3, 1), W(X, 3)], [R(0, X), R(1, X)]],
    "CoWR": [[I(3, 1), W(X, 3), R(0, X)], [I(3, 2), W(X, 3), R(0, X)]],
    "CAS-CAS": [[I(3, 1), CAS(3, X)], [I(3, 2), CAS(3, X)]],
    "XCHG-CAS": [[I(3, 1), XCHG(3, X)], [I(3, 2), CAS(3, X)]],
    "XCHG-W": [[I(3, 1), XCHG(3, X), R(0, X)], [I(3, 2), W(X, 3)]],
    "IRIW": [[I(3, 1), W(X, 3)], [I(3, 1), W(Y, 3)], [R(0, X), R(1, Y)], [R(0, Y), R(1, X)]],
    "WRC": [[I(3, 1), W(X, 3)], [I(3, 1), R(0, X), W(Y, 3)], [R(0, Y), R(1, X)]],
}


def generate(rng):
    """Two or three threads of up to three accesses to two words, every store with a value of its own."""
    value, threads = 0, []
    for _ in range(rng.choice([2, 2, 3])):
        t = []
        for _ in range(rng.randint(1, 3)):
            cell, kind = rng.choice([X, Y]), rng.choice("WWRRRXCF")
            if kind == "R": t.append(R(rng.choice([0, 1, 2]), cell))
            elif kind == "F": t.append(F)
            else:
                value += 1
                t += [I(3, value), {"W": W(cell, 3), "X": XCHG(3, cell), "C": CAS(3, cell)}[kind]]
        threads.append(t)
    return threads


def harness(body, n):
    """void f(shared, results, iterations): a barrier for all `n` threads before every round of `body`."""
    code = b"\x53\x55\x49\x89\xF8\x49\x89\xF1\x49\x89\xD2"             # push rbx, rbp; r8 r9 r10 = arguments
    top = len(code)
    code += b"\x49\x8D\xA8" + struct.pack("<i", -X)                    # lea rbp, [r8 - X]
    code += b"\x31\xC0\x31\xC9\x31\xD2\x31\xDB"                        # clear rax rcx rdx rbx
    code += b"\xF0\x49\xFF\x80" + struct.pack("<i", 64 * CELLS)        # lock inc [r8 + 256]
    code += b"\x49\x83\xB8" + struct.pack("<iB", 64 * CELLS, n) + b"\x75\xF6"   # spin until it is n
    code += b"".join(encode(i) for i in body)
    code += b"\x49\x89\x01\x49\x89\x49\x08\x49\x89\x51\x10\x49\x89\x59\x18"     # results
    code += b"\x49\x81\xC0" + struct.pack("<i", BLOCK) + b"\x49\x83\xC1\x20\x49\xFF\xCA"
    code += b"\x0F\x85" + struct.pack("<i", top - len(code) - 6)
    return code + b"\x5D\x5B\xC3"


def run(threads, iterations, cpus):
    n = len(threads)
    shared, out = mmap.mmap(-1, BLOCK * iterations), [mmap.mmap(-1, 32 * iterations) for _ in threads]
    address = lambda m: ctypes.addressof(ctypes.c_char.from_buffer(m))
    funs, keep = [], []
    for t in threads:
        text = mmap.mmap(-1, 4096, prot=mmap.PROT_READ | mmap.PROT_WRITE | mmap.PROT_EXEC)
        text.write(harness(t, n)); keep.append(text)
        funs.append(ctypes.CFUNCTYPE(None, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_size_t)(address(text)))

    def work(j):
        os.sched_setaffinity(0, {cpus[j]})
        funs[j](address(shared), address(out[j]), iterations)
    ts = [threading.Thread(target=work, args=(j,)) for j in range(n)]
    for t in ts: t.start()
    for t in ts: t.join()
    seen = collections.Counter()
    rows = [struct.iter_unpack("<4Q", o) for o in out]
    for i, regs in enumerate(zip(*rows)):
        cells = tuple(struct.unpack_from("<Q", shared, i * BLOCK + 64 * c)[0] for c in range(CELLS))
        seen[sum(regs, ()) + cells] += 1
    return seen


def main_run(a):
    rng = random.Random(a.seed)
    programs = dict(CLASSIC) | {f"G{a.seed}.{i}": generate(rng) for i in range(a.random)}
    free = sorted(os.sched_getaffinity(0))
    for name, threads in programs.items():
        print("litmus", name, len(threads), *(f"{len(t)} " + " ".join(map(record, t)) for t in threads))
        seen = collections.Counter()
        for _ in range(a.rounds):
            seen += run(threads, a.iterations, rng.sample(free, len(threads)))
        for outcome, count in seen.items():
            print("#seen", name, ",".join(map(str, outcome)), count)


def main_judge(a):
    allowed, asked = {}, set()
    for line in open(a.model):
        w = line.split()
        if w and w[0] == "error": sys.exit(f"the model refused a record: {line}")
        if w and w[0] == "litmus": allowed[w[1]] = set(w[2:])
    seen, bad, never = collections.defaultdict(dict), 0, 0
    for line in open(a.run):
        w = line.split()
        if w[0] == "litmus": asked.add(w[1])
        if w[0] == "#seen": seen[w[1]][w[2]] = int(w[3])
    if not seen or not asked == set(seen) == set(allowed): sys.exit("not measured: programs without an answer of the model")
    for name, outcomes in seen.items():
        extra = {o: c for o, c in outcomes.items() if o not in allowed[name]}
        never += len(allowed[name] - set(outcomes))
        for o, c in extra.items(): print(f"REFUTED {name}: the processor showed {o} {c} times, S forbids it")
        bad += bool(extra)
        if name in CLASSIC: print(f"{name:14} {len(outcomes)} of {len(allowed[name])} allowed outcomes seen")
    print(f"{len(seen)} programs, {bad} refute the model; {never} allowed outcomes were not seen")
    return 1 if bad else 0


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    s = p.add_subparsers(dest="cmd", required=True)
    r = s.add_parser("run")
    for flag, d in ("--random", 100), ("--iterations", 20000), ("--rounds", 5), ("--seed", 1):
        r.add_argument(flag, type=int, default=d)
    j = s.add_parser("judge"); j.add_argument("run"); j.add_argument("model")
    a = p.parse_args()
    sys.exit(main_run(a) if a.cmd == "run" else main_judge(a))
