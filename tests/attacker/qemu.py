#!/usr/bin/env python3
"""Attacks a program running in QEMU and asks whether the attacker of machine S can do the same.

    qemu.py run [--rounds N] > RUN     single-step a victim; after each step an attack; print the records
    qemu.py judge RUN ANSWERS          read the answers of model/Main.lean and print the table of attacks

Every step of the victim is an `isa` record, every attack an `attack` record. What an attack changes beside the
state of S (code, page tables, segment and vector registers) is printed as `#beyond` with the row that
excludes it, where one does. An attack S cannot explain is an attacker weaker than reality (exit 1)."""
import argparse, collections, json, os, pathlib, random, signal, socket, struct, subprocess, sys, tempfile, time

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1]))
from x86 import FLAGS, encode, record, state

CODE, DATA, PMEM, SIZE, MB = 0x100000, 0x200000, 0x100000000, 32, 1 << 20
RSI, RDI = 6, 7
# A loop over a volatile and a persistent buffer.
VICTIM = [
    ("load", 0, RSI, 0), ("load", 3, RDI, 8), ("alu", 0, 0, 3), ("store", 0, RSI, 8), ("store", 3, RDI, 0),
    ("movi", 8, 0x1234567, 0), ("alu", 5, 8, 0), ("xchg", 8, RDI, 16), ("cmp", 0, 8, 0), ("setcc", 9, 4, 0),
    ("jcc", 0, 12, 0), ("alu", 4, 3, 8), ("mov", 1, 3, 0), ("mov", 0, 8, 0), ("cmpxchg", 1, RSI, 16),
    ("mfence", 0, 0, 0), ("alu", 1, 9, 1), ("lfence", 0, 0, 0), ("store", 9, RSI, 0), ("jmp", 0, 0, 0)]


def assemble():
    size = [len(encode(i)) for i in VICTIM]
    at = [sum(size[:k]) for k in range(len(VICTIM) + 1)]
    text = b"".join(encode(i, (at[i[1] if i[0] == "jmp" else i[2]] - at[k + 1]) if i[0] in ("jmp", "jcc") else 0)
                    for k, i in enumerate(VICTIM))
    return text, {CODE + a: k for k, a in enumerate(at[:-1])}


def images(d):
    """The reset vector, the way to 64-bit mode, page tables (one to one, writable) and the victim."""
    rom = bytearray(b"\xF4" * 65536); rom[0xFFF0:0xFFF5] = b"\xEA\x00\x80\x00\x00"
    low = bytearray(0x9000)
    struct.pack_into("<Q", low, 0x1000, 0x2003)
    struct.pack_into("<Q", low, 0x2000, 0x3003)
    struct.pack_into("<Q", low, 0x2020, PMEM | 0x83)
    for k in range(512): struct.pack_into("<Q", low, 0x3000 + 8 * k, k * 2 * MB | 0x83)
    struct.pack_into("<3Q", low, 0x7000, 0, 0x00AF9A000000FFFF, 0x00CF92000000FFFF)
    struct.pack_into("<HI", low, 0x7100, 23, 0x7000)
    boot = bytes.fromhex("fa31c08ed80f011600710f20e083c8200f22e066b8001000000f22d866b9800000c00f320d00010f30"
                         "0f20c0660d010000800f22c0ea80800800")
    low[0x8000:0x8000 + len(boot)] = boot
    go = b"\x66\xB8\x10\x00\x8E\xD8\x8E\xD0\x48\xB8" + struct.pack("<Q", CODE) + b"\xFF\xE0"
    low[0x8080:0x8080 + len(go)] = go
    text, index = assemble()
    for name, b in ("rom", rom), ("low", low[0x1000:]), ("text", text): (d / name).write_bytes(b)
    return text, index


class Machine:
    """One QEMU: the victim through the debugger port, the host's powers through the monitor."""

    def __init__(self, d, restore=None):
        self.d, self.pmem = d, d / "pmem"
        for s in "gdb", "qmp": (d / s).unlink(missing_ok=True)
        if not self.pmem.exists(): self.pmem.write_bytes(bytes(2 * MB))
        if not (d / "snap").exists():
            subprocess.run(["qemu-img", "create", "-q", "-f", "qcow2", d / "snap", "64M"], check=True)
        self.p = subprocess.Popen([
            "qemu-system-x86_64", "-machine", "q35,nvdimm=on", "-accel", "tcg", "-cpu", "max", "-m", "256M,slots=2,maxmem=8G",
            "-display", "none", "-nodefaults", "-no-user-config", "-S", "-bios", d / "rom",
            "-object", f"memory-backend-file,id=pm,share=on,mem-path={self.pmem},size=2M,align=2M",
            "-device", f"nvdimm,id=nv,memdev=pm,addr={PMEM}", "-device", "edu,id=edu,addr=5,dma_mask=0xffffffff",
            "-device", f"loader,file={d / 'low'},addr=0x1000,force-raw=on",
            "-device", f"loader,file={d / 'text'},addr={CODE},force-raw=on",
            "-drive", f"file={d / 'snap'},if=none,id=snap,format=qcow2",
            "-chardev", f"socket,id=g,path={d / 'gdb'},server=on,wait=off", "-gdb", "chardev:g",
            "-qmp", f"unix:{d / 'qmp'},server=on,wait=off"], stderr=open(d / "err", "w"))
        self.q = self.connect("qmp").makefile("rw"); self.q.readline(); self.qmp("qmp_capabilities")
        self.g = self.connect("gdb"); self.buf = b""; self.rsp("?")

    def connect(self, name):
        for _ in range(100):
            s = socket.socket(socket.AF_UNIX)
            try: s.connect(str(self.d / name)); s.settimeout(20); return s
            except OSError: s.close(); time.sleep(.05)
        sys.exit("QEMU did not start: " + (self.d / "err").read_text())

    def qmp(self, cmd, **args):
        self.q.write(json.dumps({"execute": cmd, "arguments": args}) + "\n"); self.q.flush()
        while True:
            r = json.loads(self.q.readline())
            if "error" in r: raise RuntimeError(r["error"])
            if "return" in r: return r["return"]

    def hmp(self, line): return self.qmp("human-monitor-command", **{"command-line": line})

    def send(self, s): self.g.sendall(b"$" + s.encode() + b"#%02x" % (sum(s.encode()) % 256))

    def recv(self):
        while True:
            i = self.buf.find(b"$"); j = self.buf.find(b"#", i)
            if i >= 0 and j >= 0 and len(self.buf) >= j + 3:
                r, self.buf = self.buf[i + 1:j].decode(), self.buf[j + 3:]
                self.g.sendall(b"+"); return r
            self.buf += self.g.recv(65536)

    def rsp(self, s): self.send(s); return self.recv()

    def read(self, a, n): return bytes.fromhex(self.rsp(f"m{a:x},{n:x}"))

    def write(self, a, b):
        if self.rsp(f"M{a:x},{len(b):x}:{b.hex()}") != "OK": raise RuntimeError("write refused")

    def ask(self, s):
        if self.rsp(s) != "OK": raise RuntimeError(f"the debugger refused {s}")

    def physical(self, on): self.ask(f"Qqemu.PhyMemMode:{int(on)}")

    def regs(self):
        g = bytes.fromhex(self.rsp("g").replace("x", "0"))
        v = struct.unpack("<17QI", g[:140])
        return [v[0], v[2], v[3], v[1], v[7], v[6], v[4], v[5], *v[8:16]], v[16], v[17], g[140:]

    def set(self, k, v, size=8): self.ask(f"P{k:x}={v.to_bytes(size, 'little').hex()}")

    def step(self):
        r = self.rsp("s")
        if not r.startswith("T"): raise RuntimeError(f"step: {r}")

    def go_to(self, a):
        self.rsp(f"Z0,{a:x},1"); self.send("c"); self.recv(); self.rsp(f"z0,{a:x},1")

    def run_for(self, seconds):
        """Let the machine run with the victim held at an endless jump, for devices that need time."""
        self.send("c"); time.sleep(seconds); self.g.sendall(b"\x03"); self.recv()

    def stop(self): self.p.send_signal(signal.SIGKILL); self.p.wait(); self.g.close()


GDB = {0: 0, 1: 2, 2: 3, 3: 1, 4: 7, 5: 6, 6: 4, 7: 5} | {k: k for k in range(8, 16)}


class Lab:
    def __init__(self, d, rng):
        self.d, self.rng, self.n = d, rng, 0
        self.text, self.index = images(d)
        self.m = Machine(d); self.boot()

    def boot(self):
        m = self.m; m.go_to(CODE)
        m.write(DATA, bytes(self.rng.getrandbits(8) for _ in range(SIZE)))
        m.set(GDB[RSI], DATA); m.set(GDB[RDI], PMEM)

    def observe(self):
        """The state of S, and beside it what S has no word for."""
        regs, rip, flags, rest = self.m.regs()
        vol, per = self.m.read(DATA, SIZE), self.m.read(PMEM, SIZE)
        disk = self.m.pmem.read_bytes()[:SIZE]
        mem = [(DATA + k, vol[k], 0) for k in range(SIZE)] + [(PMEM + k, per[k], disk[k]) for k in range(SIZE)]
        beyond = {"code": self.m.read(CODE, len(self.text)), "page tables": self.tables(),
                  "segment, vector and system registers": rest}
        return (self.index.get(rip, rip), flags, regs, mem), beyond

    def tables(self):
        """The page tables without the accessed and dirty bits, which the processor sets by itself."""
        return [w & ~0x60 for w in struct.unpack("<1536Q", self.m.read(0x1000, 0x3000))]

    def emit(self, kind, name, pre, post, instr=None):
        self.n += 1
        words = [kind, f"{self.n}:{name.replace(' ', '-')}"] + ([record(instr)] if instr else [])
        print(*words, state(*pre[0]), state(*post[0]))
        for k in pre[1]:
            if kind != "crash" and pre[1][k] != post[1][k] and not (instr and k.startswith("segment")): print("#beyond", name.replace(" ", "-"), k)
        if kind == "attack" and post[0][0] >= len(VICTIM): print("#beyond", name.replace(" ", "-"), "start between instructions")

    def victim(self, steps):
        for _ in range(steps):
            pre = self.observe(); i = VICTIM[pre[0][0]]; self.m.step(); post = self.observe()
            self.emit("isa", i[0], pre, post, i)

    def attack(self, name, act):
        pre = self.observe(); act(self.m); post = self.observe()
        self.emit("attack", name, pre, post)

    # The attacks: each takes the machine and does something a real outsider does.
    def cell(self): return self.rng.choice([DATA, PMEM]) + self.rng.randrange(SIZE - 8)

    def blob(self): return bytes(self.rng.getrandbits(8) for _ in range(self.rng.randint(1, 8)))

    def host_write(self, m): m.physical(1); m.write(self.cell(), self.blob()); m.physical(0)

    def bit_flip(self, m):
        a = self.cell(); m.write(a, bytes([m.read(a, 1)[0] ^ 1 << self.rng.randrange(8)]))

    def host_read(self, m):
        out = self.d / "dump"; m.qmp("pmemsave", val=DATA, size=SIZE, filename=str(out))
        self.n += 1; b = out.read_bytes(); k = self.rng.randrange(SIZE)
        print("read", f"{self.n}:host-read", DATA + k, b[k], state(*self.observe()[0]))

    def register(self, m): m.set(GDB[self.rng.choice([0, 1, 2, 3, 5, 8, 9, 10, 15])], self.rng.getrandbits(64))

    def flags(self, m): m.set(17, self.rng.getrandbits(12) & FLAGS | 0x202, 4)

    def jump(self, m): m.set(16, self.rng.choice(list(self.index)))

    def disk(self, m):
        with open(m.pmem, "r+b") as f: f.seek(self.rng.randrange(SIZE - 8)); f.write(self.blob())

    def snapshot(self, m):
        m.hmp("savevm s"); before = self.observe()[0]
        for _ in range(self.rng.randint(1, 9)): m.step()
        self.emit("attack", "restore (seen from the later state)", self.observe(), (m.hmp("loadvm s"), self.observe())[1])
        now = self.observe()[0]
        same = before[:3] == now[:3] and [x[:2] for x in before[3][:SIZE]] == [x[:2] for x in now[3][:SIZE]]
        if not same: raise RuntimeError("the snapshot did not come back")

    def dma(self, m):
        """The `edu` device copies victim memory out and back shifted, as a bus master with no window."""
        bar, regs = 0xFEB00000, m.regs()
        m.hmp("o /w 0xcf8 0x80002810"); m.hmp(f"o /w 0xcfc {bar:#x}")
        m.hmp("o /w 0xcf8 0x80002804"); m.hmp("o /w 0xcfc 0x6")
        src, dst = DATA, DATA + 8; want = m.read(src, 16)
        loop = 0x8100; m.write(loop, b"\xEB\xFE"); m.set(16, loop)
        for a, b, cmd in (src, 0x40000, 1), (0x40000, dst, 3):
            m.physical(1)
            for off, v in (0x80, a), (0x88, b), (0x90, 16), (0x98, cmd): m.write(bar + off, struct.pack("<Q", v))
            m.physical(0); m.run_for(.25)
        m.set(16, regs[1])
        if m.read(dst, 16) != want: raise RuntimeError("the device wrote nothing")

    def code(self, m):
        a = CODE + self.rng.randrange(len(self.text)); old = m.read(a, 1); m.write(a, bytes([old[0] ^ 0xFF])); self.undo = (a, old)

    def alias(self, m): self.undo = (0x3000 + 8 * 5, m.read(0x3000 + 8 * 5, 8)); m.write(self.undo[0], struct.pack("<Q", 0x83))

    def misaligned(self, m): self.undo = (16, m.regs()[1]); m.set(16, CODE + 1)

    def vector(self, m): self.undo = None; m.set(40, self.rng.getrandbits(128), 16)

    def power_cut(self, m):
        """The machine dies between two instructions; the persistent file is what the next start finds."""
        pre = self.observe(); m.stop(); self.m = Machine(self.d); self.m.go_to(CODE)
        self.crashed("power cut", pre)

    def warm_reset(self, m):
        pre = self.observe(); m.qmp("system_reset"); m.go_to(CODE)
        self.crashed("warm reset", pre)

    def crashed(self, name, pre):
        self.emit("crash", name, pre, self.observe())
        self.m.set(GDB[RSI], DATA); self.m.set(GDB[RDI], PMEM)

    def round(self):
        plain = {"host write": self.host_write, "memory bit flip": self.bit_flip,
                 "register": self.register, "flags": self.flags, "jump": self.jump, "disk write": self.disk,
                 "device DMA": self.dma, "vector register": self.vector}
        for name, act in self.rng.sample(list(plain.items()), len(plain)):
            self.victim(self.rng.randint(1, 5)); self.attack(name, act)
            self.m.set(GDB[RSI], DATA); self.m.set(GDB[RDI], PMEM)
        for name, act in ("code byte", self.code), ("page alias", self.alias):
            self.victim(2); self.attack(name, act); self.m.write(*self.undo)
        self.victim(2); self.attack("jump between instructions", self.misaligned); self.m.set(*self.undo)
        self.victim(2); self.host_read(self.m)
        self.victim(2); self.snapshot(self.m)
        self.victim(2); self.warm_reset(self.m)
        self.victim(2); self.power_cut(self.m)


FORCED = {"7", "18", "19", "24", "25", "26", "27", "29", "30", "31"}      # PERFECT-MODEL: rows no text can leave out
BEYOND = {
    "code": "row 18 (imageIntact): S fetches from a fixed table, no step changes it",
    "page tables": "row 25 (residentPrivate): SStep.aliasPage records a mapping, no step redirects one",
    "segment, vector and system registers": "no word of S; no instruction of S reads them",
    "start between instructions": "S numbers instructions: a jump into the middle of one has no counterpart"}


def judge(run, answers):
    how, bad, isa, kept = collections.defaultdict(collections.Counter), 0, 0, set()
    kinds = ("isa", "attack", "read", "crash")
    asked = [line.split()[1] for line in open(run) if line.split()[0] in kinds]
    lines = open(answers).read().splitlines()
    if asked != [line.split()[1] for line in lines]: sys.exit("not measured: records without an answer")
    for line in lines:
        w = line.split()
        if w[0] not in kinds: sys.exit(f"not measured: {line}")
        if w[0] == "isa":
            isa += 1
            if w[2] != "ok": bad += 1; print("REFUTED", line.strip())
        elif w[2] == "ok":
            if w[-1] == "volatile-kept": kept.add(w[1].split(":")[1]); w.pop()
            how[w[1].split(":")[1]][" ".join(w[3:]) or "no change"] += 1
        else: bad += 1; print("ATTACKER TOO WEAK", line.strip())
    beyond = collections.defaultdict(set)
    for line in open(run):
        w = line.split(maxsplit=2)
        if w[0] == "#beyond": beyond[w[1]].add(w[2].strip())
    for name in kept: beyond[name].add("memory survives the start")
    if not isa or not how: sys.exit("not measured: no records")
    print(f"{'attack':38} steps of S that do the same / the row that excludes each (* every accepted text selects it)")
    for name, c in sorted(how.items()):
        steps = sorted({s for k in c for s in k.split(" ")} - {"no", "change"})
        print(f"{name:38} {sum(c.values()):4}x {' '.join(x + '*' * bool(set(x.split('/')[1].split(',')) & FORCED) for x in steps) or 'state unchanged'}")
    for name, ks in sorted(beyond.items()):
        for k in sorted(ks): print(f"BEYOND S: {name}: {k}: {BEYOND.get(k, 'S clears volatile memory at a start')}")
    print(f"{isa} steps of the victim, {sum(sum(c.values()) for c in how.values())} attacks, {bad} not in the model")
    return 1 if bad else 0


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    s = p.add_subparsers(dest="cmd", required=True)
    r = s.add_parser("run"); r.add_argument("--rounds", type=int, default=5); r.add_argument("--seed", type=int, default=1)
    r.add_argument("--dir", default=None, help="folder for the disk images (default: a temporary one)")
    j = s.add_parser("judge"); j.add_argument("run"); j.add_argument("answers")
    a = p.parse_args()
    if a.cmd == "judge": sys.exit(judge(a.run, a.answers))
    with tempfile.TemporaryDirectory(dir=a.dir) as d:
        lab = Lab(pathlib.Path(d), random.Random(a.seed))
        try:
            for _ in range(a.rounds): lab.round()
        finally: lab.m.stop()
