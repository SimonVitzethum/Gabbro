module

public import Core.Trusted.Platform.S.Core

/-
  Machine S, what its steps show and how its instructions run: the events of S (`SEv`), one instruction of a
  thread (`Exec`), what an instruction shows a party sharing the core (`SInstr.micro`), and a transient run
  along the script of the hardware's choices (`SpecStep`, `Src`, `Transient`). The steps themselves are in
  `Machine`.
-/

@[expose] public section

namespace Gabbro.Core.S

/-- Where a transient load takes a word the core may still hold: the stale entry `i` (a value memory held
    before an update), the word `o` of the buffered store `p` of thread `j` (counted from the newest), the register `r`
    of thread `j`, the key of the
    address `a` in start `st`, zero, a value a co-resident party planted (load value injection), or the quotient
    or remainder of the last division the core completed, or the word at the address `a` as memory holds it now
    (a line resident in the cache, read through a mapping the reader does not hold: L1TF), or the flags of
    thread `j` (a renamed register as any other, as `SHw.rflags` encodes them). -/
inductive Src where
  | stale (i : Nat)
  | buf (j p o : Nat)
  | reg (j : Nat) (r : GReg)
  | key (a st : Nat)
  | zero
  | env (v : Nat)
  | quot
  | rem
  | mem (a : Nat)
  | flags (j : Nat)

/-- One choice of a transient run, as the hardware (trained by the environment) makes it: execute the next
    instruction, redirect to an address, go straight on past a jump, take a conditional jump to a target,
    let a load bypass all but the oldest `nb` buffered stores, run past `mfence`, let a load sample a word from
    a source, run a locked instruction or `clflush`, go on past a faulting division with a quotient and a
    remainder from sources, or go on past a system call with the registers it has. The run ends where its script
    ends. An execution names the word it leaves where the instruction leaves bits undefined. -/
inductive SpecStep where
  | exec (u : Nat × Nat × Flags := (0, 0, ⟨false, false, false, false, false, false⟩))
  | redirect (target : Nat)
  | sls
  | branch (target : Nat)
  | bypass (nb : Nat)
  | skip
  | sample (src : Src) (free : Flags := ⟨false, false, false, false, false, false⟩)
  | locked (free : Flags := ⟨false, false, false, false, false, false⟩)
  | clflush
  | divFault (q v : Src)
  | pastCall

/-- What a step of S shows (`SEv` below): an execution, drain, system call (number, arguments, result,
    stores), flush, write-back, crash, fault, processor fault, transient run, outside read/write, buffer
    sample, division fault, completed flush, blocking call, blocking-call-ready, or a `stopNow` taking effect (its
    buffer undrained). -/
inductive SEv where
  | exec (k rip : Nat)
  | drain (k : Nat) (p : Pending)
  | call (k n : Nat) (args : List Nat) (r : Nat) (ps : List Pending)
  | flush (k addr : Nat)
  | evict (word : Nat)
  | crash
  | fault (addr v : Nat)
  | glitch (k : Nat) (r : GReg) (v : Nat)
  | spec (k : Nat) (script : List SpecStep) (obs : List (Nat × Nat × Nat))
  | outside (party a v : Nat)
  | outsideRead (party a : Nat)
  | sampled (src : Src) (v : Nat)
  | trap (k : Nat)
  | flushDone (k addr : Nat)
  | wait (k : Nat)
  | offer (k n : Nat)
  | stopNow (j k : Nat)
  /-- An undeclared party wrote the byte `a` with `v` (row 24, `noUndeclaredAccess`): any byte,
    any value, no window. Only hardware without the row (`SHw.noUndeclaredAccess = false`) takes
    this step; `OutsideKeeps` never sees it, which row 24 through `hwOkS` justifies: under the
    row the step cannot occur at all. -/
  | undWrite (party a v : Nat)
  /-- An undeclared party read the byte `a` (row 24). -/
  | undRead (party a : Nat)
  /-- An undeclared party set register `r` of thread `k` to `v` (row 24). -/
  | undSet (k : Nat) (r : GReg) (v : Nat)
  /-- An undeclared party set the instruction pointer of thread `k` to `npc` (row 24). -/
  | undRip (k npc : Nat)
  /-- The host copied the byte `a`, whose value is `v`, out of memory (row 25,
    `residentPrivate`): swap, hibernation or snapshot page, core dump. -/
  | copyOut (a v : Nat)
  /-- A party observed the byte `a`, whose value is `v`, physically (row 26,
    `noPhysicalObservation`): power, electromagnetic or bus measurement, remanence. -/
  | physObs (a v : Nat)
  /-- The host restored a snapshot of the whole state (row 27, `noRestore`): host history,
    threads, memory and clock back to an earlier state of the run. -/
  | restore
  /-- An eviction writes `word` back torn (no row 11): mask bit `i` set takes byte `i` from memory. -/
  | evictTorn (word mask : Nat)
  /-- A flush completion writes the word at `addr` back torn (as `evictTorn`). -/
  | flushTorn (k addr mask : Nat)
  /-- A window hand-on between parties inside the host (as a grant/share on A and B); state unchanged. -/
  | giveWin (src dst base size : Nat) (w : Bool)
  /-- The wall clock jumps to `v`; only hardware without row 28 (`monotonicClock`) takes this step. -/
  | clockJump (v : Nat)
  /-- A partial reset resets thread `k` alone; only hardware without row 30 (`noPartialReset`) takes it. -/
  | resetDev (k : Nat)
  /-- A warm restart (row 30): every thread restarts as at a crash, mappings surviving; no-row hardware only. -/
  | crashWarm
  /-- An undeclared party read general register `r` of thread `k`, whose value is `v` (row 24,
    `noUndeclaredAccess`): a debugger reads the saved registers of a done thread as readily as a
    running one's, which `sampled` (live threads only) does not show. Only hardware without the
    row (`SHw.noUndeclaredAccess = false`) takes this step. -/
  | undRegRead (k : Nat) (r : GReg) (v : Nat)
  /-- An undeclared party read the flags of thread `k`, whose `rflags` word is `v` (row 24):
    done threads included, as `undRegRead`. -/
  | undFlagsRead (k v : Nat)
  /-- An undeclared party set only the flags of thread `k` to the packed word `v`
    (`flagsOfNat`, row 24), no register touched: the step `undSet` cannot express. -/
  | undFlagsSet (k v : Nat)
  /-- The host maps the physical byte range `[phys, phys + size)` also at `[virt, virt + size)`
    (row 25, `residentPrivate`: remapping, merging or aliasing of pages, no copy out): the triple
    is recorded in `SState.aliases`, and `MemSafe` refuses an access at such a virtual address
    (virtual ≠ physical) as not held. Only hardware without the row takes this step. -/
  | aliasPage (virt phys size : Nat)
  /-- A party observes the control flow of thread `k` physically — `rip` and the next
    address `nxt` (row 26, `noPhysicalObservation`): a trace decoding control flow with no
    byte observed, at observer level zero (`SObs.branch` there). Only hardware without the
    row takes this step. -/
  | physObsCF (k rip nxt : Nat)
  /-- A signal ends the blocking call of thread `k` with the error answer `-EINTR`
    (`SStep.intr`): the environment's step, no host answer. -/
  | intr (k : Nat)
  /-- Firmware or privileged software flips a row field `k` to `v` mid-run (row 29,
    `stableHw`): the flip is visible as a step and `MemSafe` refuses it; only hardware without
    the row takes it, or without row 18 (`imageIntact`) at field `18`: a changed image byte. -/
  | hwFlip (k v : Nat)
  /-- The host forks (clones) a snapshot of the whole state (row 27, `noRestore`): both
    branches run on with the same key bookkeeping, so each may use a key and nonce again. The
    step itself changes no state (the current branch runs on); only hardware without the row
    takes it, and `CryptoHygiene` forbids it as it forbids a restore. -/
  | fork
  /-- A processor fault sets register `r` of thread `k` to `v`, the instruction pointer to
    `npc < 2 ^ 64` and the flags to `fl` (a glitch skipping instructions): only hardware that
    faults compute or flips fields mid-run (`cpuFaults = true ∨ stableHw = false`) takes it,
    as `glitch`. -/
  | glitchPc (k : Nat) (r : GReg) (v npc : Nat) (fl : Flags)
  /-- A look of thread `k` for an answer (`Os.looks`) finds none (`SStep.miss`). -/
  | miss (k : Nat)

/-- The flags of a logical result: zero as the result is, no carry, parity, sign and no overflow; the flag
    x86-64 leaves undefined after a logical operation (auxiliary carry) is the occurrence's free choice
    (`free.af`, chosen in `Exec`). -/
def logicFlags (free : Flags) (_tag a b r : Nat) : Flags :=
  ⟨decide (word r = 0), false, parityEven r, free.af,
    decide (2 ^ 63 ≤ word r), false⟩

/-- The flags an arithmetic instruction sets, as x86-64 defines them (`add`, `sub`, a logical operation,
    `imul` its carry and overflow). The bits an operation leaves undefined are free per occurrence:
    `free`, chosen in `Exec` alone (no function of flags, operands or history ties two occurrences). -/
def aluFlags (free : Flags) : AluOp → Nat → Nat → Flags
  | .add, a, b => ⟨decide (word (a + b) = 0), decide (wordMod ≤ word a + word b),
      parityEven (word (a + b)), decide (16 ≤ word a % 16 + word b % 16),
      decide (2 ^ 63 ≤ word (a + b)),
      decide ((signed a < 0) = (signed b < 0) ∧ ((signed (word (a + b)) < 0) ≠ (signed a < 0)))⟩
  | .sub, a, b => cmpFlags a b
  | .and, a, b => logicFlags free 2 a b (Nat.land (word a) (word b))
  | .or, a, b => logicFlags free 3 a b (Nat.lor (word a) (word b))
  | .xor, a, b => logicFlags free 4 a b (Nat.xor (word a) (word b))
  | .imul, a, b =>
      let o := decide (signed (a * b) ≠ signed a * signed b)
      { free with cf := o, ov := o }

/-- The word a locked instruction leaves where it finds `old`: a comparison that fails writes back what it found. -/
def LockOp.put (o : LockOp) (old r rax : Nat) : Nat := match o with
  | .xchg => r
  | .cmpxchg => if word old = word rax then r else old
  | .xadd => old + r
  | .and => Nat.land (word old) (word r)
  | .or => Nat.lor (word old) (word r)
  | .xor => Nat.xor (word old) (word r)
  | .bts i => if (word old).testBit i then old else old + 2 ^ i
  | .btr i => if (word old).testBit i then old - 2 ^ i else old

/-- The register that takes the word found, if one does. -/
def LockOp.out (o : LockOp) (r : GReg) : Option GReg := match o with
  | .xchg | .xadd => some r | .cmpxchg => some .rax | _ => none

/-- The registers whose contents a locked instruction works with, besides its address. -/
def LockOp.srcs (o : LockOp) (r : GReg) : List GReg := match o with
  | .cmpxchg => [r, .rax] | .bts _ | .btr _ => [] | _ => [r]

/-- The thread after a locked instruction that found `old`; `free` are the flags it leaves undefined. -/
def Thread.locked (t : Thread) (o : LockOp) (r : GReg) (old : Nat) (free : Flags) : Thread :=
  { ((o.out r).elim t fun q => t.set q old).next with
    flags := match o with
      | .xchg => t.flags
      | .cmpxchg => cmpFlags (t.reg .rax) old
      | .xadd => aluFlags free .add old (t.reg r)
      | .and => aluFlags free .and old (t.reg r)
      | .or => aluFlags free .or old (t.reg r)
      | .xor => aluFlags free .xor old (t.reg r)
      | .bts i | .btr i => { free with zf := t.flags.zf, cf := (word old).testBit i } }

/-- The thread after a row of the target table: `rcx`, `r11` and the flags as `u` gives them, `d` holds `v`. -/
def Thread.afterRow (t : Thread) (u : Nat × Nat × Flags) (d : GReg) (v : Nat) : Thread :=
  { (((t.set .rcx u.1).set .r11 u.2.1).set d v).next with flags := u.2.2 }

/-- One instruction of thread `t` in memory `m`, giving the thread after it and the stores it buffers;
    locked instructions and `mfence` run only with an empty buffer and write memory directly. The bits
    an instruction leaves undefined are free per occurrence (vendors leave them free, occurrence by
    occurrence): `alu` and `div` take the occurrence's free flags, `hash` and `mac` the occurrence's
    free `rcx`/`r11`/flags word — only the defined bits are fixed, no function of flags, operands or
    history ties two occurrences together. -/
inductive Exec (hw : SHw) (start : Nat) (m : Bytes) (t : Thread) : SInstr → Thread → Bytes → Prop where
  | movRI (d : GReg) (imm : Nat) : Exec hw start m t (.movRI d imm) (t.set d imm).next m
  | movRR (d s : GReg) : Exec hw start m t (.movRR d s) (t.set d (t.reg s)).next m
  | load (d : GReg) (o : Mem) : Exec hw start m t (.load d o) (t.set d (read64 (t.view m) (t.addr o))).next m
  | store (o : Mem) (s : GReg) :
      Exec hw start m t (.store o s) { t.next with buf := t.buf ++ [⟨t.addr o, bytesOf (t.reg s)⟩] } m
  | alu (o : AluOp) (d s : GReg) (free : Flags) :
      Exec hw start m t (.alu o d s)
        { (t.set d (o.eval (t.reg d) (t.reg s))).next with flags := aluFlags free o (t.reg d) (t.reg
          s) } m
  | div (s : GReg) (free : Flags) : t.reg s ≠ 0 → (t.reg .rdx * wordMod + t.reg .rax) / t.reg s < wordMod →
      Exec hw start m t (.div s)
        { ((t.set .rax ((t.reg .rdx * wordMod + t.reg .rax) / t.reg s)).set .rdx
            ((t.reg .rdx * wordMod + t.reg .rax) % t.reg s)).next with
            flags := free } m
  | cmp (a b : GReg) : Exec hw start m t (.cmp a b) { t.next with flags := cmpFlags (t.reg a) (t.reg b) } m
  | jmp (k : Nat) : Exec hw start m t (.jmp k) { t with rip := k } m
  | jccTaken (cc : Cond) (k : Nat) : cc.holds t.flags = true → Exec hw start m t (.jcc cc k) { t with rip := k } m
  | jccNext (cc : Cond) (k : Nat) : cc.holds t.flags = false → Exec hw start m t (.jcc cc k) t.next m
  | locked (l : LockOp) (o : Mem) (r : GReg) (free : Flags) : t.buf = [] →
      Exec hw start m t (.locked l o r) (t.locked l r (read64 m (t.addr o)) free)
        (write64 m (t.addr o) (l.put (read64 m (t.addr o)) (t.reg r) (t.reg .rax)))
  | mfence : t.buf = [] → Exec hw start m t .mfence t.next m
  | hash (d a b : GReg) (u : Nat × Nat × Flags) :
      Exec hw start m t (.hash d a b) (t.afterRow u d (hw.hash (t.reg a)
        (t.reg b))) m
  | setcc (d : GReg) (cc : Cond) (v : Nat) : v ≤ 1 →
      (hw.freeTold t.rip t.entry = false → v = if cc.holds t.flags then 1 else 0) →
      Exec hw start m t (.setcc d cc) (t.set d (word (t.reg d / 256 * 256 + v))).next m
  | mac (d k a : GReg) (u : Nat × Nat × Flags) :
      Exec hw start m t (.mac d k a) (t.afterRow u d (hw.mac (hw.keyOf (t.reg k)
        start) (t.reg a))) m
  | lfence : Exec hw start m t .lfence t.next m

/-- What an instruction leaves undefined of `w` (`rcx`, `r11`, the flags as `Thread.free` gives them): the bits the
    hardware is free to choose, each at its place, `none` where the instruction defines them. -/
def SInstr.undef (w : Nat × Nat × Flags) : SInstr → List (Option Nat)
  | .alu .and .. | .alu .or .. | .alu .xor .. | .locked .and .. | .locked .or .. | .locked .xor .. =>
    [none, none, none, none, none, some w.2.2.af.toNat]
  | .locked (.bts _) .. | .locked (.btr _) .. =>
    [none, none, none, none, some w.2.2.pf.toNat, some w.2.2.af.toNat, some w.2.2.sf.toNat, some w.2.2.ov.toNat]
  | .alu .imul .. =>
    [none, none, some w.2.2.zf.toNat, none, some w.2.2.pf.toNat, some w.2.2.af.toNat, some w.2.2.sf.toNat]
  | .div _ => none :: none :: flagBits w.2.2
  | .hash d .. | .mac d .. =>
    (if d = .rcx then none else some w.1) :: (if d = .r11 then none else some w.2.1) :: flagBits w.2.2
  | _ => []
where
  /-- Every flag, in the order of `Flags`. -/
  flagBits (f : Flags) : List (Option Nat) :=
    [f.zf, f.cf, f.pf, f.af, f.sf, f.ov].map fun b => some b.toNat

/-- The word of thread `t` an instruction may leave undefined. -/
def Thread.free (t : Thread) : Nat × Nat × Flags := (t.reg .rcx, t.reg .r11, t.flags)

/-- The words of the 64-byte line of the address `a`, as records of kind `3`: a prefetcher that follows values
    reads the other words of a line it touches. -/
def lineWords (m : Bytes) (a : Nat) : List (Nat × Nat × Nat) :=
  ((List.range 8).map fun w => (3, read64 m (a / 64 * 64 + 8 * w), 0)) ++
    (if a % 64 > 56 then (List.range 8).map fun w => (3, read64 m ((a / 64 + 1) * 64 + 8 * w), 0) else [])

/-- What a locked instruction that finds the word `v` shows: its address, both words, and the word it is compared
    with. -/
def lockMicro (t : Thread) (m : Bytes) (l : LockOp) (o : Mem) (r : GReg) (v : Nat) : List (Nat × Nat × Nat) :=
  [(0, t.addr o, 0), (3, v, t.reg r), (2, if l = .cmpxchg then t.reg .rax else t.reg r, v)] ++ lineWords m (t.addr o)

/-- What an instruction of thread `t` over memory `m` shows a party sharing the core, as records `(kind, a, b)`:
    `0` the byte address it accesses (cache banks and 4K aliasing resolve below a line), `1` the operands of a
    division, `2` the operands of arithmetic or a comparison, `3` the words a memory access loads or stores,
    the word a store overwrites and the words of the line it touches (of a locked instruction and of a
    transient load too)
    (prefetchers follow values; kinds `2` and `3` count where the hardware's time depends on data), `4` the
    direction of a conditional jump (the predictor and the caches of code keep it), `5` the operands of an
    unkeyed hash (seen always); a register move and `setcc` show the value they write as kind `2` (the
    power, and so the frequency, follows every value written: Hertzbleed). -/
def SInstr.micro (t : Thread) (m : Bytes) : SInstr → List (Nat × Nat × Nat)
  | .load _ o => [(0, t.addr o, 0), (3, read64 (t.view m) (t.addr o), 0)] ++ lineWords (t.view m) (t.addr o)
  | .store o r => [(0, t.addr o, 0), (3, t.reg r, 0), (3, read64 (t.view m) (t.addr o), 0)] ++
      lineWords (t.view m) (t.addr o)
  | .locked l o r => lockMicro t m l o r (read64 m (t.addr o))
  | .clflush o => [(0, t.addr o, 0)]
  | .div r => [(1, t.reg .rdx * wordMod + t.reg .rax, t.reg r)]
  | .alu _ d r => [(2, t.reg d, t.reg r)]
  | .cmp a b => [(2, t.reg a, t.reg b)]
  | .jcc cc _ => [(4, t.rip, if cc.holds t.flags then 1 else 0)]
  | .hash _ a b => [(5, t.reg a, t.reg b)]
  | .mac _ k a => [(0, t.reg k, 0), (2, 0, t.reg a)]
  | .movRR _ s => [(2, t.reg s, 0)]
  | .movRI _ imm => [(2, word imm, 0)]
  | .setcc d cc => [(2, word (t.reg d / 256 * 256 + if cc.holds t.flags then 1 else 0), 0)]
  | _ => []

/-- The displacement of a memory operand has an encoding on x86-64: a sign-extended 32-bit number. -/
def Mem.encodable (o : Mem) : Bool := decide (o.disp < 2 ^ 31 ∨ (2 ^ 64 - 2 ^ 31 ≤ o.disp ∧ o.disp < 2 ^ 64))

/-- Every operand of the instruction has an encoding on x86-64 (a sign-extended 32-bit displacement, a
    64-bit immediate); an instruction without one is no instruction of the hardware, and no step of S,
    architectural or transient, runs it. Jump targets are instruction indices, whose byte offsets the
    assembler owes. -/
def SInstr.encodable : SInstr → Bool
  | .locked (.bts i) o _ | .locked (.btr i) o _ => decide (i < 64) && o.encodable
  | .load _ o | .store o _ | .locked _ o _ | .clflush o => o.encodable
  | .movRI _ imm => decide (imm < 2 ^ 64)
  | _ => true

/-- The host answer's stores as the buffer holds them: each store split into word-sized pendings
    (eight bytes from its start, the last partial), so the answer reaches memory word by word in
    separate drain steps, visible to a concurrent thread word by word as a real `copy_to_user` is,
    not atomically in one pending. -/
def wordPendings (ps : List Pending) : List Pending :=
  ps.flatMap fun p => (List.range ((p.bytes.length + 7) / 8)).map fun i =>
    ⟨p.addr + 8 * i, (p.bytes.drop (8 * i)).take 8⟩

/-- The choice `ch` of a transient run of thread `t` over memory `m` fits where the run stands: the next
    instruction runs transiently; the run is sent where the hardware may send it; a jump, a conditional jump, a
    load, `mfence`, a locked instruction, `clflush`, a faulting division or a system call stands where the
    choice names one, with a source that holds a word the core forwards. -/
def SpecStep.Fits (code : Nat → Option SInstr) (hw : SHw) (samp : Option Nat → Src → Option Nat) (start : Nat)
    (t : Thread) (m : Bytes) : SpecStep → Prop
  | .exec u => ∃ i t' m', code t.rip = some i ∧ i.encodable = true ∧ (i = .lfence → hw.specBarrier = false) ∧
    i ≠ .syscall ∧ Exec hw start m t i t' m' ∧ i.undef t'.free = i.undef u
  | .redirect _ => hw.specFollowsCode = false ∨ hw.rsbSafe = false ∨ hw.bhiSafe = false
  | .sls => ∃ k, code t.rip = some (.jmp k)
  | .branch target => ∃ cc k, code t.rip = some (.jcc cc k) ∧ (target = k ∨ target = t.rip + 1)
  | .bypass _ => hw.storeBypass = true ∧ ∃ d o, code t.rip = some (.load d o) ∧ o.encodable = true
  | .skip => code t.rip = some .mfence
  | .sample src _ => (∃ d o v, code t.rip = some (.load d o) ∧ o.encodable = true ∧ v < 2 ^ 64 ∧ samp (some (t.addr o))
    src = some v) ∨
      ∃ l o r v, code t.rip = some (.locked l o r) ∧ (SInstr.locked l o r).encodable = true ∧
        v < 2 ^ 64 ∧ samp (some (t.addr o)) src = some v
  | .locked _ => ∃ l o r, code t.rip = some (.locked l o r) ∧ (SInstr.locked l o r).encodable = true
  | .clflush => ∃ o, code t.rip = some (.clflush o) ∧ o.encodable = true
  | .divFault qs vs => ∃ r q v, code t.rip = some (.div r) ∧
      ¬ (t.reg r ≠ 0 ∧ (t.reg .rdx * wordMod + t.reg .rax) / t.reg r < wordMod) ∧ q < 2 ^ 64 ∧ v < 2 ^ 64 ∧ samp none qs
        = some q ∧
      samp none vs = some v
  | .pastCall => code t.rip = some .syscall

/-- A transient run of thread `t` over memory `m` along the script `sc`, showing `obs`: on a private copy, the
    thread executes instructions it later undoes. A conditional jump goes the predicted way, a load may bypass
    buffered stores or take a word from a named source (`samp`, `SState.sampleOf`), `mfence`, `lfence` (where a
    barrier), locked instructions, `clflush`, a faulting division and a system call do not stop it; it ends at
    any point or where a choice does not fit. The script holds every choice (the bits an instruction leaves undefined
    too) and no value. -/
inductive Transient (code : Nat → Option SInstr) (hw : SHw) (samp : Option Nat → Src → Option Nat) (start : Nat) :
    Thread → Bytes → List SpecStep → List (Nat × Nat × Nat) → Prop where
  | stop (t : Thread) (m : Bytes) : Transient code hw samp start t m [] []
  | exec {t t' : Thread} {m m' : Bytes} {i : SInstr} {sc : List SpecStep} {rest : List (Nat × Nat × Nat)}
    {u : Nat × Nat × Flags} :
      code t.rip = some i → i.encodable = true → (i = .lfence → hw.specBarrier = false) → i ≠ .syscall →
      Exec { hw with freeTold := fun _ _ => false } start m t i t' m' → i.undef t'.free = i.undef u →
      Transient code hw samp start t' m' sc rest →
      Transient code hw samp start t m (.exec u :: sc) (i.micro t m ++ rest)
  /-- An arbitrary redirect: only where speculation does not follow the code, or return or branch-history
    speculation can leave it (`rsbSafe`/`bhiSafe` false, row 12). -/
  | redirect {t : Thread} {m : Bytes} {target : Nat} {sc : List SpecStep} {rest : List (Nat × Nat × Nat)} :
      (hw.specFollowsCode = false ∨ hw.rsbSafe = false ∨ hw.bhiSafe = false) →
      Transient code hw samp start { t with rip := target } m sc rest →
      Transient code hw samp start t m (.redirect target :: sc) rest
  /-- Straight-line speculation: past a jump the run may go straight on, whatever the hardware's rows. -/
  | sls {t : Thread} {m : Bytes} {k : Nat} {sc : List SpecStep} {rest : List (Nat × Nat × Nat)} :
      code t.rip = some (.jmp k) → Transient code hw samp start t.next m sc rest →
      Transient code hw samp start t m (.sls :: sc) rest
  | branch {t : Thread} {m : Bytes} {cc : Cond} {k target : Nat} {sc : List SpecStep} {rest : List (Nat × Nat × Nat)} :
      code t.rip = some (.jcc cc k) → (target = k ∨ target = t.rip + 1) →
      Transient code hw samp start { t with rip := target } m sc rest →
      Transient code hw samp start t m (.branch target :: sc) ((4, t.rip, if cc.holds t.flags then 1 else 0) :: rest)
  | bypass {t : Thread} {m : Bytes} {d : GReg} {o : Mem} {sc : List SpecStep} {rest : List (Nat × Nat × Nat)} (nb : Nat)
    :
      hw.storeBypass = true → code t.rip = some (.load d o) → o.encodable = true →
      Transient code hw samp start (t.set d (read64 ((t.buf.take nb).foldl (fun m p => p.apply m) m) (t.addr o))).next m
        sc rest →
      Transient code hw samp start t m (.bypass nb :: sc) ((0, t.addr o, 0) ::
        (3, read64 ((t.buf.take nb).foldl (fun m p => p.apply m) m) (t.addr o), 0) ::
        (lineWords ((t.buf.take nb).foldl (fun m p => p.apply m) m) (t.addr o) ++ rest))
  | skip {t : Thread} {m : Bytes} {sc : List SpecStep} {rest : List (Nat × Nat × Nat)} :
      code t.rip = some .mfence → Transient code hw samp start t.next m sc rest →
      Transient code hw samp start t m (.skip :: sc) rest
  /-- A load takes a word the core may still hold, from the source the script names: a value memory held
      before an update, or a store in the buffer of any thread, forwarded to another address or sampled from the
      buffers of the core. -/
  | sample {t : Thread} {m : Bytes} {d : GReg} {o : Mem} {sc : List SpecStep} {rest : List (Nat × Nat × Nat)} (src :
    Src) (free : Flags)
      (v : Nat) :
      code t.rip = some (.load d o) → o.encodable = true → v < 2 ^ 64 → samp (some (t.addr o)) src = some v →
      Transient code hw samp start (t.set d (word v)).next m sc rest →
      Transient code hw samp start t m (.sample src free :: sc) ((0, t.addr o, 0) :: (3, v, 0) ::
        (lineWords (t.view m) (t.addr o) ++ rest))
  /-- A locked instruction runs transiently on the thread's view of memory whatever its buffer holds, which it
      takes in with its own write: `lock` is no speculation barrier. -/
  | lockedBuf {t m l o r free sc rest} :
      code t.rip = some (.locked l o r) → (SInstr.locked l o r).encodable = true →
      Transient code hw samp start { t.locked l r (read64 (t.view m) (t.addr o)) free with buf := [] }
        (write64 (t.view m) (t.addr o) (l.put (read64 (t.view m) (t.addr o)) (t.reg r) (t.reg .rax))) sc rest →
      Transient code hw samp start t m (.locked free :: sc)
        (lockMicro t (t.view m) l o r (read64 (t.view m) (t.addr o)) ++ rest)
  /-- `clflush` is no speculation barrier: it touches its line and the run goes on. -/
  | clflush {t : Thread} {m : Bytes} {o : Mem} {sc : List SpecStep} {rest : List (Nat × Nat × Nat)} :
      code t.rip = some (.clflush o) → o.encodable = true → Transient code hw samp start t.next m sc rest →
      Transient code hw samp start t m (.clflush :: sc) ((0, t.addr o, 0) :: rest)
  /-- A division that faults (by zero, or a quotient too wide) goes on transiently with a quotient and a remainder
      from the sources the script names (a stale quotient is forwarded, or zero). -/
  | divFault {t : Thread} {m : Bytes} {r : GReg} {sc : List SpecStep} {rest : List (Nat × Nat × Nat)} (qs vs : Src)
      (q v : Nat) :
      code t.rip = some (.div r) → ¬ (t.reg r ≠ 0 ∧ (t.reg .rdx * wordMod + t.reg .rax) / t.reg r < wordMod) →
      q < 2 ^ 64 → v < 2 ^ 64 → samp none qs = some q → samp none vs = some v →
      Transient code hw samp start ((t.set .rax q).set .rdx v).next m sc rest →
      Transient code hw samp start t m (.divFault qs vs :: sc) ((SInstr.div r).micro t m ++ rest)

  /-- A system call is no speculation barrier: the run goes on past it with the registers it has. -/
  | pastCall {t : Thread} {m : Bytes} {sc : List SpecStep} {rest : List (Nat × Nat × Nat)} :
      code t.rip = some .syscall → Transient code hw samp start t.next m sc rest →
      Transient code hw samp start t m (.pastCall :: sc) rest

  /-- A choice the run cannot take where it stands ends the run there, as the hardware squashes it: every script
      runs as far as it fits. -/
  | squash {t : Thread} {m : Bytes} {ch : SpecStep} {sc : List SpecStep} :
      ¬ ch.Fits code hw samp start t m → Transient code hw samp start t m (ch :: sc) []
  /-- A locked instruction may take the old word from a source as a load does: load value injection and buffer
      sampling reach locked reads too. -/
  | lockedSample {t m l o r free sc rest} (src : Src) (v : Nat) :
      code t.rip = some (.locked l o r) → (SInstr.locked l o r).encodable = true → v < 2 ^ 64 →
      samp (some (t.addr o)) src = some v →
      Transient code hw samp start { t.locked l r v free with buf := [] }
        (write64 (t.view m) (t.addr o) (l.put v (t.reg r) (t.reg .rax))) sc rest →
      Transient code hw samp start t m (.sample src free :: sc) (lockMicro t (t.view m) l o r v ++ rest)

end Gabbro.Core.S
