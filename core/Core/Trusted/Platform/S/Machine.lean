module

public import Mathlib.Data.Nat.Basic

/-
  Machine S: the part of x86-64 the language compiles to, and nothing else. Threads, each with the sixteen
  general-purpose registers, the flags a comparison sets and an instruction pointer; one byte memory shared by
  all threads, read and written eight bytes at a time in little-endian order; and the x86-TSO memory order: a
  store of a thread goes into the thread's store buffer first and reaches memory later, in order, eight bytes
  at once; a thread reads its own buffered stores; `mfence` and the locked instructions wait until the
  thread's buffer is empty. Instruction addresses are positions in the code; encoding the instructions into
  bytes is the assembler's part. S knows no devices and no capabilities. A thread may run ahead transiently
  (`Transient`): past a conditional jump the way the predictor says, to any address it predicts, past its own
  buffered stores, until a system call, an `lfence` where the hardware makes it a barrier, or any point; what
  its instructions touch and compute then stays measurable although the run is undone. A party outside the program may write any byte at any time (which
  bytes it may write is the host contract's: the regions given to it, `OutsideKeeps`).

  Two things are assumed and nothing else: that x86-64 hardware executes these instructions so (with the
  rows `hash` and `mac` as the target table gives them, `SHw.undef`), and that the
  operating system answers a system call within its contract (`Os`): it returns a value the contract allows,
  writes into the calling thread's memory only bytes the contract allows (through the thread's store
  buffer, as stores of the same core), starts a thread where the contract says, and ends a thread that
  exits. A device the program text declares is part of the host on S: it writes only the windows the program
  opens to it (`OutsideKeeps`).
-/

@[expose] public section

namespace Gabbro.Core.S

/-- The sixteen general-purpose registers of x86-64. -/
inductive GReg where
  | rax | rcx | rdx | rbx | rsp | rbp | rsi | rdi | r8 | r9 | r10 | r11 | r12 | r13 | r14 | r15
  deriving DecidableEq

/-- A memory operand `[base + disp]`. -/
structure Mem where
  base : GReg
  disp : Nat

/-- The two-operand arithmetic of S, each on 64-bit words. -/
inductive AluOp where
  | add | sub | and | or | xor | imul
  deriving DecidableEq

/-- The conditions of a conditional jump after a comparison: equal, not equal, below and above or equal
    (unsigned), less and greater or equal (signed). -/
inductive Cond where
  | e | ne | b | ae | l | ge
  deriving DecidableEq

/-- An instruction of S. -/
inductive SInstr where
  /-- `mov r, imm64`. -/
  | movRI (d : GReg) (imm : Nat)
  /-- `mov r, r`. -/
  | movRR (d s : GReg)
  /-- `mov r, qword [m]`. -/
  | load (d : GReg) (m : Mem)
  /-- `mov qword [m], r`. -/
  | store (m : Mem) (s : GReg)
  /-- `op d, s`: add, sub, and, or, xor, imul (the low 64 bits). -/
  | alu (o : AluOp) (d s : GReg)
  /-- `div s`: `rdx:rax` divided by `s`, quotient into `rax`, remainder into `rdx`. -/
  | div (s : GReg)
  /-- `cmp a, b`. -/
  | cmp (a b : GReg)
  /-- `jmp t`. -/
  | jmp (t : Nat)
  /-- `jcc t`. -/
  | jcc (cc : Cond) (t : Nat)
  /-- `xchg qword [m], r`, locked. -/
  | xchg (m : Mem) (r : GReg)
  /-- `lock cmpxchg qword [m], r`: compares with `rax`. -/
  | cmpxchg (m : Mem) (r : GReg)
  /-- `mfence`. -/
  | mfence
  /-- `syscall`: the number in `rax`, the arguments in `rdi rsi rdx r10 r8 r9`, the result into `rax`. -/
  | syscall
  /-- `clflush [m]`: makes the 64-byte line of the address durable, as memory holds it. -/
  | clflush (m : Mem)
  /-- The hash of the hardware (as the hash of A's rows): `d` gets the hash of `a` and `b`, a word the hardware
      computes and the program cannot choose; no release function (a dictionary would invert it). No x86-64
      instruction: a row of the target table, either an instruction sequence of the processor or a call to
      the host's service, so it leaves `rcx`, `r11` and the flags undefined, as `syscall` does. -/
  | hash (d a b : GReg)
  /-- `setcc r`: `r` gets `1` when the condition holds on the flags and `0` otherwise, without a branch (the
      end of a comparison in constant time). -/
  | setcc (d : GReg) (cc : Cond)
  /-- `mac r, k, a`: `r` gets the hardware's keyed hash of `a` under the key the hardware's key store holds for
      the key region at the address in `k`; the key never enters memory or a register of the program. No x86-64
      instruction: a row of the target table (a key store of the processor where every processor of the
      architecture has one, otherwise the host's key service behind a call), leaving `rcx`, `r11` and the
      flags undefined; that it computes `SHw.mac` in time independent of its data is the row's assumption. -/
  | mac (d k a : GReg)
  /-- `lfence`: no later instruction of the thread runs, even transiently, before every earlier one is done. -/
  | lfence

/-- Words of S are 64 bits wide. -/
def wordMod : Nat := 2 ^ 64

/-- A value as a 64-bit word. -/
def word (n : Nat) : Nat := n % wordMod

/-- A word as a signed integer (two's complement). -/
def signed (n : Nat) : Int := if word n < 2 ^ 63 then (word n : Int) else (word n : Int) - wordMod

/-- The result of an arithmetic operation, as hardware computes it. -/
def AluOp.eval : AluOp → Nat → Nat → Nat
  | .add, a, b => word (a + b)
  | .sub, a, b => word (a + wordMod - word b)
  | .and, a, b => Nat.land (word a) (word b)
  | .or, a, b => Nat.lor (word a) (word b)
  | .xor, a, b => Nat.xor (word a) (word b)
  | .imul, a, b => word (a * b)

/-- The flags a comparison sets, as the conditions read them: zero, carry (unsigned below), and signed
    less (sign differs from overflow). -/
structure Flags where
  zf : Bool
  cf : Bool
  lt : Bool

/-- The flags of `cmp a, b`. -/
def cmpFlags (a b : Nat) : Flags := ⟨decide (word a = word b), decide (word a < word b), decide (signed a < signed b)⟩

/-- The flags of a logical result: zero as the result is, no carry, and less as its sign (no overflow). -/
def logicFlags (r : Nat) : Flags := ⟨decide (word r = 0), false, decide (signed r < 0)⟩

/-- The flags an arithmetic instruction sets, as x86-64 defines them: `add` its zero, carry and the sign of the
    exact signed sum (sign differs from overflow), `sub` those of a comparison, a logical operation those of its
    result; `imul` its carry (the signed product does not fit), the flags it leaves undefined come from the
    processor (`undef`). -/
def aluFlags (undef : Nat → Nat → Flags) : AluOp → Nat → Nat → Flags
  | .add, a, b => ⟨decide (word (a + b) = 0), decide (wordMod ≤ word a + word b), decide (signed a + signed b < 0)⟩
  | .sub, a, b => cmpFlags a b
  | .and, a, b => logicFlags (Nat.land (word a) (word b))
  | .or, a, b => logicFlags (Nat.lor (word a) (word b))
  | .xor, a, b => logicFlags (Nat.xor (word a) (word b))
  | .imul, a, b => { undef a b with cf := decide (signed (a * b) ≠ signed a * signed b) }

/-- Whether a condition holds under the flags. -/
def Cond.holds : Cond → Flags → Bool
  | .e, f => f.zf
  | .ne, f => !f.zf
  | .b, f => f.cf
  | .ae, f => !f.cf
  | .l, f => f.lt
  | .ge, f => !f.lt

/-- A byte memory. -/
abbrev Bytes := Nat → Nat

/-- The 64-bit word at address `a`, little-endian. -/
def read64 (m : Bytes) (a : Nat) : Nat :=
  ((List.range 8).map fun k => m (a + k) % 256 * 256 ^ k).sum

/-- The memory with the word `v` stored at address `a`, little-endian. -/
def write64 (m : Bytes) (a v : Nat) : Bytes :=
  fun x => if a ≤ x ∧ x < a + 8 then v / 256 ^ (x - a) % 256 else m x

/-- A buffered store: bytes written at consecutive addresses from `addr`, reaching memory at once. -/
structure Pending where
  addr : Nat
  bytes : List Nat

/-- The memory with a buffered store applied. -/
def Pending.apply (p : Pending) (m : Bytes) : Bytes :=
  fun x => if p.addr ≤ x ∧ x < p.addr + p.bytes.length then (p.bytes.getD (x - p.addr) 0) else m x

/-- The eight bytes of the word `v`, little-endian. -/
def bytesOf (v : Nat) : List Nat := (List.range 8).map fun k => v / 256 ^ k % 256

/-- One thread of S. -/
structure Thread where
  rip : Nat
  reg : GReg → Nat
  flags : Flags
  /-- The thread's store buffer, oldest first. -/
  buf : List Pending
  /-- The thread has exited. -/
  done : Bool
  /-- The address the thread started at: it names the context of the program the thread runs. -/
  entry : Nat

/-- The memory as thread `t` reads it: memory with its own buffered stores applied, oldest first. -/
def Thread.view (t : Thread) (m : Bytes) : Bytes := t.buf.foldl (fun m p => p.apply m) m

/-- The address of a memory operand. -/
def Thread.addr (t : Thread) (o : Mem) : Nat := word (t.reg o.base + o.disp)

/-- Set a register. -/
def Thread.set (t : Thread) (r : GReg) (v : Nat) : Thread :=
  { t with reg := fun q => if q = r then word v else t.reg q }

/-- Continue at the next instruction. -/
def Thread.next (t : Thread) : Thread := { t with rip := t.rip + 1 }

/-- The state of S: the threads, the memory, and its durable contents, which survive a crash. -/
structure SState where
  threads : Nat → Option Thread
  mem : Bytes
  durable : Bytes
  /-- The words memory held before an update since the start (a store reaching memory, a locked write, a write of
      an outside party), with the thread that made it (none: an outside party) and whether a fence of that thread
      came after it: what the buffers and caches of a core may still hand a transient load (store bypass,
      buffer sampling), as A's `State.bypass`. -/
  stale : List (Option Nat × Nat × Bool) := []
  /-- The crashes since the machine first started: the start the machine is in. -/
  starts : Nat := 0

/-- What the hardware may do beyond executing the program (crash, change a byte of memory, or change a register
    of a thread), how deep its store buffers are, and the functions it computes (`hash`, and the keyed hash
    `mac`, the release function). -/
structure SHw where
  crashes : Bool
  faults : Bool
  /-- With `some n`, a store buffer holds at most `n + 1` stores; every x86-64 processor holds at least one,
      and they differ in how many more. -/
  bufLimit : Option Nat
  cpuFaults : Bool
  /-- The function the `hash` instruction computes: one function of its two operands. -/
  hash : Nat → Nat → Nat
  /-- The keyed hash the `mac` instruction computes, of a key word and a data word. -/
  mac : Nat → Nat → Nat
  /-- The key store of the hardware: the key of the key region at each address in each start, held outside
      memory and lost at a crash (a volatile key store, as A's and B's, whose keys belong to one creation of a key
      cell); a key region is created at most once at an address in a start (`CryptoHygiene`), so each creation
      has its own key. -/
  keyOf : Nat → Nat → Nat
  /-- The flags `imul` leaves undefined, and the flags of `div` (all undefined), as this processor sets them:
      a fixed function of the flags before and the operands, which processors of different vendors may choose
      differently. -/
  imulFlags : Flags → Nat → Nat → Flags
  divFlags : Flags → Nat → Nat → Flags
  /-- The address `syscall` leaves in `rcx` for the instruction at an index: its byte address in the image. -/
  retAddr : Nat → Nat
  /-- The word `syscall` leaves in `r11` for the flags of S: the whole flags register, with its fixed bits and
      the bits S does not model as this processor and system set them. -/
  rflags : Flags → Nat
  /-- Whether the processor runs the instructions of S other than memory accesses, conditional jumps and
      divisions in time independent of their operands (the row `dataIndependent` selects it). -/
  doit : Bool
  /-- Whether `lfence` stops transient execution along the path it lies on (the row `speculationBarrier`
      selects it); a transient run redirected to another address (`Transient.redirect`) does not pass the
      fence, so the barrier stops only what reaches it. Leaks through the buffers of the core that S does not
      model (fill buffers, load ports: MDS, LVI) are excluded by the rows of the hardware choice, a named
      assumption. -/
  specBarrier : Bool
  /-- What the rows `hash` and `mac` leave in `rcx`, `r11` and the flags, as functions of the instruction's
      address, the flags before and their data words (a row reached by a system call leaves the return address
      and the old flags; a row writes no memory and leaves no key material there, and leaves every register
      outside S, such as the vector registers AES-NI or SHA-NI use, cleared: part of the row's named assumption). -/
  undef : Nat → Flags → Nat → Nat → Nat × Nat × Flags
  /-- Whether a transient load may sample the buffers of the core: values other threads' updates overwrote and
      stores in other threads' buffers (the row `bufferSamplingOff` clears it). -/
  sampling : Bool
  /-- Whether speculation follows the code: a transient run is redirected only at a conditional branch (the row
      `speculationFollowsCode` selects it). -/
  specFollowsCode : Bool

/-- The contract of the operating system for system calls: for call `n` with arguments `args` and the
    memory as the thread reads it, the results it may return, the stores it may make into the thread's
    memory, whether the call starts a thread (at the instruction and with the stack the contract names), and
    whether it ends the calling thread. Which calls are the program's inputs, outputs and mappings of memory
    its rules say (`SysIO`). -/
structure Os where
  /-- `answer n args view r ps`: the call may return `r` and make the stores `ps`. -/
  answer : Nat → List Nat → Bytes → Nat → List Pending → Prop
  /-- The call starts a new thread at instruction `entry` with stack pointer `sp`, if any. -/
  spawn : Nat → List Nat → Option (Nat × Nat)
  /-- The call ends the calling thread. -/
  exits : Nat → Bool
  /-- The addresses the operating system backs with persistent memory: only their bytes survive a crash; every
      other byte of a new start reads zero, as a reboot loses volatile memory. -/
  persistent : Nat → Bool
  /-- The registers and flags the first thread starts with (a real loader leaves a stack pointer and more;
      nothing fixes them, so a program may not rely on any value). After a crash the environment chooses them
      anew. -/
  startRegs : GReg → Nat
  startFlags : Flags
  /-- The registers other than the stack pointer and the flags a thread a call starts begins with, chosen from
      the call, its arguments and the caller's registers and flags (a real kernel may copy the caller's
      registers, as `clone` does, or set any others), so a program may rely on none of them. -/
  spawnRegs : Nat → List Nat → (GReg → Nat) → Flags → GReg → Nat
  spawnFlags : Nat → List Nat → (GReg → Nat) → Flags → Flags

/-- The arguments of a system call. -/
def Thread.args (t : Thread) : List Nat := [t.reg .rdi, t.reg .rsi, t.reg .rdx, t.reg .r10, t.reg .r8, t.reg .r9]

/-- What a step of S shows: thread `k` executed the instruction at `rip`, a buffered store of thread `k`
    reached memory, thread `k` made a system call with its number, arguments, result and stores, thread `k`
    flushed the line of an address, a cache line was written back to durable memory by itself, the machine
    crashed, a fault set a byte, or a fault of the processor set a register of a thread. -/
inductive SEv where
  | exec (k rip : Nat)
  | drain (k : Nat) (p : Pending)
  | call (k n : Nat) (args : List Nat) (r : Nat) (ps : List Pending)
  | flush (k addr : Nat)
  | evict (word : Nat)
  | crash
  | fault (addr v : Nat)
  | glitch (k : Nat) (r : GReg) (v : Nat)
  | spec (k : Nat) (preds : List Nat) (obs : List (Nat × Nat × Nat))
  | outside (party a v : Nat)

/-- The thread after a row of the target table: `rcx`, `r11` and the flags as `u` gives them, `d` holds `v`. -/
def Thread.afterRow (t : Thread) (u : Nat × Nat × Flags) (d : GReg) (v : Nat) : Thread :=
  { (((t.set .rcx u.1).set .r11 u.2.1).set d v).next with flags := u.2.2 }

/-- One instruction of thread `t` in memory `m`, giving the thread after it and the stores it buffers;
    locked instructions and `mfence` run only with an empty buffer and write memory directly. -/
inductive Exec (hw : SHw) (start : Nat) (m : Bytes) (t : Thread) : SInstr → Thread → Bytes → Prop where
  | movRI (d : GReg) (imm : Nat) : Exec hw start m t (.movRI d imm) (t.set d imm).next m
  | movRR (d s : GReg) : Exec hw start m t (.movRR d s) (t.set d (t.reg s)).next m
  | load (d : GReg) (o : Mem) : Exec hw start m t (.load d o) (t.set d (read64 (t.view m) (t.addr o))).next m
  | store (o : Mem) (s : GReg) :
      Exec hw start m t (.store o s) { t.next with buf := t.buf ++ [⟨t.addr o, bytesOf (t.reg s)⟩] } m
  | alu (o : AluOp) (d s : GReg) :
      Exec hw start m t (.alu o d s)
        { (t.set d (o.eval (t.reg d) (t.reg s))).next with flags := aluFlags (hw.imulFlags t.flags) o (t.reg d) (t.reg s) } m
  | div (s : GReg) : t.reg s ≠ 0 → (t.reg .rdx * wordMod + t.reg .rax) / t.reg s < wordMod →
      Exec hw start m t (.div s)
        { ((t.set .rax ((t.reg .rdx * wordMod + t.reg .rax) / t.reg s)).set .rdx
            ((t.reg .rdx * wordMod + t.reg .rax) % t.reg s)).next with flags := hw.divFlags t.flags (t.reg .rdx * wordMod + t.reg .rax) (t.reg s) } m
  | cmp (a b : GReg) : Exec hw start m t (.cmp a b) { t.next with flags := cmpFlags (t.reg a) (t.reg b) } m
  | jmp (k : Nat) : Exec hw start m t (.jmp k) { t with rip := k } m
  | jccTaken (cc : Cond) (k : Nat) : cc.holds t.flags = true → Exec hw start m t (.jcc cc k) { t with rip := k } m
  | jccNext (cc : Cond) (k : Nat) : cc.holds t.flags = false → Exec hw start m t (.jcc cc k) t.next m
  | xchg (o : Mem) (r : GReg) : t.buf = [] →
      Exec hw start m t (.xchg o r) (t.set r (read64 m (t.addr o))).next (write64 m (t.addr o) (t.reg r))
  | cmpxchgEq (o : Mem) (r : GReg) : t.buf = [] → word (read64 m (t.addr o)) = word (t.reg .rax) →
      Exec hw start m t (.cmpxchg o r) { t.next with flags := cmpFlags (t.reg .rax) (read64 m (t.addr o)) }
        (write64 m (t.addr o) (t.reg r))
  | cmpxchgNe (o : Mem) (r : GReg) : t.buf = [] → word (read64 m (t.addr o)) ≠ word (t.reg .rax) →
      Exec hw start m t (.cmpxchg o r)
        { (t.set .rax (read64 m (t.addr o))).next with flags := cmpFlags (t.reg .rax) (read64 m (t.addr o)) } m
  | mfence : t.buf = [] → Exec hw start m t .mfence t.next m
  | hash (d a b : GReg) :
      Exec hw start m t (.hash d a b) (t.afterRow (hw.undef t.rip t.flags (t.reg a) (t.reg b)) d (hw.hash (t.reg a) (t.reg b))) m
  | setcc (d : GReg) (cc : Cond) :
      Exec hw start m t (.setcc d cc) (t.set d (word (t.reg d / 256 * 256 + if cc.holds t.flags then 1 else 0))).next m
  | mac (d k a : GReg) :
      Exec hw start m t (.mac d k a) (t.afterRow (hw.undef t.rip t.flags 0 (t.reg a)) d (hw.mac (hw.keyOf (t.reg k) start) (t.reg a))) m
  | lfence : Exec hw start m t .lfence t.next m

/-- What an instruction of thread `t` over memory `m` shows a party sharing the core, as records `(kind, a, b)`:
    `0` the byte address it accesses (cache banks and 4K aliasing resolve below a line), `1` the operands of a
    division, `2` the operands of arithmetic or a comparison, `3` the words a memory access loads or stores
    (prefetchers follow values; kinds `2` and `3` count where the hardware's time depends on data), `4` the
    direction of a conditional jump (the predictor and the caches of code keep it). -/
def SInstr.micro (t : Thread) (m : Bytes) : SInstr → List (Nat × Nat × Nat)
  | .load _ o => [(0, t.addr o, 0), (3, read64 (t.view m) (t.addr o), 0)]
  | .store o r => [(0, t.addr o, 0), (3, t.reg r, 0)]
  | .xchg o r | .cmpxchg o r => [(0, t.addr o, 0), (3, read64 m (t.addr o), t.reg r)]
  | .clflush o => [(0, t.addr o, 0)]
  | .div r => [(1, t.reg .rdx * wordMod + t.reg .rax, t.reg r)]
  | .alu _ d r => [(2, t.reg d, t.reg r)]
  | .cmp a b => [(2, t.reg a, t.reg b)]
  | .jcc cc _ => [(4, t.rip, if cc.holds t.flags then 1 else 0)]
  | _ => []

/-- A transient run of thread `t` over memory `m` along the predictions `ps`, showing the records `obs`: on a
    private copy of its registers, buffer and memory, the thread executes instructions it later undoes. Where
    the predictor speaks (the environment trains it, so `ps` is the environment's), a conditional jump goes the
    predicted way and any instruction may be taken for a jump to the predicted address (straight-line
    speculation, branch-type confusion); elsewhere a jump resolves with the real flags. A load may read memory
    past the thread's own newer buffered stores (a bypassed store; older ones may still forward to it) or take any
    word the core still holds (`samp`: a value memory held before an update, unless a barrier fence of its
    writer came since, or a store in any thread's buffer), `mfence` does not stop it, `lfence` only where
    the hardware makes it a barrier, and it ends at any point, before a system call, or at an instruction that
    cannot run. -/
inductive Transient (code : Nat → Option SInstr) (hw : SHw) (samp : Nat → Prop) :
    Thread → Bytes → List Nat → List (Nat × Nat × Nat) → Prop where
  | stop (t : Thread) (m : Bytes) : Transient code hw samp t m [] []
  | exec {t t' : Thread} {m m' : Bytes} {i : SInstr} {ps : List Nat} {rest : List (Nat × Nat × Nat)} :
      code t.rip = some i → (i = .lfence → hw.specBarrier = false) → i ≠ .syscall → (∃ st, Exec hw st m t i t' m') →
      Transient code hw samp t' m' ps rest → Transient code hw samp t m ps (i.micro t m ++ rest)
  | redirect {t : Thread} {m : Bytes} {target : Nat} {ps : List Nat} {rest : List (Nat × Nat × Nat)} :
      hw.specFollowsCode = false →
      Transient code hw samp { t with rip := target } m ps rest → Transient code hw samp t m (target :: ps) rest
  | branch {t : Thread} {m : Bytes} {cc : Cond} {k target : Nat} {ps : List Nat} {rest : List (Nat × Nat × Nat)} :
      code t.rip = some (.jcc cc k) → (target = k ∨ target = t.rip + 1) →
      Transient code hw samp { t with rip := target } m ps rest → Transient code hw samp t m (target :: ps) rest
  | bypass {t : Thread} {m : Bytes} {d : GReg} {o : Mem} {ps : List Nat} {rest : List (Nat × Nat × Nat)} (nb : Nat) :
      code t.rip = some (.load d o) →
      Transient code hw samp (t.set d (read64 ((t.buf.take nb).foldl (fun m p => p.apply m) m) (t.addr o))).next m ps rest →
      Transient code hw samp t m ps ((0, t.addr o, 0) ::
        (3, read64 ((t.buf.take nb).foldl (fun m p => p.apply m) m) (t.addr o), 0) :: rest)
  | skip {t : Thread} {m : Bytes} {ps : List Nat} {rest : List (Nat × Nat × Nat)} :
      code t.rip = some .mfence → Transient code hw samp t.next m ps rest → Transient code hw samp t m ps rest
  /-- A load takes a word the core may still hold (`samp`): a value memory held before an update, or a store in the
      buffer of any thread, forwarded to another address or sampled from the buffers of the core. -/
  | sample {t : Thread} {m : Bytes} {d : GReg} {o : Mem} {ps : List Nat} {rest : List (Nat × Nat × Nat)} (v : Nat) :
      code t.rip = some (.load d o) → samp v → Transient code hw samp (t.set d (word v)).next m ps rest →
      Transient code hw samp t m ps ((0, t.addr o, 0) :: (3, v, 0) :: rest)

/-- The first thread of a start: at address `0`, with the registers and flags `r`, `f` the environment chose. -/
def Thread.start (r : GReg → Nat) (f : Flags) : Thread := ⟨0, fun q => word (r q), f, [], false, 0⟩

/-- The state a program starts in under `os`: thread `0` at address `0` with the registers the operating system
    chose, memory and durable memory zero. -/
def SState.start (os : Os) : SState :=
  ⟨fun j => if j = 0 then some (Thread.start os.startRegs os.startFlags) else none, fun _ => 0, fun _ => 0, [], 0⟩

/-- The bytes `b` with the byte at `a` set to `v`. -/
def setByte (b : Bytes) (a v : Nat) : Bytes := fun x => if x = a then v % 256 else b x

/-- The state after thread `k` (as `t`) made a system call answered with `r` and the stores `ps`: the result in
    `rax`, the return address in `rcx` and the flags in `r11` (as `syscall` overwrites both on x86-64), the
    stores buffered, the thread ended when the call exits, and a new thread started at the least free
    index where the call spawns one. -/
def callState (os : Os) (hw : SHw) (s : SState) (k : Nat) (t : Thread) (r : Nat) (ps : List Pending) : SState :=
  ⟨fun j => if j = k then some { (((t.set .rax r).set .rcx (hw.retAddr (t.rip + 1))).set .r11 (hw.rflags t.flags)).next with
      buf := t.buf ++ ps, done := os.exits (t.reg .rax) }
    else match os.spawn (t.reg .rax) t.args with
      | some (entry, sp) => if (s.threads j).isNone ∧ (∀ j', j' < j → (s.threads j').isSome) then
          some ⟨entry, fun q => if q = .rsp then word sp else word (os.spawnRegs (t.reg .rax) t.args t.reg t.flags q),
            os.spawnFlags (t.reg .rax) t.args t.reg t.flags, [], false, entry⟩
        else s.threads j
      | none => s.threads j, s.mem, s.durable, s.stale, s.starts⟩

/-- One step of S with the code `code`, the operating system `os` and the hardware `hw`: a thread executes an
    instruction, the oldest buffered store of a thread reaches memory, a thread makes a system call, which the
    operating system answers within its contract, a thread flushes a line to durable memory, or the cache writes
    a word back to durable memory by itself at any time (only eight aligned bytes reach durable memory at once,
    the power-fail atomicity every vendor guarantees, so a line may tear); and, where the hardware does so, the machine crashes
    (every thread, buffer and cached value is lost, the persistent memory falls back to its durable contents and all other memory to zero, and the program
    starts again), a fault sets a byte, or a fault of the processor sets a register. A store buffer holds at most
    the hardware's depth. -/

inductive SStep (code : Nat → Option SInstr) (os : Os) (hw : SHw) : SState → SEv → SState → Prop where
  | exec {s : SState} {k : Nat} {t t' : Thread} {i : SInstr} {m' : Bytes} :
      s.threads k = some t → t.done = false → code t.rip = some i → Exec hw s.starts s.mem t i t' m' →
      (∀ n, hw.bufLimit = some n → t'.buf.length ≤ n + 1) →
      SStep code os hw s (.exec k t.rip) ⟨fun j => if j = k then some t' else s.threads j, m', s.durable,
        (match i with
        | .xchg o _ | .cmpxchg o _ => (some k, read64 s.mem (t.addr o), false) :: s.stale
        | .lfence | .mfence => s.stale.map fun e => if e.1 = some k then (e.1, e.2.1, true) else e
        | _ => s.stale), s.starts⟩
  | drain {s : SState} {k : Nat} {t : Thread} {p : Pending} {rest : List Pending} :
      s.threads k = some t → t.buf = p :: rest →
      SStep code os hw s (.drain k p)
        ⟨fun j => if j = k then some { t with buf := rest } else s.threads j, p.apply s.mem, s.durable,
          (some k, read64 s.mem p.addr, false) :: s.stale, s.starts⟩
  | call {s : SState} {k r : Nat} {t : Thread} {ps : List Pending} :
      s.threads k = some t → t.done = false → code t.rip = some .syscall →
      ((os.spawn (t.reg .rax) t.args).isSome → t.buf = []) →
      os.answer (t.reg .rax) t.args (t.view s.mem) r ps →
      SStep code os hw s (.call k (t.reg .rax) t.args r ps) (callState os hw s k t r ps)
  | flush {s : SState} {k : Nat} {t : Thread} {o : Mem} :
      s.threads k = some t → t.done = false → code t.rip = some (.clflush o) → t.buf = [] →
      SStep code os hw s (.flush k (t.addr o))
        ⟨fun j => if j = k then some t.next else s.threads j, s.mem,
          fun x => if t.addr o / 64 * 64 ≤ x ∧ x < t.addr o / 64 * 64 + 64 ∧ os.persistent x = true then s.mem x
            else s.durable x, s.stale, s.starts⟩
  | evict {s : SState} {w : Nat} :
      SStep code os hw s (.evict w)
        ⟨s.threads, s.mem, fun x => if w * 8 ≤ x ∧ x < w * 8 + 8 ∧ os.persistent x = true then s.mem x
          else s.durable x, s.stale, s.starts⟩
  | crash {s : SState} {r : GReg → Nat} {f : Flags} :
      hw.crashes = true → SStep code os hw s .crash
        ⟨fun j => if j = 0 then some (Thread.start r f) else none, fun x => if os.persistent x then s.durable x else 0,
          s.durable, [], s.starts + 1⟩
  | fault {s : SState} {a v : Nat} :
      hw.faults = true → SStep code os hw s (.fault a v)
        ⟨s.threads, setByte s.mem a v, if os.persistent a then setByte s.durable a v else s.durable, s.stale, s.starts⟩
  | glitch {s : SState} {k : Nat} {t : Thread} {r : GReg} {v : Nat} :
      hw.cpuFaults = true → s.threads k = some t →
      SStep code os hw s (.glitch k r v) ⟨fun j => if j = k then some (t.set r v) else s.threads j, s.mem, s.durable, s.stale, s.starts⟩
  | spec {s : SState} {k : Nat} {t : Thread} {ps : List Nat} {obs : List (Nat × Nat × Nat)} :
      s.threads k = some t → t.done = false →
      Transient code hw (fun v => (∃ e ∈ s.stale, e.2.1 = v ∧ (e.1 = some k ∨ hw.sampling = true) ∧
          (e.2.2 = true → hw.specBarrier = false)) ∨
        ∃ j u p, s.threads j = some u ∧ (j = k ∨ hw.sampling = true) ∧ p ∈ u.buf ∧
          read64 (p.apply fun _ => 0) p.addr = v) t s.mem ps obs →
      SStep code os hw s (.spec k ps obs) s
  | outside {s : SState} {party a v : Nat} :
      SStep code os hw s (.outside party a v) ⟨s.threads, setByte s.mem a v, s.durable,
        (none, read64 s.mem (a / 8 * 8), false) :: s.stale, s.starts⟩

end Gabbro.Core.S
