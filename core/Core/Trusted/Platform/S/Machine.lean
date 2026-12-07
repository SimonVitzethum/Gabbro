module

public import Mathlib.Data.Nat.Basic

/-
  Machine S: the part of x86-64 the language compiles to, and nothing else. Threads, each with the sixteen
  general-purpose registers, the flags a comparison sets and an instruction pointer; one byte memory shared by
  all threads, read and written eight bytes at a time in little-endian order; and the x86-TSO memory order: a
  store of a thread goes into the thread's store buffer first and reaches memory later, in order, eight bytes
  at once; a thread reads its own buffered stores; `mfence` and the locked instructions wait until the
  thread's buffer is empty. Instruction addresses are positions in the code; encoding the instructions into
  bytes is the assembler's part. S knows no devices and no capabilities.

  Two things are assumed and nothing else: that x86-64 hardware executes these instructions so, and that the
  operating system answers a system call within its contract (`Os`): it returns a value the contract allows,
  writes into the calling thread's memory only bytes the contract allows (through the thread's store
  buffer, as stores of the same core), starts a thread where the contract says, and ends a thread that
  exits. Every device a program uses is assumed emulated on S behind such calls.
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
      computes and the program cannot choose; no release function (a dictionary would invert it). -/
  | hash (d a b : GReg)
  /-- `setcc r`: `r` gets `1` when the condition holds on the flags and `0` otherwise, without a branch (the
      end of a comparison in constant time). -/
  | setcc (d : GReg) (cc : Cond)
  /-- `mac r, k, a`: `r` gets the hardware's keyed hash of `a` under the key the hardware's key store holds for
      the key region at the address in `k`; the key never enters memory or a register. -/
  | mac (d k a : GReg)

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
  /-- The key store of the hardware: the key of the key region at each address, held outside memory. -/
  keyOf : Nat → Nat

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
  | evict (line : Nat)
  | crash
  | fault (addr v : Nat)
  | glitch (k : Nat) (r : GReg) (v : Nat)

/-- One instruction of thread `t` in memory `m`, giving the thread after it and the stores it buffers;
    locked instructions and `mfence` run only with an empty buffer and write memory directly. -/
inductive Exec (hf hm : Nat → Nat → Nat) (hk : Nat → Nat) (m : Bytes) (t : Thread) : SInstr → Thread → Bytes → Prop where
  | movRI (d : GReg) (imm : Nat) : Exec hf hm hk m t (.movRI d imm) (t.set d imm).next m
  | movRR (d s : GReg) : Exec hf hm hk m t (.movRR d s) (t.set d (t.reg s)).next m
  | load (d : GReg) (o : Mem) : Exec hf hm hk m t (.load d o) (t.set d (read64 (t.view m) (t.addr o))).next m
  | store (o : Mem) (s : GReg) :
      Exec hf hm hk m t (.store o s) { t.next with buf := t.buf ++ [⟨t.addr o, bytesOf (t.reg s)⟩] } m
  | alu (o : AluOp) (d s : GReg) (f : Flags) :
      Exec hf hm hk m t (.alu o d s) { (t.set d (o.eval (t.reg d) (t.reg s))).next with flags := f } m
  | div (s : GReg) (f : Flags) : t.reg s ≠ 0 → (t.reg .rdx * wordMod + t.reg .rax) / t.reg s < wordMod →
      Exec hf hm hk m t (.div s)
        { ((t.set .rax ((t.reg .rdx * wordMod + t.reg .rax) / t.reg s)).set .rdx
            ((t.reg .rdx * wordMod + t.reg .rax) % t.reg s)).next with flags := f } m
  | cmp (a b : GReg) : Exec hf hm hk m t (.cmp a b) { t.next with flags := cmpFlags (t.reg a) (t.reg b) } m
  | jmp (k : Nat) : Exec hf hm hk m t (.jmp k) { t with rip := k } m
  | jccTaken (cc : Cond) (k : Nat) : cc.holds t.flags = true → Exec hf hm hk m t (.jcc cc k) { t with rip := k } m
  | jccNext (cc : Cond) (k : Nat) : cc.holds t.flags = false → Exec hf hm hk m t (.jcc cc k) t.next m
  | xchg (o : Mem) (r : GReg) : t.buf = [] →
      Exec hf hm hk m t (.xchg o r) (t.set r (read64 m (t.addr o))).next (write64 m (t.addr o) (t.reg r))
  | cmpxchgEq (o : Mem) (r : GReg) : t.buf = [] → word (read64 m (t.addr o)) = word (t.reg .rax) →
      Exec hf hm hk m t (.cmpxchg o r) { t.next with flags := cmpFlags (t.reg .rax) (read64 m (t.addr o)) }
        (write64 m (t.addr o) (t.reg r))
  | cmpxchgNe (o : Mem) (r : GReg) : t.buf = [] → word (read64 m (t.addr o)) ≠ word (t.reg .rax) →
      Exec hf hm hk m t (.cmpxchg o r)
        { (t.set .rax (read64 m (t.addr o))).next with flags := cmpFlags (t.reg .rax) (read64 m (t.addr o)) } m
  | mfence : t.buf = [] → Exec hf hm hk m t .mfence t.next m
  | hash (d a b : GReg) : Exec hf hm hk m t (.hash d a b) (t.set d (hf (t.reg a) (t.reg b))).next m
  | setcc (d : GReg) (cc : Cond) : Exec hf hm hk m t (.setcc d cc) (t.set d (if cc.holds t.flags then 1 else 0)).next m
  | mac (d k a : GReg) : Exec hf hm hk m t (.mac d k a) (t.set d (hm (hk (t.reg k)) (t.reg a))).next m

/-- The first thread of a start: at address `0`, every register zero. -/
def Thread.start : Thread := ⟨0, fun _ => 0, ⟨false, false, false⟩, [], false, 0⟩

/-- The state a program starts in: thread `0` at address `0`, memory and durable memory zero. -/
def SState.start : SState := ⟨fun j => if j = 0 then some Thread.start else none, fun _ => 0, fun _ => 0⟩

/-- The bytes `b` with the byte at `a` set to `v`. -/
def setByte (b : Bytes) (a v : Nat) : Bytes := fun x => if x = a then v % 256 else b x

/-- The state after thread `k` (as `t`) made a system call answered with `r` and the stores `ps`: the result in
    `rax`, the stores buffered, the thread ended when the call exits, and a new thread started at the least free
    index where the call spawns one. -/
def callState (os : Os) (s : SState) (k : Nat) (t : Thread) (r : Nat) (ps : List Pending) : SState :=
  ⟨fun j => if j = k then some { (t.set .rax r).next with buf := t.buf ++ ps, done := os.exits (t.reg .rax) }
    else match os.spawn (t.reg .rax) t.args with
      | some (entry, sp) => if (s.threads j).isNone ∧ (∀ j', j' < j → (s.threads j').isSome) then
          some ⟨entry, fun q => if q = .rsp then word sp else 0, ⟨false, false, false⟩, [], false, entry⟩
        else s.threads j
      | none => s.threads j, s.mem, s.durable⟩

/-- One step of S with the code `code`, the operating system `os` and the hardware `hw`: a thread executes an
    instruction, the oldest buffered store of a thread reaches memory, a thread makes a system call, which the
    operating system answers within its contract, a thread flushes a line to durable memory, or the cache writes
    a line back to durable memory by itself at any time; and, where the hardware does so, the machine crashes
    (every thread, buffer and cached value is lost, memory falls back to its durable contents, and the program
    starts again), a fault sets a byte, or a fault of the processor sets a register. A store buffer holds at most
    the hardware's depth. -/

inductive SStep (code : Nat → Option SInstr) (os : Os) (hw : SHw) : SState → SEv → SState → Prop where
  | exec {s : SState} {k : Nat} {t t' : Thread} {i : SInstr} {m' : Bytes} :
      s.threads k = some t → t.done = false → code t.rip = some i → Exec hw.hash hw.mac hw.keyOf s.mem t i t' m' →
      (∀ n, hw.bufLimit = some n → t'.buf.length ≤ n + 1) →
      SStep code os hw s (.exec k t.rip) ⟨fun j => if j = k then some t' else s.threads j, m', s.durable⟩
  | drain {s : SState} {k : Nat} {t : Thread} {p : Pending} {rest : List Pending} :
      s.threads k = some t → t.buf = p :: rest →
      SStep code os hw s (.drain k p)
        ⟨fun j => if j = k then some { t with buf := rest } else s.threads j, p.apply s.mem, s.durable⟩
  | call {s : SState} {k r : Nat} {t : Thread} {ps : List Pending} :
      s.threads k = some t → t.done = false → code t.rip = some .syscall →
      os.answer (t.reg .rax) t.args (t.view s.mem) r ps →
      SStep code os hw s (.call k (t.reg .rax) t.args r ps) (callState os s k t r ps)
  | flush {s : SState} {k : Nat} {t : Thread} {o : Mem} :
      s.threads k = some t → t.done = false → code t.rip = some (.clflush o) → t.buf = [] →
      SStep code os hw s (.flush k (t.addr o))
        ⟨fun j => if j = k then some t.next else s.threads j, s.mem,
          fun x => if t.addr o / 64 * 64 ≤ x ∧ x < t.addr o / 64 * 64 + 64 then s.mem x else s.durable x⟩
  | evict {s : SState} {line : Nat} :
      SStep code os hw s (.evict line)
        ⟨s.threads, s.mem, fun x => if line * 64 ≤ x ∧ x < line * 64 + 64 then s.mem x else s.durable x⟩
  | crash {s : SState} :
      hw.crashes = true → SStep code os hw s .crash ⟨fun j => if j = 0 then some Thread.start else none, s.durable, s.durable⟩
  | fault {s : SState} {a v : Nat} :
      hw.faults = true → SStep code os hw s (.fault a v) ⟨s.threads, setByte s.mem a v, setByte s.durable a v⟩
  | glitch {s : SState} {k : Nat} {t : Thread} {r : GReg} {v : Nat} :
      hw.cpuFaults = true → s.threads k = some t →
      SStep code os hw s (.glitch k r v) ⟨fun j => if j = k then some (t.set r v) else s.threads j, s.mem, s.durable⟩

end Gabbro.Core.S
