module

public import Mathlib.Data.Nat.Basic
public import Core.Trusted.Properties2

/-
  Machine S: the part of x86-64 the language compiles to, and nothing else. Threads, each with the sixteen
  general-purpose registers, the flags a comparison sets and an instruction pointer; one byte memory shared by
  all threads, read and written eight bytes at a time in little-endian order; and the x86-TSO memory order: a
  store of a thread goes into the thread's store buffer first and reaches memory later, in order, eight bytes
  at once; a thread reads its own buffered stores; `mfence` and the locked instructions wait until the
  thread's buffer is empty. Instruction addresses are positions in the code; encoding the instructions into
  bytes is the assembler's part. S knows no devices and no capabilities. A thread may run ahead transiently
  (`Transient`): past a conditional jump the way the predictor says, to any address it predicts, past its own
  buffered stores and past a system call, until an `lfence` where the hardware makes it a barrier, or any point; what
  its instructions touch and compute then stays measurable although the run is undone. A party outside the program may write any byte at any time (which
  bytes a confined party may write is the host contract's: the regions given to it, `OutsideKeeps`).

  Two things are assumed and nothing else: that x86-64 hardware executes these instructions so (with the
  rows `hash` and `mac` as the target table gives them, `SHw.undef`), and that the
  operating system answers a system call within its contract (`Os`): it returns a value the contract allows,
  writes into the calling thread's memory only bytes the contract allows (through the thread's store
  buffer, as stores of the same core), starts a thread where the contract says, and ends a thread that
  exits. A device the program text declares is part of the host on S; where the row `confined` names it, it
  reads and writes only the windows the program opens to it (`OutsideKeeps`).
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
  /-- `clflush [m]`: issues the write-back of the 64-byte line of the address to durable memory, which completes
      at a later step with the line as memory holds it then (`SStep.flushDone`). -/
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
      flags undefined; that it computes `SHw.mac` in time independent of its data, and begins with a speculation
      barrier (`lfence`), so no mispredicted path reaches it, is the row's assumption. -/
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
  /-- The operation and the operands of the instruction that set the flags last (as one number: a tag, `0` for a
      comparison or a subtraction, `1` an addition, `2`, `3`, `4` a logical and, or, exclusive or, then the two
      operands): the flags x86-64 holds besides these three (parity, auxiliary carry, sign and overflow) follow
      them, and `syscall` copies the whole register into `r11` (`SHw.rflags`). -/
  src : Nat

/-- The flags of `cmp a, b`. -/
def cmpFlags (a b : Nat) : Flags :=
  ⟨decide (word a = word b), decide (word a < word b), decide (signed a < signed b), word a * wordMod + word b⟩

/-- The flags of a logical result: zero as the result is, no carry, and less as its sign (no overflow); the
    flags x86-64 leaves undefined after a logical operation (auxiliary carry) come from the processor (`undef`,
    which may keep them from before), the others follow the operation and its operands. -/
def logicFlags (undef : Nat → Nat → Flags) (tag a b r : Nat) : Flags :=
  ⟨decide (word r = 0), false, decide (signed r < 0),
    ((undef a b).src * 8 + tag) * wordMod * wordMod + word a * wordMod + word b⟩

/-- The flags an arithmetic instruction sets, as x86-64 defines them: `add` its zero, carry and the sign of the
    exact signed sum (sign differs from overflow), `sub` those of a comparison, a logical operation those of its
    result; `imul` its carry (the signed product does not fit), the flags it leaves undefined come from the
    processor (`undef`). -/
def aluFlags (undef : Nat → Nat → Flags) : AluOp → Nat → Nat → Flags
  | .add, a, b => ⟨decide (word (a + b) = 0), decide (wordMod ≤ word a + word b), decide (signed a + signed b < 0),
      (wordMod + word a) * wordMod + word b⟩
  | .sub, a, b => cmpFlags a b
  | .and, a, b => logicFlags undef 2 a b (Nat.land (word a) (word b))
  | .or, a, b => logicFlags undef 3 a b (Nat.lor (word a) (word b))
  | .xor, a, b => logicFlags undef 4 a b (Nat.xor (word a) (word b))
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
  /-- The words memory held before an update since the machine first started (a store reaching memory, a locked
      write, a write of an outside party, a fault), with the thread that made it (none: an outside party or a
      fault), the address of the word, its value then, and the threads that executed a fence after it: what the
      buffers and caches of a core may still hand a transient load (store bypass, memory-ordering speculation,
      buffer sampling), as A's `State.bypass`. -/
  stale : List (Option Nat × Nat × Nat × List Nat) := []
  /-- The crashes since the machine first started: the start the machine is in. -/
  starts : Nat := 0
  /-- The quotient and remainder of the last division the core completed: what a faulting division may still
      be handed transiently (as on processors that forward a stale quotient on a division fault). -/
  quot : Nat × Nat := (0, 0)
  /-- The flushes issued and not yet written back, with the thread that issued them and the address: `clflush`
      is weakly ordered (on AMD processors younger stores may reach memory, and be evicted to durable memory,
      before the flushed line is written back), so it completes at a later step (`SStep.flushDone`), at the
      latest at an `mfence` or a locked instruction of its thread. -/
  flushing : List (Nat × Nat) := []

/-- What the hardware may do beyond executing the program (crash, change a byte of memory, or change a register
    of a thread), how deep its store buffers are, and the functions it computes (`hash`, and the keyed hash
    `mac`, the release function). -/
structure SHw where
  crashes : Bool
  faults : Bool
  /-- With `some n`, a store buffer holds at most `n + 1` stores; every x86-64 processor holds at least one,
      and they differ in how many more. -/
  bufLimit : Option Nat
  /-- A fault of the processor sets a general register (`SEv.glitch`); as on A and B, the instruction pointer,
      the flags and the fetched code keep their values (the assumption `Ref.Hw.cpuFaults` names). -/
  cpuFaults : Bool
  /-- The function the `hash` instruction computes: one function of its two operands. -/
  hash : Nat → Nat → Nat
  /-- The keyed hash the `mac` instruction computes, of a key word and a data word. -/
  mac : Nat → Nat → Nat
  /-- The key store of the hardware: the key of the key region at each address in each start, held outside
      memory and lost at a crash (a volatile key store, as A's and B's, whose keys belong to one creation of a key
      cell); a key region is created at most once at an address in a start (`CryptoHygiene`), so each creation
      has its own key. That distinct creations hold distinct keys is not a clause on `SHw` itself: on S it
      is borrowed through `hwOkS`'s equalities `hw.keyOf = h.keyOf` and `hw.pageBytes = 8 * h.pageWords`
      from `h.PlatformOk`. -/
  keyOf : Nat → Nat → Nat
  /-- The flags `imul` leaves undefined, and the flags of `div` (all undefined), as this processor sets them:
      a fixed function of the flags before and the operands, which processors of different vendors may choose
      differently. -/
  imulFlags : Flags → Nat → Nat → Flags
  divFlags : Flags → Nat → Nat → Flags
  /-- The address `syscall` leaves in `rcx` for the instruction at an index: its byte address in the image. -/
  retAddr : Nat → Nat
  /-- The word `syscall` leaves in `r11` for the flags of S: the whole flags register, with its fixed bits and
      the bits S does not model (parity, auxiliary carry, sign, overflow) as this processor sets them from the
      operands of the instruction that set the flags last (`Flags.src`). -/
  rflags : Flags → Nat
  /-- Whether the processor runs arithmetic and comparisons in time independent of their operands, and memory
      accesses in time independent of the words they move (the row `dataIndependent` selects it); the
      addresses of accesses, the directions of conditional jumps, the operands of divisions and of unkeyed
      hashes stay observed regardless. -/
  doit : Bool
  /-- Whether `lfence` stops transient execution along the path it lies on (the row `speculationBarrier`
      selects it); a transient run redirected to another address (`Transient.redirect`) does not pass the
      fence, so the barrier stops only what reaches it, and a fence ends only the thread's own bypass of its
      older stores where the bypass is tracked by entry (`SState.stale`); a transient load that bypasses
      buffered stores (`Transient.bypass`) does so whatever fences came before, wherever the row
      `dataIndependent` is not selected; what other threads sample from the buffers of the core (`sampling`)
      no fence clears. -/
  specBarrier : Bool
  /-- What the rows `hash` and `mac` leave in `rcx`, `r11` and the flags, as functions of the instruction's
      address, the flags before and their data words (a row reached by a system call leaves the return address
      and the old flags; a row writes no memory and leaves no key material there, and leaves every register
      outside S, such as the vector registers AES-NI or SHA-NI use, cleared: part of the row's named assumption). -/
  undef : Nat → Flags → Nat → Nat → Nat × Nat × Flags
  /-- Whether a transient load may sample the buffers of the core: values memory held before any update (a
      store, a locked write, a write of the outside, a fault) and stores in any thread's buffer, kept across a
      crash (the row `bufferSamplingOff` clears it, asserting immunity to every class of such sampling,
      including MDS, TAA, GDS, CacheOut/L1DES, SRBDS/CrossTalk, L1TF/Foreshadow, TSA-SQ, TSA-L1, RFDS, Zenbleed,
      LVI, stale MMIO data and stale data of another context). -/
  sampling : Bool
  /-- Whether speculation follows the code: a transient run is redirected only at a conditional branch (the row
      `speculationFollowsCode` selects it). -/
  specFollowsCode : Bool
  /-- The parties outside the program that the platform confines to the windows the program opens to them (the
      row `confined` selects it per party, as in A); every other party reads and writes any byte. -/
  confined : Nat → Bool := fun _ => false
  /-- The bytes of a page: the host maps whole pages, so a party confined to a region reaches every byte
      of the pages its extent touches (`WindowOpen`). 4096 today; other machines map larger pages, and
      `hwOkS` ties this to the word page size of the hardware choice. -/
  pageBytes : Nat := 4096
  /-- The host exposes no performance counter of the program's execution to any other software (no
      `perf_event_open` over its counters, no trace of its sampling). -/
  perfExposed : Bool := false
  /-- Supervisor-mode accesses to user pages are refused (SMAP) and supervisor execution in user pages is
      refused (SMEP): the host's own code never touches the program's pages except through the windows
      the program opens. -/
  smap : Bool := true
  /-- Eight aligned bytes persist atomically on power failure, as on A (the `persistAtomic` row). -/
  persistAtomic8 : Bool := true

/-- The trivial S hardware choice: no crashes or faults, no store-buffer bound, unit flags. -/
def shwZero : SHw where
  crashes := false
  faults := false
  bufLimit := none
  cpuFaults := false
  hash := fun _ _ => 0
  mac := fun _ _ => 0
  keyOf := fun _ _ => 0
  imulFlags := fun _ _ _ => ⟨false, false, false, 0⟩
  divFlags := fun _ _ _ => ⟨false, false, false, 0⟩
  retAddr := fun _ => 0
  rflags := fun _ => 0
  doit := false
  specBarrier := false
  undef := fun _ _ _ _ => (0, 0, ⟨false, false, false, 0⟩)
  sampling := false
  specFollowsCode := false
  confined := fun _ => false
  pageBytes := 4096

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
      nothing fixes them, so a program may not rely on any value); after the crashes, those of each new start
      (`restartRegs`), which the operating system, not a run, fixes. -/
  startRegs : GReg → Nat
  startFlags : Flags
  /-- The registers other than the stack pointer and the flags a thread a call starts begins with, chosen from
      the call, its arguments and the caller's registers and flags (a real kernel may copy the caller's
      registers, as `clone` does, or set any others), so a program may rely on none of them. -/
  spawnRegs : Nat → List Nat → (GReg → Nat) → Flags → GReg → Nat
  spawnFlags : Nat → List Nat → (GReg → Nat) → Flags → Flags
  /-- The thread the call forces out, if any (a hypervisor's forced guest exit; a call that names its own
      thread has no step, as a context that preempts itself has none on A): it ends between two of its
      instructions, and the exit drains its store buffer into memory (an exit serialises the processor it runs
      on), before the call returns: the host contract makes the stop synchronous (a host whose stop only signals
      the thread keeps no contract with a stop call). -/
  stops : Nat → List Nat → Option Nat := fun _ _ => none
  /-- The registers and flags the first thread of start `n` (after `n` crashes) begins with. -/
  restartRegs : Nat → GReg → Nat := fun _ _ => 0
  restartFlags : Nat → Flags := fun _ => ⟨false, false, false, 0⟩
  /-- The registers and flags of the calling thread after a call (before `rax`, `rcx` and `r11` are set),
      chosen from the call, its arguments and the caller's registers and flags: the host contract names which it
      keeps (`SysIO.keeps`, `OsOk.keepsRegs`); on the others a program may rely on nothing. -/
  callRegs : Nat → List Nat → (GReg → Nat) → Flags → GReg → Nat := fun _ _ regs _ => regs
  callFlags : Nat → List Nat → (GReg → Nat) → Flags → Flags := fun _ _ _ f => f

/-- The arguments of a system call. -/
def Thread.args (t : Thread) : List Nat := [t.reg .rdi, t.reg .rsi, t.reg .rdx, t.reg .r10, t.reg .r8, t.reg .r9]

end Gabbro.Core.S
