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
  buffered stores and past a system call, until an `lfence` where the hardware makes it a barrier, or any point; what
  its instructions touch and compute then stays measurable although the run is undone. A party outside the program may
  write any byte at any time (which
  bytes a confined party may write is the host contract's: the regions given to it, `OutsideKeeps`).
  S has a `#GP`/`#PF` image (`SStep.memTrap`): a load, store, locked access or `clflush` to a non-canonical
  address or outside `SState.mapped` traps as a faulting division does (the legs forbid it, `MemSafe`),
  and a host call reading outside the mapped ranges is answered `-EFAULT` (`OsOk`); transient accesses
  stay over-approximated. S has no unmapping or protection change.

  Two things are assumed and nothing else: x86-64 hardware executes these instructions so (with the
  rows `hash` and `mac` as the target table gives them; the bits an instruction leaves undefined are
  free per occurrence in `Exec`, as vendors leave them), and the operating system answers
  a system call within its contract (`Os`, in `Platform.S.Contract`); a declared device is part of the
  host on S (confined to its windows where `confined` names it, `OutsideKeeps`).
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
      word by word at later steps with the line as memory holds it then (`SStep.flushDone`). -/
  | clflush (m : Mem)
  /-- The hash of the hardware (as the hash of A's rows): `d` gets the hash of `a` and `b`, a word the hardware
      computes and the program cannot choose; no release function (a dictionary would invert it). No x86-64
      instruction: a row of the target table, either an instruction sequence of the processor or a call to
      the host's service, so it leaves `rcx`, `r11` and the flags undefined, as `syscall` does. -/
  | hash (d a b : GReg)
  /-- `setcc r`: the low byte of `r` gets `1` when the condition holds on the flags and `0` otherwise, the
      upper bytes preserved (byte `SETcc` as x86-64 defines it), without a branch. -/
  | setcc (d : GReg) (cc : Cond)
  /-- `mac r, k, a`: `r` gets the hardware's keyed hash of `a` under the key the hardware's key store holds for
      the key region at the address in `k`; the key never enters memory or a register. It runs
      transiently like any other instruction: the `mac` row begins with `lfence`. -/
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

/-- The flags x86-64 holds: zero, carry (unsigned below), parity, auxiliary carry, sign and overflow.
    There is no signed-less field: signed less is `sf ≠ ov`, derived (`Cond.holds`), so no producer can
    disagree with it. Exactly these bits `syscall` copies into `r11` as `rflagsWord`; no instruction that
    sets them shows its operands there. The other system bits (`ID`, `DF`, `TF`, `AC`) no `SInstr` can
    reach, and `hwOkS` fixes `hw.rflags = Flags.rflagsWord` (fixed bits `1` and `9` only). -/
structure Flags where
  zf : Bool
  cf : Bool
  pf : Bool
  af : Bool
  sf : Bool
  ov : Bool

/-- Parity of the low byte: an even number of set bits, as `PF` holds it. -/
def parityEven (n : Nat) : Bool :=
  decide (((n % 2) + (n / 2 % 2) + (n / 4 % 2) + (n / 8 % 2) + (n / 16 % 2) +
    (n / 32 % 2) + (n / 64 % 2) + (n / 128 % 2)) % 2 = 0)

/-- The `rflags` word of the flags, with its fixed bits `1` (reserved, always read as 1) and `9`
    (`IF`: in ring 3 `IF` is always 1 — Linux starts processes with `RFLAGS` `0x202`, and `SYSCALL`
    copies `RFLAGS` to `r11`) set: the architectural flags and nothing else. -/
def Flags.rflagsWord (f : Flags) : Nat :=
  2 + 512 + (if f.cf then 1 else 0) + (if f.pf then 4 else 0) + (if f.af then 16 else 0) +
    (if f.zf then 64 else 0) + (if f.sf then 128 else 0) + (if f.ov then 2048 else 0)

/-- The flags the packed word `v` names, at exactly the bit positions `Flags.rflagsWord` writes
    (`cf` 1, `pf` 4, `af` 16, `zf` 64, `sf` 128, `ov` 2048; fixed bits 1 and 9 carry nothing): the
    exact inverse of `rflagsWord` on reachable words. -/
def flagsOfNat (v : Nat) : Flags :=
  ⟨decide (v / 64 % 2 = 1), decide (v % 2 = 1), decide (v / 4 % 2 = 1),
    decide (v / 16 % 2 = 1), decide (v / 128 % 2 = 1), decide (v / 2048 % 2 = 1)⟩

/-- The flags of `cmp a, b` (and of `sub a, b`): its `sf ≠ ov` is `signed a < signed b`, the
    signed less condition `Cond.holds` derives. -/
def cmpFlags (a b : Nat) : Flags :=
  let r := word (a + wordMod - word b)
  ⟨decide (word a = word b), decide (word a < word b),
    parityEven r, decide (((Nat.xor (Nat.xor (word a) (word b)) r) / 16) % 2 = 1),
    decide (2 ^ 63 ≤ r), decide ((signed a < 0) ≠ (signed b < 0) ∧ ((signed r < 0) ≠ (signed a < 0)))⟩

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

/-- Whether a condition holds under the flags: signed less is `sf ≠ ov`, derived, never stored. -/
def Cond.holds : Cond → Flags → Bool
  | .e, f => f.zf
  | .ne, f => !f.zf
  | .b, f => f.cf
  | .ae, f => !f.cf
  | .l, f => f.sf != f.ov
  | .ge, f => !(f.sf != f.ov)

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

/-- The host history: every call answered so far in this run (calling thread, call number, arguments,
    result and stores), in order; the host's answer relation reads it (`Os.answer`). A crash keeps it
    (the host survives the machine), and a fresh start state begins with the empty history. -/
abbrev HostHist := List (Nat × Nat × List Nat × Nat × List Pending)

/-- The memory with a buffered store applied. -/
def Pending.apply (p : Pending) (m : Bytes) : Bytes :=
  fun x => if p.addr ≤ x ∧ x < p.addr + p.bytes.length then (p.bytes.getD (x - p.addr) 0) % 256 else m x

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
  /-- The thread waits at a blocking call (`Os.blocks`) for an act of the outside (`SStep.wait`). -/
  blocked : Bool := false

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
      fault), the address, its value then, and the threads that executed a fence after it. -/
  stale : List (Option Nat × Nat × Nat × List Nat) := []
  /-- The crashes since the machine first started: the start the machine is in. -/
  starts : Nat := 0
  /-- The quotient and remainder of the last division the core completed: what a faulting division may still
      be handed transiently (as on processors that forward a stale quotient on a division fault). -/
  quot : Nat × Nat := (0, 0)
  /-- The flushes issued and not yet written back, with the thread that issued them and the address: `clflush`
      is weakly ordered (on AMD processors without `CLFLUSHOPT` it may take effect while younger stores are
      still pending, unless an `mfence` stands before it), so it completes at a later step (`SStep.flushDone`). -/
  flushing : List (Nat × Nat) := []
  /-- The ranges mapped in this start (`Os.maps`, fixed ones included): the host is given them with every answer
      (`Os.answer`), and keeps a host-chosen range apart from all of them (`OsOk.disjointMaps`). -/
  mapped : List (Nat × Nat) := []
  /-- The outside acts outstanding for blocking calls: the (thread, call number) each outside offer made
      ready and the answering call consumes; several threads may be ready at once. -/
  offer : List (Nat × Nat) := []
  /-- The host history of this run: every call answered so far (its calling thread, number, arguments,
      result and stores), in order; the answer relation reads it (`Os.answer`), so a host with state
      (file offsets, sequence numbers, time, thread-local state) is representable. A crash keeps it
      (the host survives the machine), and a fresh start state begins with the empty history. -/
  hist : HostHist := []
  /-- The stops a stop call has signalled and that have not yet taken effect (`SStep.stopNow`), as
      pairs (signalled thread, stopping thread): a signalled thread executes no further instruction,
      but it is not yet ended, its registers are not yet cleared and its store buffer not yet drained.
      A trap clears the list (every thread of the start is ended there) and a crash clears it
      with the threads of the old start (thread 0 of the new start runs). -/
  stopping : List (Nat × Nat) := []
  /-- Foreign mappings the host made (row 25, `SEv.aliasPage`): triples (virtual base, physical
    base, extent in bytes) under which one physical range answers at a second address;
    `MemSafe` reads this list at every access and refuses one at a virtual address in it
    (virtual ≠ physical) as not held. A crash clears the list with `mapped`. -/
  aliases : List (Nat × Nat × Nat) := []

/-- What the hardware may do beyond executing the program (crash, change a byte of memory, or change a register
    of a thread), how deep its store buffers are, and the functions it computes (`hash`, and the keyed hash
    `mac`, the release function). -/
structure SHw where
  crashes : Bool
  faults : Bool
  /-- With `some n`, a store buffer holds at most `n + 1` stores; every x86-64 processor holds at least one,
      and they differ in how many more. -/
  bufLimit : Option Nat
  /-- A fault of the processor sets a general register (`SEv.glitch`), and with `SEv.glitchPc` the
      instruction pointer and flags too; the fetched code keeps its value. -/
  cpuFaults : Bool
  /-- The function the `hash` instruction computes: one function of its two operands. -/
  hash : Nat → Nat → Nat
  /-- The keyed hash the `mac` instruction computes, of a key word and a data word. -/
  mac : Nat → Nat → Nat
  /-- The key store of the hardware: the key of the key region at each address in each start, held outside
      memory and lost at a crash (a volatile key store, as A's and B's, whose keys belong to one creation of
      a key cell), so each creation has its own key. -/
  keyOf : Nat → Nat → Nat
  /-- The address `syscall` leaves in `rcx` for the instruction at an index: its byte address in the image. -/
  retAddr : Nat → Nat
  /-- The word `syscall` leaves in `r11`: exactly `Flags.rflagsWord` of the flags (`hwOkS` binds it), the
      architectural flag bits and no operand. -/
  rflags : Flags → Nat
  /-- Whether the processor runs arithmetic and comparisons in time independent of their operands, and memory accesses
  in time independent of the
      words they move (the row `dataIndependent` selects it); the addresses of accesses, the directions of conditional
      jumps, the operands of
      divisions and of unkeyed hashes stay observed regardless. Time in cycles being data-independent does not hold its
      frequency fixed, nor switch
      off a prefetcher that follows values (Hertzbleed learns the Hamming weight from the clock frequency alone), so the
      observer filter needs the two
      fields after it as well. -/
  doit : Bool
  /-- Whether the clock frequency is fixed independently of the data executed (no frequency channel). -/
  fixedFreq : Bool := false
  /-- Whether a prefetcher follows the values the accesses touch and the words of their lines. -/
  valPrefetch : Bool := false
  /-- Whether `lfence` stops transient execution along the path it lies on (the row `speculationBarrier`);
      a redirected run does not pass it, a fence ends only the thread's own tracked bypass (`SState.stale`), and
      no fence clears what the core samples (`sampling`). -/
  specBarrier : Bool
  /-- Whether a transient load may sample the buffers of the core: stale values and buffered stores, kept
      across a crash (the row `bufferSamplingOff` clears it: immunity to every buffer-sampling class). -/
  sampling : Bool
  /-- Whether speculation follows the code: a transient run is redirected only at a conditional branch (the row
      `speculationFollowsCode` selects it, together with `rsbSafe` and `bhiSafe` below: without them a
      return-stack or branch-history redirect reaches any address). -/
  specFollowsCode : Bool
  /-- The parties outside the program that the platform confines to the windows the program opens to them (the
      row `confined` selects it per party, as in A); every other party reads and writes any byte. -/
  confined : Nat → Bool := fun _ => false
  /-- The bytes of a page: the host maps whole pages, so a party confined to a region reaches every byte
      of the pages its extent touches (`WindowOpen`). `hwOkS` fixes this at 4096, as both catalogue
      contracts map 4 KiB pages; hardware with larger pages keeps a contract with its own page field. -/
  pageBytes : Nat := 4096
  /-- Whether split-lock detection traps a line-crossing locked instruction; without it the instruction keeps
      atomicity under a bus lock, as on processors without detection (Intel SDM §8.1.2, AMD APM §7.3.3). -/
  splitDetect : Bool := false
  /-- The platform duty of row 18 (`imageIntact`, tied by `hwOkS`): the image and the runtime's
      bookkeeping are kept intact in reality (RX/W^X pages, IOMMU protection of the image region, ECC
      over code and metadata, the loader delivering exactly the elaborated image). Fetch on S reads the
      code table, never `SState.mem`, and no step reads this field: without the row the model is
      unchanged, so the goal forces every accepted text to select it. -/
  imageIntact : Bool := false
  /-- The links into this program are authentic (the `authenticLink` row, as on A and B): no message
      is forged on a linked channel at the context the wire names (`SLink.dstOf`; a forged receipt
      by a thread of another context stays allowed, as on A and B at contexts other than the wire's),
      linked messages arrive in the order sent, exactly once and uncorrupted; without it the
      environment may delay, reorder, duplicate, discard and corrupt linked messages in flight
      (`Platform/S/System.lean`). -/
  authenticLink : Bool := false
  /-- No party outside the declarations reads or writes the program's memory or registers
      (row 24, `noUndeclaredAccess`, tied by `hwOkS`): only when `false` may a `SStep.undWrite`,
      `SStep.undRead`, `SStep.undSet`, `SStep.undRegRead` (any thread's saved register, done
      ones included), `SStep.undFlagsRead` or `SStep.undFlagsSet` (the flags alone) step occur. -/
  noUndeclaredAccess : Bool := true
  /-- The program's memory stays resident and private (row 25, `residentPrivate`, tied by
      `hwOkS`): only when `false` may a `SStep.copyOut` step place a copy of a byte where an
      observer can read it, or a `SStep.aliasPage` step map a physical range at a second virtual
      address (`SState.aliases`, which `MemSafe` reads at every access). -/
  residentPrivate : Bool := true
  /-- No physical observation of a byte (row 26, `noPhysicalObservation`, tied by `hwOkS`):
      only when `false` may a `SStep.physObs` step observe any byte, or a `SStep.physObsCF`
      step a thread's control flow, at observer level zero. -/
  noPhysicalObservation : Bool := true
  /-- No restore of an earlier state (row 27, `noRestore`, tied by `hwOkS`): only when `false`
      may a `SStep.restore` step set the whole state back to an earlier one. -/
  noRestore : Bool := true
  /-- The clock is monotonic (row 28; bound by `hwOkS`): without it a `clockJump` step moves the wall
    clock (S has none of its own). -/
  monotonicClock : Bool := false
  /-- Frequency and every row field stay (row 29; bound by `hwOkS`); without it they may change mid-run. -/
  stableHw : Bool := false
  /-- No partial reset (row 30; bound by `hwOkS`): without it a `resetDev` step resets one thread. -/
  noPartialReset : Bool := false
  /-- The shared memory system is partitioned for domain `d` (rows 1 and 2; bound by `hwOkS`). -/
  memPartitioned : Nat → Bool := fun _ => false
  /-- A written-back word is never torn (row 11, `persistAtomic8`); without it `evictTorn`/`flushTorn` may. -/
  persistAtomic8 : Bool := false
  /-- Whether a transient load may bypass buffered stores (`Transient.bypass`): real x86-64 does so even
      with `DOITM` set — the control is `SSBD`/`SSBS`, not `doit` timing. Row 5 binds it `false` (`hwOkS`,
      as on A/B): the deployment duty is `SSBD` on. Default `true` = may bypass. -/
  storeBypass : Bool := true
  /-- Return speculation cannot be sent to an arbitrary address (row 12, tied by `hwOkS`): no return-stack
      underflow or poisoning (Retbleed, SRSO) redirects a transient run past its code's successors;
      the deployment duty is IBRS/eIBRS plus return thunks, the SRSO mitigations and an IBPB on entry.
      Default `false` = vulnerable. -/
  rsbSafe : Bool := false
  /-- Indirect branch prediction cannot be trained across threads (row 12, tied by `hwOkS`): no
      branch-history injection or BTB training by a sibling thread redirects a transient run past its
      code's successors; the deployment duty is the BHI mitigations. Default `false` = vulnerable. -/
  bhiSafe : Bool := false
  /-- A transient division never forwards a stale quotient (row 15, tied by `hwOkS`): `SState.sampleOf`'s
      `.quot`/`.rem` sources answer only where sampling, speculation not following the code, or this
      field `false` admits them, as `Hw.divStaleSafe` on A and B. Default `false` = vulnerable. -/
  divStaleSafe : Bool := false

/-- The trivial S hardware choice: no crashes or faults, no store-buffer bound, unit flags. -/
def shwZero : SHw where
  crashes := false
  faults := false
  bufLimit := none
  cpuFaults := false
  hash := fun _ _ => 0
  mac := fun _ _ => 0
  keyOf := fun _ _ => 0
  retAddr := fun _ => 0
  rflags := Flags.rflagsWord
  doit := false
  fixedFreq := false
  valPrefetch := false
  specBarrier := false
  sampling := false
  specFollowsCode := false
  confined := fun _ => false
  pageBytes := 4096
  splitDetect := false

/-- The contract of the operating system for system calls: for call `n` with arguments `args`, the host
    history so far and the memory as the thread reads it, the results it
    may return, the stores it may make into the thread's memory, whether the call starts a thread (at the instruction
    and with the stack the contract
    names), and whether it ends the calling thread. Which calls are the program's inputs, outputs and mappings of memory
    its rules say (`SysIO`). -/
structure Os where
  /-- `answer hist n args view mapped r ps`: with the host history `hist` (every earlier call and answer
      of this run, with its calling thread), the ranges mapped in this start (`mapped`, which the host sees as
      its own mappings) and the memory as the thread reads it, the call may return `r` and make the stores `ps`. -/
  answer : HostHist → Nat → List Nat → Bytes → List (Nat × Nat) → Nat → List Pending → Prop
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
  /-- The thread the call signals a stop to, if any (a call that names its own thread has no
      step, as a context that
      preempts itself has none on A): the call returns at once, the signalled thread stands still at its
      next instruction boundary (`SStep.stopNow`; its already buffered stores drain on meanwhile
      by ordinary drain steps, also before the standstill), as with a signal to another thread
      (`tgkill`). A repeated stop of an already signalled thread signals nothing new. -/
  stops : Nat → List Nat → Option Nat := fun _ _ => none
  /-- The registers and flags the first thread of start `n` (after `n` crashes) begins with. -/
  restartRegs : Nat → GReg → Nat := fun _ _ => 0
  restartFlags : Nat → Flags := fun _ => ⟨false, false, false, false, false, false⟩
  /-- The registers and flags of the calling thread after a call (before `rax`, `rcx` and `r11` are set),
      chosen from the call, its arguments and the caller's registers and flags: the host contract names which it
      keeps (`SysIO.keeps`, `OsOk.keepsRegs`); on the others a program may rely on nothing. -/
  callRegs : Nat → List Nat → (GReg → Nat) → Flags → GReg → Nat := fun _ _ regs _ => regs
  callFlags : Nat → List Nat → (GReg → Nat) → Flags → Flags := fun _ _ _ f => f
  /-- The calls that block (a blocking input or output): the thread waits (`SStep.wait`, `blocked`) until an
      outside act makes exactly this call ready (`SStep.outsideOffer`) and answers only with its answer (`SStep.call`).
      -/
  blocks : Nat → List Nat → Bool := fun _ _ => false
  /-- The ranges a call maps memory into, as the contract classifies them: the machine zeroes a fresh range
      exactly where `zeroesMaps` holds (persistent bytes keep their contents either way) and keeps
      host-chosen ranges apart. -/
  maps : Nat → List Nat → Nat → Option (Nat × Nat) := fun _ _ _ => none
  /-- The mappings at an address the program passes. -/
  fixed : Nat → Bool := fun _ => false
  /-- The platform owes fair runs (row 19, `fair`): this field is the named assumption and no step of
      the machine reads it; every accepted text selects the row (`GabbroGoal`), its contract carries
      the selection (`OsOk.fairSched`), so real runs are fair: a thread that can step again and again
      does step again and again (`Fair`), and bounded fair. The progress legs on S quantify over fair
      runs, the shares leg over runs fair with every positive bound (no leg takes this field's bound
      below as its bound); the fields name the host's duty that the runs it produces are such runs,
      never a scheduler's semantics. -/
  fairSched : Bool := false
  /-- The bound of the fair scheduler row 19 names as the platform's assumption; the contract duty
      (`OsOk.fairSched`) requires it positive where row 19 is selected. No leg uses this field's
      value as its bound (the shares leg quantifies over every bound). -/
  fairBound : Nat := 0
  /-- The host's random service answers each input that asks a declared random question with a fresh draw,
      independent of every earlier answer and of the memory and mappings the host has seen (row 17,
      `freshRandom`). This field names that semantics: in the model, freshness comes from `fillSF`
      under this field together with `OsOk.freshRandom` (relation independence above); the declared
      weights are the semantics of the `random` question, not of the host. -/
  freshRandom : Bool := false
  /-- The bytes the host's persistent storage holds at a start, at the addresses `persistent` names:
      whatever a previous deployment or a disk from another system left there. Nothing fixes them, so a
      program may not read its first persistent contents as if they were fresh; outside `persistent`
      a start reads zero. The default is the zero contents. -/
  startDurable : Bytes := fun _ => 0
  /-- The host zeroes a fresh range it maps (row 31, `zeroesFresh`; `OsOk.zeroesMaps` binds it and
      `callState` zeroes only under it): without it a fresh range holds the earlier bytes. -/
  zeroesMaps : Bool := true
  /-- A signal may end a blocking call (`SStep.intr`, `-EINTR`), unless the contract excludes signals
      (`OsOk.signalsAgree`). Default `true`. -/
  signals : Bool := true

/-- The arguments of a system call. -/
def Thread.args (t : Thread) : List Nat := [t.reg .rdi, t.reg .rsi, t.reg .rdx, t.reg .r10, t.reg .r8, t.reg .r9]

end Gabbro.Core.S
