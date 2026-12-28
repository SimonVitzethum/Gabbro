module

public import Core.Trusted.Platform.S.Ops

/-
  What a compiled program means on S, in S's own terms: an image (code, the mark `SOp` of each instruction,
  declarations `SDecl`, call classification `SysIO`) read as a trace of S events. Effects S shows (bytes
  accessed and values, inputs/outputs, thread ends, data labels, the context each thread runs) are read
  from the trace; marks name only logical regions, locks, domains and clauses. Happens-before is x86-TSO's
  order (program order, store before arrival, atomic and locked orderings, spawn/exit synchronisation,
  steps around a crash), defined below; nothing here refers to A or B.
-/

@[expose] public section

namespace Gabbro.Core.S

/-- What the program declares, in S's terms, by context (a context is named by the address its thread starts
    at and, in a family, the number its start passes): the context of each start; the outside parties; the starting
    domain of each context, the level of each domain; the clearance of each outside party; limits, budgets and shares;
    hold limits per lock; the reach and releases of each context; the protocol of each channel and the
    session of each linked channel; the duration of a constant-time comparison; the recovery invariant over
    durable memory; whether the program is deterministic; the faults it masks; the weights of the random
    questions; the bounds on ending, almost-sure ending, expected steps, privacy and guessing; the label of the answers
    to each question (`declare label Q N`); and the durable region
    (`declare durable B N`: the words from word address `B`, so the bytes from `8 * B`). -/
structure SDecl where
  ctxOf : Nat × Nat → Option Nat
  outside : Nat → Bool
  domain0 : Nat → Nat
  level : Nat → Nat
  clearance : Nat → Nat
  memLimit : Nat → Option Nat
  budget : Nat → Option Nat
  share : Nat → Option Nat
  holdLimit : Nat → Option Nat
  reach : Nat → Option (List Nat × List Nat)
  release : Nat → Nat → Bool
  protocol : Nat → Option (List (Nat × Nat × Nat))
  session : Nat → Option (Nat × Bool × List (Nat × Bool × Nat × Nat))
  ctDuration : Option Nat
  recover : Bytes → Bool
  deterministic : Bool
  faults : Option (Nat × Option Nat)
  random : Nat → List Nat
  items : Nat → Bool
  ends : List (Nat × Nat × Nat × Nat)
  terminates : Nat → Bool
  expected : Nat → Option Nat
  privacy : Nat → Option (Nat × Nat)
  guess : Nat → Option (Nat × Nat × Nat)
  qlabel : Nat → Nat
  durable : Option (Nat × Nat)
  switches : Nat → Nat → Bool := fun d e => d = e
  endless : Nat → Bool := fun _ => false
  reveal : Nat → Nat := fun _ => 0
  /-- The contexts the text declares as devices: on S part of the host, never run by a thread of the image. -/
  device : Nat → Bool := fun _ => false
  /-- The party and the level of each declared channel, as A's `Decl.channel`. -/
  channel : Nat → Option (Nat × Nat) := fun _ => none
  /-- The text names open the channel through the clock frequency, and that through the time of its operands. -/
  openFrequency : Bool := false
  openTiming : Bool := false
  /-- The memory the image keeps for each lock: the lock, the first byte and how many. -/
  locks : List (Nat × Nat × Nat) := []

/-- The label of what a party outside the image writes and may read: the clearance of an outside party, the level
    of the domain a device runs in. -/
def SDecl.partyLabel (d : SDecl) (p : Nat) : Nat := if d.device p then d.level (d.domain0 p) else d.clearance p
/-- The level of what is sent on channel `n`, zero where the text declares none, as A's `Decl.channelLevel`. -/
def SDecl.channelLevel (d : SDecl) (n : Nat) : Nat := (d.channel n).elim 0 Prod.snd

/-- How system calls carry the language's input and output, as the host contract lays it down: which calls send
`(channel, question, payload)` to the outside and which range of memory they send with it, which ask the outside a
question, which map memory into the program (the range, from the arguments and the result), and which of them at an
address the program passes, and which range of memory the operating system may store into; and, of an output call, the
argument that carries its payload. The label of an answer is the one the program text declares for its question
(`SDecl.qlabel`), never a value the code passes. -/
structure SysIO where
  output : Nat → List Nat → Option (Nat × Nat × Nat)
  payloadArg : Nat → Option Nat
  input : Nat → List Nat → Option Nat
  maps : Nat → List Nat → Nat → Option (Nat × Nat)
  /-- The calls that are mappings, by number and arguments, whatever their result: a mapping call that fails is still a
  mapping call, and a call that is no mapping call does not become one by succeeding under some other result. -/
  mapsKind : Nat → List Nat → Prop := fun n args => ∃ r, (maps n args r).isSome
  reads : Nat → List Nat → Option (Nat × Nat)
  fills : Nat → List Nat → Option (Nat × Nat)
  /-- The mappings at an address the program passes (its first argument), as the durable region is mapped in
      every start; the operating system chooses the address of every other mapping. -/
  fixed : Nat → Bool
  /-- The calls that open a window of memory to a party outside the image (an outside party or a device): the
      party, the base, the size and whether it may write; the host and its memory protection see these calls. -/
  grants : Nat → List Nat → Option (Nat × Nat × Nat × Bool) := fun _ _ => none
  /-- The calls that close such a window again: the party and the base. -/
  revokes : Nat → List Nat → Option (Nat × Nat) := fun _ _ => none
  /-- The calls that start a thread (whether or not the start succeeds). -/
  spawns : Nat → Bool := fun _ => false
  /-- The calls that force out the thread their first argument names. -/
  stops : Nat → Bool := fun _ => false
  /-- The host hands the payload of an output on to the party of its channel only, and delivers an input to the
      program, and handles both in time and footprint independent of their values (a dedicated path that
      copies in constant time): a named assumption of the contracts that state it, which the generic contract
      does not. Under it a co-resident observer sees neither the payload of an output nor the answer of an
      input and the bytes stored with it; under every other contract it sees both. -/
  blind : Bool := false
  /-- The registers a call keeps, besides `rax`, `rcx` and `r11`, which every call sets: every other register
      the host may set to any value it computes from the call, its arguments and the caller's registers and
      flags (a convention with volatile registers). -/
  keeps : GReg → Bool := fun _ => true
  /-- Whether a call keeps the flags; otherwise the host may set them as it sets a register it does not keep. -/
  keepsFlags : Bool := true
  /-- The calls that block before they answer (a blocking input or output): the thread waits until an outside act makes
  exactly this call ready (`SStep.outsideOffer`); the host keeps this classification (`OsOk.blocksAgree`). -/
  blocks : Nat → List Nat → Bool := fun _ _ => false
  /-- The input calls that never wait: such a call returns an answer and that there is one, or finds none
      (`SStep.miss`), as the outside chooses at every look (`OsOk.looksAgree`). It realises A's `take`, which goes on
      either way. -/
  looks : Nat → List Nat → Bool := fun _ _ => false
  /-- The calls that give a mapping back to the host, with the range they name: the answer zero says it is gone. -/
  unmaps : Nat → List Nat → Option (Nat × Nat) := fun _ _ => none
  /-- The calls that wait for a thread to end, with the thread: such a call returns once it has (its own exit or its
      standstill after a stop), so what the caller does next comes after everything a thread it stopped did. -/
  awaits : Nat → List Nat → Option Nat := fun _ _ => none
  /-- The calls that read the time, of the clock their first argument names (`OsOk.timeForward`). -/
  times : Nat → Bool := fun _ => false
  /-- The calls that ask for the memory behind a range the program has, with the range: the answer says whether it is
      there. Such a call maps nothing and gives nothing back. -/
  commits : Nat → List Nat → Option (Nat × Nat) := fun _ _ => none
  /-- What an argument of a call is: `0` none, the register is ignored; `1` a word; `2` an address; `3` a thread. -/
  argIs : Nat → Nat → Nat := fun _ _ => 1
  /-- The bytes of a page: the host maps memory in whole pages. -/
  pageBytes : Nat

/-- The words of eight bytes the host gives away for a mapping of `len` bytes: those of the pages it lies on. -/
def SysIO.mappedWords (io : SysIO) (len : Nat) : Nat :=
  ((len + io.pageBytes - 1) / io.pageBytes * io.pageBytes + 7) / 8

/-- The call `n` answered with `r` brings its thread's stores and its own to memory before it returns: it maps memory,
    or is an unmap answered with zero (the page is gone for every processor, so no store on its way outlives it). -/
def SysIO.drains (io : SysIO) (n : Nat) (args : List Nat) (r : Nat) : Bool :=
  (io.maps n args r).isSome || ((io.unmaps n args).isSome && r == 0)

/-- Labels are sets of compartments, one per bit: data of label `a` may flow to a party of label `b` when every
    compartment of `a` is one of `b`; data computed from two values carries both their compartments (`|||`). -/
def LFlows (a b : Nat) : Prop := a &&& b = a

/-- A compiled program on S. -/
structure SImage where
  code : Nat → Option SInstr
  ann : Nat → Option SOp
  decl : SDecl
  io : SysIO
  /-- The ranges the loader maps with the image at every start, before its first instruction. -/
  loaded : List (Nat × Nat) := []
  /-- The contract of its host zeroes a fresh range (row 31): only then a mapping wipes labels (`Taint.step0`). -/
  zeroesMaps : Bool := false
  /-- The contract of its host has the call that reads the time (row 28): only then the image may make it. -/
  clock : Bool := false

/-- The instruction goes on at the next address and leaves the flags as they are. -/
def SInstr.passesFlags : SInstr → Bool
  | .movRI .. | .movRR .. | .load .. | .store .. | .setcc .. | .locked .xchg .. | .mfence | .lfence
  | .clflush .. => true
  | _ => false

/-- Where a jump goes. -/
def SInstr.target : SInstr → Option Nat
  | .jmp k | .jcc _ k => some k
  | _ => none

/-- The flags at `rip` are those of a comparison inside the bracket `ctBegin` … `ctEnd` that ends there, for a thread
    that started at `entry`: a `cmp` of two registers comes after the `ctBegin`, no instruction between it and `rip`
    sets the flags or jumps, and no jump and no start enters the bracket past its begin. -/
def SImage.ctCompared (img : SImage) (rip : Nat) (entry : Nat × Nat) : Prop :=
  ∃ b j, b ≤ j ∧ j < rip ∧ img.ann b = some .ctBegin ∧ (∀ i, b ≤ i → i < rip → img.ann i ≠ some .ctEnd) ∧
    (∃ x y, img.code j = some (.cmp x y)) ∧ (∀ i, j < i → i < rip → (img.code i).any SInstr.passesFlags = true) ∧
    ∀ k, b < k → k ≤ rip → k ≠ entry.1 ∧ ∀ a, (img.code a).bind SInstr.target ≠ some k

open Classical in
/-- The instruction at `rip`, run by a thread that started at `entry`, gives the result of a comparison in constant
    time (`setcc` on equality at its end, on the flags of its own `cmp`, as A and B tell the result of `ctEq` alone) of
    a context that reveals its comparisons (`declare reveal`). -/
noncomputable def SImage.reveals (img : SImage) (rip : Nat) (entry : Nat × Nat) : Bool :=
  match img.ann rip, img.code rip with
  | some .ctEnd, some (.setcc _ .e) =>
    (img.decl.ctxOf entry).any (fun c => img.decl.reveal c != 0) && decide (img.ctCompared rip entry)
  | _, _ => false

/-- A run of an image: the steps taken from a state, each with the state before it. -/
inductive SRun (img : SImage) (os : Os) (hw : SHw) : SState → List (SState × SEv) → SState → Prop where
  | nil (s : SState) : SRun img os hw s [] s
  | cons {s s' s'' : SState} {e : SEv} {rest : List (SState × SEv)} :
      SStep img.code os hw s e s' → SRun img os hw s' rest s'' → SRun img os hw s ((s, e) :: rest) s''

/-- A trace: the steps of a run, each with the state before it. -/
abbrev STrace := List (SState × SEv)

/-- The thread whose instruction, system call or flush the step at `i` is; drains, evictions, crashes and
    faults are no instruction of a thread. Nor is a `stopNow`: the stopper's instruction is its earlier stop call,
    whose buffer may still hold stores when the victim stands still, so the order of a stop starts at that call
    (`STrace.Sync`). `SEv.thread` attributes the step to the victim, for scheduling and fairness. -/
def STrace.thread (tr : STrace) (i : Nat) : Option Nat :=
  (tr[i]?).bind fun p => match p.2 with
    | .exec k _ => some k
    | .call k .. => some k
    | .flush k _ => some k
    | .trap k => some k
    | .wait k => some k
    | .intr k => some k
    | .miss k => some k
    | _ => none

/-- The thread `k` as it was before the step at `i`. -/
def STrace.threadAt (tr : STrace) (i k : Nat) : Option Thread := (tr[i]?).bind fun p => p.1.threads k

/-- The context of thread `k` at step `i`: the context of the address it started at. -/
def STrace.ctx (tr : STrace) (img : SImage) (i k : Nat) : Option Nat :=
  (tr.threadAt i k).bind fun t => img.decl.ctxOf t.entry

/-- The marked operation of the step at `i`, with its operands. -/
def STrace.op (tr : STrace) (img : SImage) (i : Nat) : Option SOpV :=
  match tr[i]? with
  | some (s, .exec k rip) => (img.ann rip).bind fun o => (s.threads k).map fun t => o.read t
  | some (s, .call k ..) => (s.threads k).bind fun t => (img.ann t.rip).map fun o => o.read t
  | some (s, .intr k) | some (s, .miss k) => (s.threads k).bind fun t => (img.ann t.rip).map fun o => o.read t
  | _ => none

/-- The comparison step `i` reveals: its context, its thread and the register that takes the result. -/
noncomputable def STrace.reveals (tr : STrace) (img : SImage) (i : Nat) : Option (Nat × Nat × GReg) :=
  match tr[i]? with
  | some (s, .exec k rip) => match s.threads k, img.code rip with
    | some t, some (.setcc d _) =>
      if img.reveals rip t.entry then (img.decl.ctxOf t.entry).map fun c => (c, k, d) else none
    | _, _ => none
  | _ => none

/-- A crash lies strictly between the steps `a` and `b`. -/
def CrashBetween (tr : STrace) (a b : Nat) : Prop :=
  ∃ k s, a < k ∧ k < b ∧ tr[k]? = some (s, SEv.crash)

/-- The step at `i` ends thread `k`: a system call after which the thread, running before, has exited (its own
    exit), a stop taking effect (`stopNow`), or a trap, which ends every thread of the program. -/
def STrace.ends (tr : STrace) (i k : Nat) : Prop :=
  (∃ s k' n args r ps, tr[i]? = some (s, SEv.call k' n args r ps) ∧ (s.threads k).map Thread.done = some false ∧
    ((tr[i + 1]?).bind fun p => p.1.threads k).map Thread.done = some true) ∨
  (∃ s k', tr[i]? = some (s, SEv.trap k') ∧ (s.threads k).map Thread.done = some false ∧
    ((tr[i + 1]?).bind fun p => p.1.threads k).map Thread.done = some true) ∨
  (∃ s kk, tr[i]? = some (s, SEv.stopNow k kk) ∧ (s.threads k).map Thread.done = some false ∧
    ((tr[i + 1]?).bind fun p => p.1.threads k).map Thread.done = some true)

/-- The end of thread `k` at the last step of the trace, read from the final state `s` of the run: a call at `i` with `i
+ 1 = tr.length` after which the thread has exited, a stop taking effect there, or a trap there, ending every thread. -/
def STrace.endsEnd (tr : STrace) (s : SState) (i k : Nat) : Prop :=
  (∃ k' n args r ps st, tr[i]? = some (st, SEv.call k' n args r ps) ∧
    (st.threads k).map Thread.done = some false ∧ i + 1 = tr.length ∧
    (s.threads k).map Thread.done = some true) ∨
  (∃ k' st, tr[i]? = some (st, SEv.trap k') ∧ (st.threads k).map Thread.done = some false ∧
    i + 1 = tr.length ∧ (s.threads k).map Thread.done = some true) ∨
  (∃ kk st, tr[i]? = some (st, SEv.stopNow k kk) ∧
    (st.threads k).map Thread.done = some false ∧ i + 1 = tr.length ∧
    (s.threads k).map Thread.done = some true)

/-- The step at `i` signals thread `j` to stop: the stop call of another thread that names it
    while it runs and is not yet under a pending stop (`SState.stopped`: the state `s` bound in
    `tr[i]?` is the state before step `i`, as `STrace.threadAt` reads it; a repeated stop of an
    already signalled thread — or a stop naming a thread that does not exist or has ended —
    signals nothing new and is no `stops` step, exactly as the machine queues no pair for it in
    `callState` and `exchangesAll` emits no exchange). The thread stands still only later, at
    its `stopNow` step (`STrace.stopEnds`). -/
def STrace.stops (tr : STrace) (img : SImage) (i j : Nat) : Prop :=
  ∃ s k n args r ps t, tr[i]? = some (s, SEv.call k n args r ps) ∧ img.io.stops n = true ∧ args.getD 0 0 = j ∧
    k ≠ j ∧ s.threads j = some t ∧ t.done = false ∧ j ∉ s.stopping.map Prod.fst

/-- The step at `i` starts thread `t`: a system call after which the slot `t` holds a thread. -/
def STrace.starts (tr : STrace) (i t : Nat) : Prop :=
  ∃ s k n args r ps, tr[i]? = some (s, SEv.call k n args r ps) ∧ (s.threads t).isNone ∧
    ((tr[i + 1]?).bind fun p => p.1.threads t).isSome

/-- The step at `i` is an output of thread `k`: `(channel, question, payload)`. -/
def STrace.output (tr : STrace) (img : SImage) (i k ch q v : Nat) : Prop :=
  ∃ s n args r ps, tr[i]? = some (s, SEv.call k n args r ps) ∧ img.io.output n args = some (ch, q, v)

/-- The step at `i` is an input of thread `k`: the answer `r` to question `q` as the thread receives it (the
    word the host's answer leaves in its register), of the label `l` the text declares for `q`. A signal
    ending the blocking call (`SEv.intr`) is an input answer like any other: `-EINTR` to the question
    the blocked call asked. -/
def STrace.input (tr : STrace) (img : SImage) (i k q l r : Nat) : Prop :=
  (∃ s n args r' ps, tr[i]? = some (s, SEv.call k n args r' ps) ∧ r = word r' ∧ img.io.input n args = some q ∧
    l = img.decl.qlabel q) ∨
  (∃ s t, tr[i]? = some (s, SEv.intr k) ∧ s.threads k = some t ∧
    img.io.input (t.reg .rax) t.args = some q ∧ l = img.decl.qlabel q ∧ r = wordMod - 4)

/-- The step at `i` is a look of thread `k` for an answer to the question `q` that finds none: a question asked, and no
    input. -/
def STrace.missed (tr : STrace) (img : SImage) (i k q : Nat) : Prop :=
  ∃ s t, tr[i]? = some (s, SEv.miss k) ∧ s.threads k = some t ∧ img.io.input (t.reg .rax) t.args = some q

/-- A memory access of an instruction: its thread, the address of its eight bytes, whether it writes, the
    value it writes, whether it is a locked instruction, and whether it is atomic (locked, or marked atomic
    and on an aligned word). -/
structure SAccess where
  thread : Nat
  addr : Nat
  writes : Bool
  value : Nat
  locked : Bool
  atomic : Bool

/-- Whether a mark makes an access atomic. -/
def isAtomicMark : Option SOp → Bool
  | some .atomic => true
  | _ => false

/-- The memory access the step at `i` issues, if any (a compare-exchange always writes: where the compare fails
    it writes the old word back, as x86-64 does, which a read-only page refuses). -/
def STrace.access (tr : STrace) (img : SImage) (i : Nat) : Option SAccess :=
  match tr[i]? with
  | some (s, .exec k rip) => (s.threads k).bind fun t => match img.code rip with
    | some (.load _ o) =>
      some ⟨k, t.addr o, false, 0, false, isAtomicMark (img.ann rip) && t.addr o % 8 == 0⟩
    | some (.store o r) =>
      some ⟨k, t.addr o, true, t.reg r, false, isAtomicMark (img.ann rip) && t.addr o % 8 == 0⟩
    | some (.locked l o r) =>
      some ⟨k, t.addr o, true, l.put (read64 s.mem (t.addr o)) (t.reg r) (t.reg .rax), true, true⟩
    | _ => none
  | _ => none

/-- The step at `i` is a compare-exchange that fails: in one locked access it puts back the word it finds. -/
def STrace.failed (tr : STrace) (img : SImage) (i : Nat) : Bool :=
  match tr[i]? with
  | some (s, .exec k rip) => (s.threads k).any fun t => match img.code rip with
    | some (.locked .cmpxchg o _) => word (read64 s.mem (t.addr o)) != word (t.reg .rax)
    | _ => false
  | _ => false

/-- The stores thread `k` put into its buffer in the steps `[a, n)`: one per store instruction, and those of
    the operating system with each of its system calls. -/
def STrace.storesIn (tr : STrace) (img : SImage) (k a n : Nat) : Nat :=
  ((List.range (n - a)).map fun i => match tr[a + i]? with
    | some (_, .exec k' rip) => if k' = k then (match img.code rip with
      | some (.store ..) => 1
      | _ => 0) else 0
    | some (_, .call k' _ _ _ ps) => if k' = k then (wordPendings ps).length else 0
    | _ => 0).sum

/-- The stores of thread `k` that reached memory in the steps `[a, n)`: by a drain step, and silently by a mapping or
    unmapping call of `k` (`SysIO.drains`: its buffer and the answer's stores) and by a trap of `k` (its buffer). The
    buffer of a stopped thread reaches memory by drain steps, all before its standstill (`SStep.stopNow`). -/
def STrace.drainsIn (tr : STrace) (img : SImage) (k a n : Nat) : Nat :=
  ((List.range (n - a)).map fun i => match tr[a + i]? with
    | some (_, .drain k' _) => if k' = k then 1 else 0
    | some (s, .call k' nn args r ps) =>
      (if k' = k ∧ img.io.drains nn args r = true then
        (s.threads k).elim 0 (·.buf.length) + (wordPendings ps).length else 0)
    | some (s, .trap k') => if k' = k then (s.threads k).elim 0 (·.buf.length) else 0
    | _ => 0).sum

/-- The step at `i` stands thread `j` still: the `stopNow` at which an earlier stop call by thread `k`
    takes effect on `j`, with `j` as it stood. -/
def STrace.stopEnds (tr : STrace) (i j k : Nat) (u : Thread) : Prop :=
  ∃ s, tr[i]? = some (s, SEv.stopNow j k) ∧ j ≠ k ∧ s.threads j = some u

/-- The store at `s` is the one that reaches memory at `d`: both in the same start, and as many stores of
    the thread were issued before `s` in that start as reached memory before `d` (buffers drain in order); or a call of
    the thread brings it there with the rest of the buffer (`SysIO.drains`). -/
def STrace.DrainOf (tr : STrace) (img : SImage) (s d : Nat) : Prop :=
  ∃ k rip o r st t a, tr[s]? = some (st, SEv.exec k rip) ∧ img.code rip = some (.store o r) ∧
    st.threads k = some t ∧ a ≤ s ∧ s < d ∧
    (a = 0 ∨ ∃ sc, tr[a - 1]? = some (sc, SEv.crash) ∨ ∃ sc,
      tr[a - 1]? = some (sc, SEv.crashWarm)) ∧ ¬ CrashBetween tr (a - 1) (d + 1) ∧
    ((∃ sd p, tr[d]? = some (sd, SEv.drain k p) ∧ p = ⟨t.addr o, bytesOf (t.reg r)⟩ ∧
      tr.storesIn img k a s = tr.drainsIn img k a d) ∨
    ∃ sd n args r' ps, tr[d]? = some (sd, SEv.call k n args r' ps) ∧ img.io.drains n args r' = true ∧
      tr.drainsIn img k a d ≤ tr.storesIn img k a s)

/-- The step at `m` puts a byte at the address `a` into memory: a drained store, a locked write, a write of an outside
    party, a fault of memory, or a call that zeroes a range it maps or drains its thread's buffer. -/
def STrace.WritesMem (tr : STrace) (img : SImage) (m a : Nat) : Prop :=
  (∃ s k p, tr[m]? = some (s, SEv.drain k p) ∧ p.addr ≤ a ∧ a < p.addr + p.bytes.length) ∨
  (∃ acc, tr.access img m = some acc ∧ acc.locked = true ∧ acc.addr ≤ a ∧ a < acc.addr + 8) ∨
  (∃ s party v, tr[m]? = some (s, SEv.outside party a v)) ∨
  (∃ s v, tr[m]? = some (s, SEv.fault a v)) ∨
  ∃ s k n args r ps, tr[m]? = some (s, SEv.call k n args r ps) ∧ img.io.drains n args r = true ∧
    ((∃ p, img.io.maps n args r = some p ∧ p.1 ≤ a ∧ a < p.1 + p.2 ∧
        ∀ b l, img.decl.durable = some (b, l) → a < 8 * b ∨ 8 * b + 8 * l ≤ a) ∨
      ∃ p ∈ (s.threads k).elim [] Thread.buf ++ wordPendings ps, p.addr ≤ a ∧ a < p.addr + p.bytes.length)

/-- Thread `k` reads the word at `a` from memory at step `j`, not from its own store buffer. -/
def STrace.ReadsMemory (tr : STrace) (j k a : Nat) : Prop :=
  ∃ t, tr.threadAt j k = some t ∧ ∀ p ∈ t.buf, ¬ (p.addr < a + 8 ∧ a < p.addr + p.bytes.length)

/-- Synchronisation on S: a store before its arrival; an arrived atomic store before an atomic read of
    its word from memory with no intervening write of the word; an arrived store before each later arrival from the
    same buffer and each later step of its thread that leaves the buffer empty; locked instructions on one word in
    order, and a locked instruction before such a read; a spawn with empty buffer before the new thread; an exit
    leaving the thread's buffer empty, or a stop, before a join of its context; every step of a thread, every drain
    of its buffer, every give to its context and the call that stops it, each with empty buffer, before it stands still;
    an unmap answered with zero before a later mapping over its range (the host hands out no range it still takes back);
    every step around a crash. -/
def STrace.Sync (tr : STrace) (img : SImage) (i j : Nat) : Prop :=
  i < j ∧
  (tr.DrainOf img i j ∨
    (∃ s a b, tr.DrainOf img s i ∧ tr.access img s = some a ∧ a.atomic = true ∧ tr.access img j = some b ∧
      b.atomic = true ∧ (b.writes = false ∨ b.locked = true) ∧ b.addr = a.addr ∧ tr.ReadsMemory j b.thread b.addr ∧
      ∀ m o, i < m → m < j → o < 8 → ¬ tr.WritesMem img m (b.addr + o)) ∨
    (∃ a b, tr.access img i = some a ∧ a.locked = true ∧ tr.access img j = some b ∧ b.atomic = true ∧
      b.addr = a.addr ∧ (b.locked = true ∨ (b.writes = false ∧ tr.ReadsMemory j b.thread b.addr ∧
        ∀ m o, i < m → m < j → o < 8 → ¬ tr.WritesMem img m (b.addr + o)))) ∨
    (∃ s k p, tr[i]? = some (s, SEv.drain k p) ∧ ((∃ s' q, tr[j]? = some (s', SEv.drain k q)) ∨
      ∃ t, tr.thread j = some k ∧ tr.threadAt (j + 1) k = some t ∧ t.buf = [])) ∨
    (∃ k t th, tr.thread i = some k ∧ tr.threadAt (i + 1) k = some th ∧ th.buf = [] ∧ tr.starts i t ∧
      tr.thread j = some t ∧ ¬ CrashBetween tr i j) ∨
    (∃ t th th' c, tr.ends i t ∧ tr.threadAt i t = some th ∧ tr.threadAt (i + 1) t = some th' ∧ th'.buf = [] ∧
      img.decl.ctxOf th.entry = some c ∧
      tr.op img j = some (.join c) ∧ ¬ CrashBetween tr i j) ∨
    (∃ t kk u, tr.stopEnds j t kk u ∧ (tr.thread i = some t ∨
      (∃ s p, tr[i]? = some (s, SEv.drain t p)) ∨
      ∃ k th, tr.thread i = some k ∧ tr.threadAt (i + 1) k = some th ∧ th.buf = [] ∧ (tr.stops img i t ∨
        ∃ c base keep w, tr.op img i = some (.give c base keep w) ∧ tr.ctx img j t = some c)) ∧
      ¬ CrashBetween tr i j) ∨
    (∃ s, tr[j]? = some (s, SEv.crash) ∨ tr[j]? = some (s, SEv.crashWarm)) ∨
      (∃ s, tr[i]? = some (s, SEv.crash) ∨ tr[i]? = some (s, SEv.crashWarm)) ∨
      (∃ s k n args ps p s' k' n' args' r' ps' q, tr[i]? = some (s, SEv.call k n args 0 ps) ∧
        img.io.unmaps n args = some p ∧ tr[j]? = some (s', SEv.call k' n' args' r' ps') ∧
        img.io.maps n' args' r' = some q ∧ p.1 < q.1 + q.2 ∧ q.1 < p.1 + p.2 ∧ ¬ CrashBetween tr i j))

/-- Happens-before on S: program order of each thread's instructions and system calls within a start, and
    synchronisation, closed under transitivity. -/
inductive SHb (tr : STrace) (img : SImage) : Nat → Nat → Prop where
  | po {i j k : Nat} : i < j → tr.thread i = some k → tr.thread j = some k → ¬ CrashBetween tr i j →
      SHb tr img i j
  | sync {i j : Nat} : tr.Sync img i j → SHb tr img i j
  | trans {i j k : Nat} : SHb tr img i j → SHb tr img j k → SHb tr img i k

end Gabbro.Core.S
