module

public import Core.Trusted.Platform.S.Ops

/-
  What a compiled program means on S, in S's own terms. A compiled program is an image: its code, at each
  instruction address the mark of what that instruction realises of the language (`SOp`), what the program
  declares (`SDecl`), and which system calls are its inputs, outputs and mappings of memory (`SysIO`). A run
  of the image is read as a trace of S events. Wherever S itself shows an effect, the statements read it
  from the trace and not from a mark: the bytes accessed and their values, the inputs and outputs (system
  calls the image's `SysIO` classifies), the end of a thread, the labels of data (computed from the declared
  labels of inputs through the instructions), and the context a thread runs (named by the address it started
  at). Marks name only what S cannot see: the logical regions, locks, domains and clauses of the language.
  Happens-before on S is the order x86-TSO gives: program order of the instructions and system calls of a
  thread; a store before its arrival in memory; an atomic store that arrived in memory before an atomic read
  of the same word that reads it from memory; locked instructions on one word in the order they ran; a
  spawning or exiting system call made with an empty store buffer before the steps of the new thread, or a
  join of the ended one; and every step around a crash. Nothing here refers to machine A or machine B.
-/

@[expose] public section

namespace Gabbro.Core.S

/-- What the program declares, in S's terms, by context (a context is named by the address its threads start
    at): the context of each start address; the outside parties; the starting domain of each context and the
    level of each domain; the clearance of each outside party; memory limits, budgets and shares per domain;
    hold limits per lock; the reach and releases of each context; the protocol of each channel and the
    session of each linked channel; the duration of a constant-time comparison; the recovery invariant over
    durable memory; whether the program is deterministic; the faults it masks; the weights of the random
    questions; the bounds on ending, almost-sure ending, expected steps, privacy and guessing; the label of the answers to each question (`declare label Q N`); and the durable region
    (`declare durable B N`: the words from word address `B`, so the bytes from `8 * B`). -/
structure SDecl where
  ctxOf : Nat → Option Nat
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
  ends : List (Nat × Nat × Nat × Nat)
  terminates : Nat → Bool
  expected : Nat → Option Nat
  privacy : Nat → Option (Nat × Nat)
  guess : Nat → Option (Nat × Nat × Nat)
  qlabel : Nat → Nat
  durable : Option (Nat × Nat)
  switches : Nat → Nat → Bool := fun d e => d = e
  /-- The contexts the text declares as devices: on S part of the host, never run by a thread of the image. -/
  device : Nat → Bool := fun _ => false

/-- The label of what a party outside the image writes and may read: the clearance of an outside party, the level
    of the domain a device runs in. -/
def SDecl.partyLabel (d : SDecl) (p : Nat) : Nat := if d.device p then d.level (d.domain0 p) else d.clearance p

/-- How system calls carry the language's input and output, as the host contract lays it down: which calls
    send `(channel, question, payload)` to the outside and which range of memory they send with it, which ask
    the outside a question, which map memory into the program (the range, from the arguments and the result),
    and which of them at an address the program passes, and which range of memory the operating system may
    store into; and, of an output call, the argument that carries its payload. The label of an answer is the one the program text declares for its question
    (`SDecl.qlabel`), never a value the code passes. -/
structure SysIO where
  output : Nat → List Nat → Option (Nat × Nat × Nat)
  payloadArg : Nat → Option Nat
  input : Nat → List Nat → Option Nat
  maps : Nat → List Nat → Nat → Option (Nat × Nat)
  /-- The calls that are mappings, by number and arguments, whatever their result: a mapping call that
      fails is still a mapping call, and a call that is no mapping call does not become one by succeeding
      under some other result. -/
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

/-- Labels are sets of compartments, one per bit: data of label `a` may flow to a party of label `b` when every
    compartment of `a` is one of `b`; data computed from two values carries both their compartments (`|||`). -/
def LFlows (a b : Nat) : Prop := a &&& b = a

/-- A compiled program on S. -/
structure SImage where
  code : Nat → Option SInstr
  ann : Nat → Option SOp
  decl : SDecl
  io : SysIO

/-- A run of an image: the steps taken from a state, each with the state before it. -/
inductive SRun (img : SImage) (os : Os) (hw : SHw) : SState → List (SState × SEv) → SState → Prop where
  | nil (s : SState) : SRun img os hw s [] s
  | cons {s s' s'' : SState} {e : SEv} {rest : List (SState × SEv)} :
      SStep img.code os hw s e s' → SRun img os hw s' rest s'' → SRun img os hw s ((s, e) :: rest) s''

/-- A trace: the steps of a run, each with the state before it. -/
abbrev STrace := List (SState × SEv)

/-- The thread whose instruction, system call or flush the step at `i` is; drains, evictions, crashes and
    faults are no instruction of a thread. -/
def STrace.thread (tr : STrace) (i : Nat) : Option Nat :=
  (tr[i]?).bind fun p => match p.2 with
    | .exec k _ => some k
    | .call k .. => some k
    | .flush k _ => some k
    | .trap k => some k
    | .wait k => some k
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
  | _ => none

/-- A crash lies strictly between the steps `a` and `b`. -/
def CrashBetween (tr : STrace) (a b : Nat) : Prop :=
  ∃ k s, a < k ∧ k < b ∧ tr[k]? = some (s, SEv.crash)

/-- The step at `i` ends thread `k`: a system call after which the thread, running before, has exited (its own
    exit, or a stop of it by another thread). -/
def STrace.ends (tr : STrace) (i k : Nat) : Prop :=
  ∃ s k' n args r ps, tr[i]? = some (s, SEv.call k' n args r ps) ∧ (s.threads k).map Thread.done = some false ∧
    ((tr[i + 1]?).bind fun p => p.1.threads k).map Thread.done = some true

/-- The end of thread `k` at the last step of the trace, read from the final state `s` of the run: a call at
    `i` with `i + 1 = tr.length` after which the thread has exited. -/
def STrace.endsEnd (tr : STrace) (s : SState) (i k : Nat) : Prop :=
  ∃ k' n args r ps st, tr[i]? = some (st, SEv.call k' n args r ps) ∧
    (st.threads k).map Thread.done = some false ∧ i + 1 = tr.length ∧
    (s.threads k).map Thread.done = some true

/-- The step at `i` forces out thread `j`: a stop call of another thread that names it while it runs. -/
def STrace.stops (tr : STrace) (img : SImage) (i j : Nat) : Prop :=
  ∃ s k n args r ps t, tr[i]? = some (s, SEv.call k n args r ps) ∧ img.io.stops n = true ∧ args.getD 0 0 = j ∧
    k ≠ j ∧ s.threads j = some t ∧ t.done = false

/-- The step at `i` starts thread `t`: a system call after which the slot `t` holds a thread. -/
def STrace.starts (tr : STrace) (i t : Nat) : Prop :=
  ∃ s k n args r ps, tr[i]? = some (s, SEv.call k n args r ps) ∧ (s.threads t).isNone ∧
    ((tr[i + 1]?).bind fun p => p.1.threads t).isSome

/-- The step at `i` is an output of thread `k`: `(channel, question, payload)`. -/
def STrace.output (tr : STrace) (img : SImage) (i k ch q v : Nat) : Prop :=
  ∃ s n args r ps, tr[i]? = some (s, SEv.call k n args r ps) ∧ img.io.output n args = some (ch, q, v)

/-- The step at `i` is an input of thread `k`: the answer `r` to question `q` as the thread receives it (the
    word the host's answer leaves in its register), of the label `l` the text declares for `q`. -/
def STrace.input (tr : STrace) (img : SImage) (i k q l r : Nat) : Prop :=
  ∃ s n args r' ps, tr[i]? = some (s, SEv.call k n args r' ps) ∧ r = word r' ∧ img.io.input n args = some q ∧
    l = img.decl.qlabel q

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
    | some (.xchg o r) => some ⟨k, t.addr o, true, t.reg r, true, true⟩
    | some (.cmpxchg o r) =>
      some ⟨k, t.addr o, true, (if word (read64 s.mem (t.addr o)) = word (t.reg .rax) then t.reg r
        else read64 s.mem (t.addr o)), true, true⟩
    | _ => none
  | _ => none

/-- The bytes `[a, a + 8)` and `[b, b + 8)` overlap. -/
def overlap8 (a b : Nat) : Prop := a < b + 8 ∧ b < a + 8

/-- The stores thread `k` put into its buffer in the steps `[a, n)`: one per store instruction, and those of
    the operating system with each of its system calls. -/
def STrace.storesIn (tr : STrace) (img : SImage) (k a n : Nat) : Nat :=
  ((List.range (n - a)).map fun i => match tr[a + i]? with
    | some (_, .exec k' rip) => if k' = k then (match img.code rip with
      | some (.store ..) => 1
      | _ => 0) else 0
    | some (_, .call k' _ _ _ ps) => if k' = k then ps.length else 0
    | _ => 0).sum

/-- The stores of thread `k` that reached memory in the steps `[a, n)`. -/
def STrace.drainsIn (tr : STrace) (k a n : Nat) : Nat :=
  ((List.range (n - a)).filter fun i => match tr[a + i]? with
    | some (_, .drain k' _) => k' == k
    | _ => false).length

/-- The step at `i` forces out thread `j` (another thread's stop call naming it), whose buffer the exit
    drains: the stop and the thread as it stood. -/
def STrace.stopDrains (tr : STrace) (img : SImage) (i j : Nat) (u : Thread) : Prop :=
  ∃ s k n args r ps, tr[i]? = some (s, SEv.call k n args r ps) ∧ img.io.stops n = true ∧ args.getD 0 0 = j ∧
    j ≠ k ∧ s.threads j = some u

/-- The store at `s` is the one that reaches memory at `d`: both in the same start, and as many stores of
    the thread were issued before `s` in that start as reached memory before `d` (buffers drain in order); or
    `d` stops the thread while the store is still in its buffer, and the exit drains it. -/
def STrace.DrainOf (tr : STrace) (img : SImage) (s d : Nat) : Prop :=
  ∃ k rip o r st a, tr[s]? = some (st, SEv.exec k rip) ∧ img.code rip = some (.store o r) ∧ a ≤ s ∧ s < d ∧
    (a = 0 ∨ ∃ sc, tr[a - 1]? = some (sc, SEv.crash)) ∧ ¬ CrashBetween tr (a - 1) (d + 1) ∧
    ((∃ sd p, tr[d]? = some (sd, SEv.drain k p) ∧ tr.storesIn img k a s = tr.drainsIn k a d) ∨
      (∃ u, tr.stopDrains img d k u) ∧ tr.drainsIn k a d ≤ tr.storesIn img k a s)

/-- The step at `m` puts a byte at the address `a` into memory: a drained store, a locked write, a stop whose
    exit drains a store of the stopped thread, a write of an outside party or a fault of memory. -/
def STrace.WritesMem (tr : STrace) (img : SImage) (m a : Nat) : Prop :=
  (∃ s k p, tr[m]? = some (s, SEv.drain k p) ∧ p.addr ≤ a ∧ a < p.addr + p.bytes.length) ∨
  (∃ acc, tr.access img m = some acc ∧ acc.locked = true ∧ acc.addr ≤ a ∧ a < acc.addr + 8) ∨
  (∃ j u p, tr.stopDrains img m j u ∧ p ∈ u.buf ∧ p.addr ≤ a ∧ a < p.addr + p.bytes.length) ∨
  (∃ s party v, tr[m]? = some (s, SEv.outside party a v)) ∨
  ∃ s v, tr[m]? = some (s, SEv.fault a v)

/-- Thread `k` reads the word at `a` from memory at step `j`, not from its own store buffer. -/
def STrace.ReadsMemory (tr : STrace) (j k a : Nat) : Prop :=
  ∃ t, tr.threadAt j k = some t ∧ ∀ p ∈ t.buf, ¬ (p.addr < a + 8 ∧ a < p.addr + p.bytes.length)

/-- Synchronisation on S: a store before its arrival in memory; an atomic store that arrived in memory before
    an atomic read of the same word that reads it from memory with no write of any byte of the word between
    (by a thread, the host, an outside party or a fault); locked
    instructions on one word, and a locked instruction (a failed `lock cmpxchg` writes the old word back and is
    in the global order) before an atomic read of the word from memory; a spawn made
    with an empty buffer before the new thread; an exit or a stop that leaves the ending thread's buffer empty
    (no store the host makes with the exit call is still buffered; a stop drains the buffer) before a join of
    the context of the thread that ends; every step of a thread, and every give to its context made with an
    empty buffer, before a stop of
    it (the forced exit drains the thread's buffer into memory and passes on what the thread holds); and every
    step around a crash. -/
def STrace.Sync (tr : STrace) (img : SImage) (i j : Nat) : Prop :=
  i < j ∧
  (tr.DrainOf img i j ∨
    (∃ s a b, tr.DrainOf img s i ∧ tr.access img s = some a ∧ a.atomic = true ∧ tr.access img j = some b ∧
      b.atomic = true ∧ (b.writes = false ∨ b.locked = true) ∧ b.addr = a.addr ∧ tr.ReadsMemory j b.thread b.addr ∧
      ∀ m o, i < m → m < j → o < 8 → ¬ tr.WritesMem img m (b.addr + o)) ∨
    (∃ a b, tr.access img i = some a ∧ a.locked = true ∧ tr.access img j = some b ∧ b.atomic = true ∧
      b.addr = a.addr ∧ (b.locked = true ∨ (b.writes = false ∧ tr.ReadsMemory j b.thread b.addr ∧
        ∀ m o, i < m → m < j → o < 8 → ¬ tr.WritesMem img m (b.addr + o)))) ∨
    (∃ k t th, tr.thread i = some k ∧ tr.threadAt (i + 1) k = some th ∧ th.buf = [] ∧ tr.starts i t ∧
      tr.thread j = some t ∧ ¬ CrashBetween tr i j) ∨
    (∃ t th th' c, tr.ends i t ∧ tr.threadAt i t = some th ∧ tr.threadAt (i + 1) t = some th' ∧ th'.buf = [] ∧
      img.decl.ctxOf th.entry = some c ∧
      tr.op img j = some (.join c) ∧ ¬ CrashBetween tr i j) ∨
    (∃ t, tr.stops img j t ∧ (tr.thread i = some t ∨
      ∃ k th c base keep w, tr.thread i = some k ∧ tr.threadAt (i + 1) k = some th ∧ th.buf = [] ∧
        tr.op img i = some (.give c base keep w) ∧ tr.ctx img j t = some c) ∧ ¬ CrashBetween tr i j) ∨
    (∃ s, tr[j]? = some (s, SEv.crash)) ∨ (∃ s, tr[i]? = some (s, SEv.crash)))

/-- Happens-before on S: program order of each thread's instructions and system calls within a start, and
    synchronisation, closed under transitivity. -/
inductive SHb (tr : STrace) (img : SImage) : Nat → Nat → Prop where
  | po {i j k : Nat} : i < j → tr.thread i = some k → tr.thread j = some k → ¬ CrashBetween tr i j →
      SHb tr img i j
  | sync {i j : Nat} : tr.Sync img i j → SHb tr img i j
  | trans {i j k : Nat} : SHb tr img i j → SHb tr img j k → SHb tr img i k

end Gabbro.Core.S
