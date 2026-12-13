module

public import Core.Trusted.Axiomatic.Thread
public import Core.Trusted.Machine
public import Core.Trusted.Properties

/-
  The behaviour of an execution as each context sees it (its events in program order, without other events'
  indices and without durations), and the legs comparing behaviours: sequential consistency of programs
  whose atomics are sequentially consistent, sameness on every target, determinism of a program that
  declares it.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- An event without the indices of other events it names and without its duration. -/
def Ev.untimed : Ev → Ev
  | .alloc c b s g o l k p _ ly => .alloc c b s g o l k p 0 ly
  | .allocFail c s l k p _ ly ex => .allocFail c s l k p 0 ly ex
  | .free c h _ => .free c h 0
  | .access h e _ _ => .access h { e with rf := none } none 0
  | .send c m ch r _ => .send c m ch r none
  | .grant c d h _ => .grant c d h none
  | .crypto c k n p _ _ _ => .crypto c k n p none 0 none
  | .ctEq c a b _ _ _ => .ctEq c a b 0 none none
  | .tick c _ => .tick c 0
  | .spec c pc n _ _ sc ds => .spec c pc n 0 0 sc ds
  | e => e

/-- The event changes only the timing of the hardware: the touch of an instruction, a transient run, a
    touch of the outside. It is no part of what a context does. -/
def Ev.timing : Ev → Bool
  | .touch .. => true
  | .spec .. => true
  | .noise .. => true
  | .writeBack .. => true
  | _ => false

/-- `es` lists, in program order, the events of context `c` in `x` other than crashes and timing events,
    each read through `f`. -/
def Execution.ThreadIs (x : Execution) (f : Ev → Ev) (c : Ctx) (es : List Ev) : Prop :=
  ∃ is : List Nat, is.Pairwise x.po ∧
    (∀ i, i ∈ is ↔ ∃ e, x.event i = some e ∧ e.ctx = c ∧ e.ofHw = false ∧ e.timing = false) ∧
    is.map (fun i => (x.event i).map f) = es.map some

/-- Every context does the same in `x` and in `y`, read through `f`. -/
def SameThreads (f : Ev → Ev) (x y : Execution) : Prop :=
  ∀ c es, x.ThreadIs f c es ↔ y.ThreadIs f c es

/-- An instruction accesses memory plainly or sequentially consistently, and is no fence. -/
def Instr.scOnly : Instr → Bool
  | .load _ _ _ o _ _ => o == .na || o == .sc
  | .store _ _ _ o _ _ _ => o == .na || o == .sc
  | .swap _ _ _ _ o _ _ => o == .sc
  | .fence .. => false
  | _ => true

/-- The code's atomics are all sequentially consistent, and it has no fence. (Unbounded, over program and
    placed device code alike: a device program's relaxed store can be read stale by a program context, so
    bounding the premise to program code would claim the correspondence also for unconstrained device code.) -/
def Code.ScOnly (code : Code) : Prop :=
  ∀ pc i, code.instr pc = some i → Instr.scOnly i = true

/-- No outside party writes memory in the execution. Relaxed writes of an outside party (a device writing
    by DMA) may be seen in different orders by different contexts on hardware that is not multi-copy
    atomic, so sequential consistency is claimed only without them. -/
def Execution.NoOutsideWrites (x : Execution) (outside : Ctx → Bool) : Prop :=
  ∀ i h e a d, x.event i = some (.access h e a d) → e.kind.writes = true → outside e.ctx = false

/-- The code reads no clock, so its behaviour does not depend on durations. (Unbounded, like `ScOnly`:
    a device program that reads the clock and hands the value on makes the whole behaviour clock-dependent,
    so portability is claimed only for wholly clock-free code.) -/
def Code.ClockFree (code : Code) : Prop :=
  ∀ pc r, code.instr pc ≠ some (.clock r)

/-- Every context of the program that acted has ended, by itself or forced out. -/
def Execution.Complete (x : Execution) (outside : Ctx → Bool) : Prop :=
  ∀ c, outside c = false → (∃ i e, x.event i = some e ∧ e.ctx = c ∧ e.ofHw = false) →
    ∃ i, x.event i = some (.endCtx c) ∨ ∃ c₀ hs, x.event i = some (.preempt c₀ c hs)

/-- A message sent. -/
def Ev.isSend : Ev → Bool
  | .send .. => true
  | _ => false

open Classical in
/-- The start of the machine event `i` belongs to: the number of crashes before it. -/
noncomputable def Execution.startOf (x : Execution) (i : Nat) : Nat :=
  ((List.range x.size).filter fun k => decide (x.event k = some .crash ∧ Hb x k i)).length

/-- The event gives a handle to context `c`: a grant or a share to it. -/
def Ev.GivesTo (c : Ctx) : Ev → Prop
  | .grant _ d _ _ => d = c
  | .share _ d _ => d = c
  | _ => False

/-- Event `i` brings data into its context from outside its own start: an answer, a cell whose place the
    environment chose (an allocation: the address an allocator or a host picks, as address-space layout
    randomisation does, differs between runs), a handle an outside party gives, a read of a word an outside
    party wrote or the memory changed by a fault, or a read of a word written before the last crash (what an
    earlier start left in durable memory), or a clock reading (the time it observes comes from the hardware). -/
def Execution.InputAt (x : Execution) (outside : Ctx → Bool) (i : Nat) : Prop :=
  (∃ c m, x.event i = some (.recv c m)) ∨ (∃ c v, x.event i = some (.clockRead c v)) ∨
  (∃ c base size gen o l k p d ly, x.event i = some (.alloc c base size gen o l k p d ly)) ∨
  (∃ e, x.event i = some e ∧ outside e.ctx = true ∧ ∃ c, e.GivesTo c) ∨
    ∃ e j, x.event i = some e ∧ e.ReadsFrom j ∧
      ((∃ h' e' a' d', x.event j = some (.access h' e' a' d') ∧ outside e'.ctx = true) ∨
        (∃ l v, x.event j = some (.fault l v)) ∨ x.startOf j < x.startOf i)

/-- Event `i` belongs to the course of context `c` in start `n`: an event of `c`, or a handle an outside party
    gives to `c` (where it arrives among the events of `c` changes what `c` picks), other than a crash or a timing
    event. -/
def Execution.InCourse (x : Execution) (outside : Ctx → Bool) (c n i : Nat) : Prop :=
  ∃ e, x.event i = some e ∧ (e.ctx = c ∨ outside e.ctx = true ∧ e.GivesTo c) ∧ e.ofHw = false ∧
    e.timing = false ∧ x.startOf i = n

/-- `es` is the course of context `c` in start `n` of the machine: its events there and the handles outside
    parties give it, in the order of the execution, each without the indices of other events and without its
    duration. -/
def Execution.CourseIn (x : Execution) (outside : Ctx → Bool) (c n : Nat) (es : List Ev) : Prop :=
  ∃ is : List Nat, is.Pairwise (· < ·) ∧ (∀ i, i ∈ is ↔ x.InCourse outside c n i) ∧
    is.map (fun i => (x.event i).map Ev.untimed) = es.map some

open Classical in
/-- `vs` shows where in the course of context `c` in start `n` data enters from outside that start, and
    what: an input at its place, every other event as a blank. -/
noncomputable def Execution.InputViewIn (x : Execution) (outside : Ctx → Bool) (c n : Nat)
    (vs : List (Option Ev)) : Prop :=
  ∃ is : List Nat, is.Pairwise (· < ·) ∧ (∀ i, i ∈ is ↔ x.InCourse outside c n i) ∧
    is.map (fun i => if x.InputAt outside i then (x.event i).map Ev.untimed else none) = vs

/-- An answer arriving. -/
def Ev.isRecv : Ev → Bool
  | .recv .. => true
  | _ => false

/-- A write of memory. -/
def Ev.isAccessWrite : Ev → Bool
  | .access _ ev _ _ => ev.kind.writes
  | _ => false

/-- An authority or control effect whose occurrence `FaultsMasked` compares before a detection: passing or receiving a handle, creating, ending or erasing a cell, persisting, spawning, joining, forcing a context out, switching a domain, ending a context, wrapping, a cryptographic operation or a comparison. -/
def Ev.isEffect : Ev → Bool
  | .grant .. | .share .. | .alloc .. | .allocFail .. | .free .. | .quarantine .. | .revoke .. | .erase ..
  | .persist .. | .spawn .. | .join .. | .preempt .. | .switchDomain .. | .endCtx .. | .wrap ..
  | .crypto .. | .ctEq .. => true
  | _ => false

/-- Determinism, across crashes and faults, as the same course: in two executions of `E` in which every
    context takes in the same data from outside each start at the same places of its course (as far as both
    go; the places of its cells and the handles outside parties give it among them), every context runs the same course in each start, event for event, until one of the two is cut
    short by a crash (one course is a prefix of the other), and exactly the same when both executions end
    every context without a crash. How the contexts interleave, when the hardware crashes and where the
    memory fails change nothing else. -/
def DeterministicRuns (E : Execution → Prop) (outside : Ctx → Bool) : Prop :=
  ∀ x y, E x → E y →
    (∀ c n vs vs', x.InputViewIn outside c n vs → y.InputViewIn outside c n vs' → vs <+: vs' ∨ vs' <+: vs) →
    ∀ c n es es', x.CourseIn outside c n es → y.CourseIn outside c n es' →
      (es <+: es' ∨ es' <+: es) ∧
      (x.Complete outside → y.Complete outside → (∀ i, x.event i ≠ some .crash) → (∀ i, y.event i ≠ some .crash) →
        es = es')

/-- The questions walk the protocol `ts` from state `s`, starting again from state `0` at every crash (`none`):
    every question has a transition. The walk is existential: a state and question with several transitions
    may continue by any of them, so a run is kept when some walk follows it. -/
inductive WalksStarts (ts : List (Nat × Nat × Nat)) : Nat → List (Option Nat) → Prop where
  | nil (s : Nat) : WalksStarts ts s []
  | crash {s : Nat} {rest : List (Option Nat)} : WalksStarts ts 0 rest → WalksStarts ts s (none :: rest)
  | step {s q s' : Nat} {rest : List (Option Nat)} :
      (s, q, s') ∈ ts → WalksStarts ts s' rest → WalksStarts ts s (some q :: rest)

/-- The questions of the messages the program sends on channel `ch` in a run of A, whichever context sends
    them, with a crash as `none`. -/
def sentOn (ch : Nat) (run : Run) : List (Option Nat) :=
  List.filterMap (fun (st : Step) => match st with
    | .send _ m ch' _ _ => if ch' = ch then some (some m.qid) else none
    | .crash => some none
    | _ => none) run

/-- The questions of the messages sent on channel `ch` among events, with a crash as `none`. -/
def sentOnEvs (ch : Nat) (es : List Ev) : List (Option Nat) :=
  es.filterMap fun e => match e with
    | .send _ m ch' _ _ => if ch' = ch then some (some m.qid) else none
    | .crash => some none
    | _ => none

/-- Protocols in a run of A, per start and per channel: the messages the program sends on a channel with a
    declared protocol, from all its contexts together, walk it, from its first state again after every crash
    (the peer sees the crash, and it sees one channel, not the contexts behind it); and two sends on such a
    channel in one start are ordered by happens-before, so the order the peer sees is the program's and not
    a race. A protocol binds what the program sends; what arrives is the outside's choice, free as everywhere
    in the model, and the program reacts to it within the protocol (a session between two programs binds both
    sides, `Compose`). -/
def ProtocolsKept (protocol : Nat → Option (List (Nat × Nat × Nat))) (run : Run) : Prop :=
  ∀ ch ts, protocol ch = some ts → WalksStarts ts 0 (sentOn ch run) ∧
    ∀ i j c c' m m' r r' a a', i < j → run[i]? = some (.send c m ch r a) → run[j]? = some (.send c' m' ch r' a') →
      (∀ k, i < k → k < j → run[k]? ≠ some .crash) → Gabbro.Core.Ref.StepHb run i j

/-- The sends on channel `ch` and the crashes of an execution, in happens-before. -/
def Execution.ChannelCrashIs (x : Execution) (ch : Nat) (es : List Ev) : Prop :=
  ∃ is : List Nat, is.Pairwise (Hb x) ∧
    (∀ i, i ∈ is ↔ ∃ e, x.event i = some e ∧ ((∃ c m r a, e = .send c m ch r a) ∨ e = .crash)) ∧
    is.map x.event = es.map some

/-- Protocols in an execution of B, per start and per channel, as in A: two sends on a channel with a declared
    protocol with no crash between them are ordered by happens-before, and the messages sent there, from all
    contexts together and in happens-before, walk it, from its first state again after every crash; what
    arrives is the outside's choice, as in A. -/
def Execution.ProtocolsKept (x : Execution) (protocol : Nat → Option (List (Nat × Nat × Nat))) : Prop :=
  ∀ ch ts, protocol ch = some ts →
    (∀ i j c c' m m' r r' a a', i < j → x.event i = some (.send c m ch r a) → x.event j = some (.send c' m' ch r' a') →
      (∀ k, i < k → k < j → x.event k ≠ some .crash) → Hb x i j) ∧
    ∀ es, x.ChannelCrashIs ch es → WalksStarts ts 0 (sentOnEvs ch es)

end Gabbro.Core.Axiomatic
