module

public import Core.Trusted.Axiomatic.Behaviour
public import Core.Trusted.Decl

/-
  Confinement of components: a context with a declared reach sends only on the channels and asks only the
  questions of its reach, passes no handle to an outside party or a declared device (the goal names devices
  as outside here), starts only contexts whose declared reach lies within its own, and forces no context out
  (a forced exit hands it the victim's handles, authority it was not granted). So a component (a
  library, a dependency) declared with a reach reaches nothing of the outside beyond it, whatever its code
  does, and neither do the contexts it starts; what the program itself hands it (a handle to a device's
  mailbox) is authority the program grants it.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The reach `r` lies within the reach `r'`. -/
def reachWithin (r r' : List Nat × List Nat) : Prop := (∀ ch ∈ r.1, ch ∈ r'.1) ∧ ∀ q ∈ r.2, q ∈ r'.2

/-- A step keeps the declared reach of its context. -/
def reachAt (decl : Decl) (_ : State) : Step → Prop
  | .send c _ ch _ _ => ∀ r, decl.reach c = some r → ch ∈ r.1
  | .ask c q => ∀ r, decl.reach c = some r → q ∈ r.2
  | .grant c d _ _ _ => ∀ r, decl.reach c = some r → decl.outside d = false
  | .share c d _ _ => ∀ r, decl.reach c = some r → decl.outside d = false
  | .spawn c c' _ => ∀ r, decl.reach c = some r → ∃ r', decl.reach c' = some r' ∧ reachWithin r' r
  | .preempt c _ => ∀ r, decl.reach c = some r → False
  | _ => True

/-- Reach in a run of A: every step keeps the declared reach of its context. -/
def ReachKept (decl : Decl) (init : State) (steps : Run) : Prop := AllSteps init steps (reachAt decl)

end Gabbro.Core.Ref

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- An event keeps the declared reach of its context. -/
def reachOk (reach : Ctx → Option (List Nat × List Nat)) (outside : Ctx → Bool) : Ev → Prop
  | .send c _ ch _ _ => ∀ r, reach c = some r → ch ∈ r.1
  | .ask c q => ∀ r, reach c = some r → q ∈ r.2
  | .grant c d _ _ _ => ∀ r, reach c = some r → outside d = false
  | .share c d _ _ => ∀ r, reach c = some r → outside d = false
  | .spawn c c' _ => ∀ r, reach c = some r → ∃ r', reach c' = some r' ∧ reachWithin r' r
  | .preempt c _ _ => ∀ r, reach c = some r → False
  | _ => True

/-- Reach in an execution of B: every event keeps the declared reach of its context. -/
def Execution.ReachKept (x : Execution) (reach : Ctx → Option (List Nat × List Nat)) (outside : Ctx → Bool) :
    Prop :=
  ∀ i e, x.event i = some e → reachOk reach outside e

/-- The faults of the memory in the execution hit at most `k` words, each counted once (as on S). -/
def Execution.FaultsAtMost (x : Execution) (k : Nat) : Prop :=
  ∃ ls : List Nat, ls.length ≤ k ∧ ∀ i l v, x.event i = some (.fault l v) → l ∈ ls

/-- The event at `i` marks the point `p` after a fault of the memory came: the detection of a fault. -/
def Execution.detects (x : Execution) (p : Option Nat) (i : Nat) : Bool :=
  match p, x.event i with
  | some p, some (.mark _ p') => p' == p && (List.range i).any fun j => match x.event j with
    | some (.fault ..) => true
    | _ => false
  | _, _ => false

/-- The events of context `c` in program order, read through `f`, before it first detects a fault (all of
    them when it detects none). -/
def Execution.BeforeDetection (x : Execution) (f : Ev → Ev) (c : Ctx) (p : Option Nat) (es : List Ev) : Prop :=
  ∃ is : List Nat, is.Pairwise x.po ∧
    (∀ i, i ∈ is ↔ ∃ e, x.event i = some e ∧ e.ctx = c ∧ e.ofHw = false ∧ e.timing = false) ∧
    (is.takeWhile fun i => !x.detects p i).map (fun i => (x.event i).map f) = es.map some

/-- The last step at which some context detects a fault at the point `p`, if any. -/
def Execution.lastDetection (x : Execution) (p : Option Nat) : Option Nat :=
  ((List.range x.size).filter fun i => x.detects p i).getLast?

/-- The steps the environment and the hardware choose in an execution up to step `n` (with `n` none, all of them), but
its faults of memory, untimed, in order: crashes, faults of a register (without the address the program stands at, which
the program decides), touches of the outside, write-backs, the writes of outside parties (what an outside party reads
follows the program, so it is no choice of the environment), and the grants, shares and creations of outside parties
(which handle and which cell an outside party passes or creates is its choice). The answers are compared context by
context (`FaultsMasked`). Not fixed: where these steps fall between the steps of the program, the durations of steps
(which a clock read shows), and the places of the program's own cells (its allocations), but where a write of an outside
party lands. -/
def Execution.envUpTo (x : Execution) (outside : Ctx → Bool) (n : Option Nat) : List Ev :=
  ((List.range x.size).filter fun i => match n with
    | some n => decide (i ≤ n)
    | none => true).filterMap fun i => (x.event i).bind fun e => match e with
    | .crash | .crashWarm | .noise .. | .writeBack _ => some e.untimed
    | .glitch c _ r v h => some (.glitch c 0 r v h)
    | .access _ ev _ _ => if outside ev.ctx = true ∧ ev.kind.writes = true then some e.untimed else none
    | .grant c _ _ _ _ => if outside c = true then some e.untimed else none
    | .share c _ _ _ => if outside c = true then some e.untimed else none
    | .alloc c .. => if outside c = true then some e.untimed else none
    | _ => none

/-- Faults of memory are masked: every execution in `E` with at most `k` faults of the memory has an execution in `E`
free of faults of memory (faults of registers may occur in it, and `envUpTo` fixes them to those of the faulty
execution, so register faults are fixed here, not masked; only faults of memory are masked) in which every context
received the answers, sent the messages, passed and received handles, created and ended cells, erased and persisted,
spawned, joined, forced a context out, switched domain, ended, wrapped, operated cryptographically, compared and wrote
memory it did, in the same order of those events: exactly when it detected no fault, and at least those before its
detection at the point `p` when it detected one; with `p` none faults are corrected and never detected. After its
detection a context follows its own fault logic, under every other guarantee. The point `p` is a detection of faults of
memory only: no memory-fault-free execution in `E` ever marks it. The comparison execution has exactly the other choices
of the environment and the hardware that `envUpTo` lists, up to the last detection when a context detected a fault: it
invents none of them to stand in for a fault. -/
def FaultsMasked (E : Execution → Prop) (outside : Ctx → Bool) (k : Nat) (p : Option Nat) : Prop :=
  (∀ pt, p = some pt → ∀ y, E y → (∀ i l v, y.event i ≠ some (.fault l v)) → ∀ i c, y.event i ≠ some (.mark c pt)) ∧
  ∀ x, E x → x.FaultsAtMost k → ∃ y, E y ∧ (∀ i l v, y.event i ≠ some (.fault l v)) ∧
    (match x.lastDetection p with
      | some n => x.envUpTo outside (some n) <+: y.envUpTo outside none
      | none => y.envUpTo outside none = x.envUpTo outside none) ∧
    ∀ c es es', x.BeforeDetection Ev.untimed c p es → y.ThreadIs Ev.untimed c es' →
      es.filter (fun e => e.isSend || e.isRecv || e.isAccessWrite || e.isEffect) <+:
        es'.filter (fun e => e.isSend || e.isRecv || e.isAccessWrite || e.isEffect) ∧
      ((∀ i e, x.detects p i = true → x.event i = some e → e.ctx ≠ c) →
        es.filter (fun e => e.isSend || e.isRecv || e.isAccessWrite || e.isEffect) =
          es'.filter (fun e => e.isSend || e.isRecv || e.isAccessWrite || e.isEffect))

end Gabbro.Core.Axiomatic
