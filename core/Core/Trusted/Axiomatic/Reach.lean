module

public import Core.Trusted.Axiomatic.Behaviour
public import Core.Trusted.Decl

/-
  Confinement of components: a context with a declared reach sends only on the channels and asks only the
  questions of its reach, passes no handle to an outside party or a declared device (the goal names devices
  as outside here), and starts only contexts whose declared reach lies within its own. So a component (a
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
  | .grant c d _ _ => ∀ r, decl.reach c = some r → decl.outside d = false
  | .share c d _ => ∀ r, decl.reach c = some r → decl.outside d = false
  | .spawn c c' _ => ∀ r, decl.reach c = some r → ∃ r', decl.reach c' = some r' ∧ reachWithin r' r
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
  | .grant c d _ _ => ∀ r, reach c = some r → outside d = false
  | .share c d _ => ∀ r, reach c = some r → outside d = false
  | .spawn c c' _ => ∀ r, reach c = some r → ∃ r', reach c' = some r' ∧ reachWithin r' r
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

/-- Faults are masked: every execution in `E` with at most `k` faults of the memory has a fault-free
    execution in `E` in which every context received at least the answers and sent at least the messages it
    did, in the same interleaved order (as on S), up to the point `p` at which it detected a fault after one came (with `p` none,
    faults are corrected and never detected). After the detection a context follows its own fault logic, under
    every other guarantee. The point `p` is a detection of faults only: no fault-free execution in `E` ever
    marks it, so a program cannot mask nothing by marking it where no fault came. -/
def FaultsMasked (E : Execution → Prop) (k : Nat) (p : Option Nat) : Prop :=
  (∀ pt, p = some pt → ∀ y, E y → (∀ i l v, y.event i ≠ some (.fault l v)) → ∀ i c, y.event i ≠ some (.mark c pt)) ∧
  ∀ x, E x → x.FaultsAtMost k → ∃ y, E y ∧ (∀ i l v, y.event i ≠ some (.fault l v)) ∧
    ∀ c es es', x.BeforeDetection Ev.untimed c p es → y.ThreadIs Ev.untimed c es' →
      es.filter (fun e => e.isSend || e.isRecv) <+: es'.filter (fun e => e.isSend || e.isRecv)

end Gabbro.Core.Axiomatic
