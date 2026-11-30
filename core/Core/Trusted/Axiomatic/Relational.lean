module

public import Core.Trusted.Axiomatic.Flow

/-
  The relational guarantees of machine B. They compare two runs, so they cannot be properties of a single
  event graph: noninterference of public inputs and outputs, and isolation of the timing of a domain.
  The sequences they compare are read off program order, per context.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- Event `i` is the `k`-th event (counting from zero in program order, per context) among the events of
    its context that satisfy `P`. -/
def Execution.NthOf (x : Execution) (P : Ev → Prop) (c k i : Nat) : Prop :=
  ∃ e, x.event i = some e ∧ e.ctx = c ∧ P e ∧
    ∃ ps : List Nat, ps.Nodup ∧ ps.length = k ∧
      ∀ j, j ∈ ps ↔ (x.po j i ∧ ∃ f, x.event j = some f ∧ f.ctx = c ∧ P f)

/-- A public input: a message of label zero arrives. -/
def Ev.PublicRecv (payload : Nat) : Ev → Prop
  | .recv _ m => m.label = 0 ∧ m.payload = payload
  | _ => False

/-- A public output: a message goes out on the public channel and is not a declared release. -/
def Ev.PublicSend (payload : Nat) : Ev → Prop
  | .send _ m ch r _ => ch = 0 ∧ r = false ∧ m.payload = payload
  | _ => False

/-- A clock reading of a given value. -/
def Ev.ReadsClock (observed : Nat) : Ev → Prop
  | .clockRead _ o => o = observed
  | _ => False

/-- A step duration of a given value, for events that charge a duration. -/
def Ev.HasDuration (dur : Nat) (e : Ev) : Prop :=
  e.duration = dur

/-- The context `c` gets the same public inputs in `x` and `y`: the `k`-th public input has the same
    payload in both, for every `k`. -/
def SameInputs (x y : Execution) (c : Nat) : Prop :=
  ∀ k v, (∃ i, x.NthOf (Ev.PublicRecv v) c k i) ↔ (∃ i, y.NthOf (Ev.PublicRecv v) c k i)

/-- Progress-insensitive noninterference over a set of runs of one program: runs that give every context
    the same public inputs have public outputs that agree wherever both have an output. -/
def NoninterferentRuns (runs : Execution → Prop) : Prop :=
  ∀ x y, runs x → runs y → (∀ c, SameInputs x y c) →
    ∀ c k v w, (∃ i, x.NthOf (Ev.PublicSend v) c k i) → (∃ i, y.NthOf (Ev.PublicSend w) c k i) → v = w

/-- The context `c` acts only in the domain `d` in the run `x`. -/
def Execution.InDomain (x : Execution) (c d : Nat) : Prop :=
  ∀ i e, x.event i = some e → e.ctx = c → x.DomainAt c i d

/-- Time isolation over a set of runs: in an isolated domain, a context whose own step durations agree in
    two runs reads the same clock values in both. -/
def TimeIsolated (isolated : Nat → Prop) (runs : Execution → Prop) : Prop :=
  ∀ x y, runs x → runs y → ∀ c d, isolated d → x.InDomain c d → y.InDomain c d →
    (∀ k n, (∃ i, x.NthOf (Ev.HasDuration n) c k i) ↔ (∃ i, y.NthOf (Ev.HasDuration n) c k i)) →
    ∀ k o, (∃ i, x.NthOf (Ev.ReadsClock o) c k i) ↔ (∃ i, y.NthOf (Ev.ReadsClock o) c k i)

end Gabbro.Core.Axiomatic
