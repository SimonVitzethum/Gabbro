module

public import Core.Trusted.Axiomatic.Bounds

/-
  Noninterference over machine B, for every observer level `ℓ`. The observer at level `ℓ` is all outside
  parties whose clearance is at most `ℓ`, together. It sees every send of the program on a channel up to `ℓ`
  that is not a declared release, every question the program asks the outside, and every write of the
  program to a cell it can read: a cell one of its parties holds a handle to at some event, or any cell when
  one of its parties is unconfined. What enters a run from the outside is an answer, a write of an outside
  party and a crash; an answer above `ℓ` and a write of an outside party into a cell above `ℓ` are secret at
  `ℓ`. A set of executions is noninterferent at `ℓ` when every execution in it is matched by one in it whose
  secrets at `ℓ` are all zero, with the same inputs and the same observations at `ℓ`: what the observer
  sees could have happened without any secret.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- What the observer sees of the program: a send, a question, a write to a cell it can read. -/
inductive Obs where
  | sent (c : Ctx) (channel qid payload : Nat)
  | asked (c : Ctx) (qid : Nat)
  | wrote (c : Ctx) (loc value : Nat)
  deriving DecidableEq

/-- What enters a run from the outside: an answer, a write of an outside party, a crash. -/
inductive Input where
  | answer (c : Ctx) (qid label payload : Nat)
  | written (d : Ctx) (loc value : Nat)
  | crash
  deriving DecidableEq

/-- The outside party `d` belongs to the observer at level `ℓ`. -/
def Observer (outside : Ctx → Bool) (clearance : Ctx → Nat) (ℓ d : Nat) : Prop :=
  outside d = true ∧ clearance d ≤ ℓ

/-- The observer at level `ℓ` can read the cell of the handle `h`: one of its parties is unconfined, or
    holds a handle to that cell at some event. -/
def Execution.ReadableAt (x : Execution) (outside conf : Ctx → Bool) (clearance : Ctx → Nat) (ℓ : Nat)
    (h : Handle) : Prop :=
  ∃ d, Observer outside clearance ℓ d ∧
    (conf d = false ∨ ∃ h' j, x.Holds d h' j ∧ h'.base = h.base ∧ h'.gen = h.gen)

/-- The cell of the handle `h` has a label above `ℓ`. -/
def Execution.CellAbove (x : Execution) (h : Handle) (ℓ : Nat) : Prop :=
  ∀ lb, x.CellLabel h lb → ℓ < lb

open Classical in
/-- What the observer at level `ℓ` sees of an event. -/
noncomputable def Execution.obsOf (x : Execution) (outside conf : Ctx → Bool) (clearance : Ctx → Nat)
    (ℓ : Nat) : Option Ev → Option Obs
  | some (.send c m ch rel _) =>
    if outside c = false ∧ ch ≤ ℓ ∧ rel = false then some (.sent c ch m.qid m.payload) else none
  | some (.ask c q) => if outside c = false then some (.asked c q) else none
  | some (.access h e _ _) =>
    if outside e.ctx = false ∧ e.kind.writes = true ∧ x.ReadableAt outside conf clearance ℓ h then
      some (.wrote e.ctx e.loc e.value)
    else none
  | _ => none

open Classical in
/-- What enters the run from the outside at level `ℓ`, for one event. -/
noncomputable def Execution.inputOf (x : Execution) (outside : Ctx → Bool) (ℓ : Nat) : Option Ev → Option Input
  | some (.recv c m) => if m.label ≤ ℓ then some (.answer c m.qid m.label m.payload) else none
  | some (.access h e _ _) =>
    if outside e.ctx = true ∧ e.kind.writes = true ∧ ¬ x.CellAbove h ℓ then some (.written e.ctx e.loc e.value)
    else none
  | some .crash => some .crash
  | _ => none

/-- The observations at level `ℓ`, in the order of the events. -/
noncomputable def Execution.lowOutputs (x : Execution) (outside conf : Ctx → Bool) (clearance : Ctx → Nat)
    (ℓ : Nat) : List Obs :=
  (List.range x.size).filterMap fun i => x.obsOf outside conf clearance ℓ (x.event i)

/-- The inputs at level `ℓ`, in the order of the events. -/
noncomputable def Execution.lowInputs (x : Execution) (outside : Ctx → Bool) (ℓ : Nat) : List Input :=
  (List.range x.size).filterMap fun i => x.inputOf outside ℓ (x.event i)

/-- Every secret at level `ℓ` is zero: the payload of every answer above `ℓ` and the value of every write of
    an outside party into a cell above `ℓ`. -/
def Execution.SecretsZero (x : Execution) (outside : Ctx → Bool) (ℓ : Nat) : Prop :=
  (∀ i c m, x.event i = some (.recv c m) → ℓ < m.label → m.payload = 0) ∧
  (∀ i h e a d, x.event i = some (.access h e a d) → outside e.ctx = true → e.kind.writes = true →
    x.CellAbove h ℓ → e.value = 0)

/-- The set of executions `E` is noninterferent at level `ℓ`: every execution in it is matched by one in it
    whose secrets at `ℓ` are zero, with the same inputs and the same observations at `ℓ`. -/
def NoninterferentAt (E : Execution → Prop) (outside conf : Ctx → Bool) (clearance : Ctx → Nat) (ℓ : Nat) :
    Prop :=
  ∀ x, E x → ∃ x', E x' ∧ x'.SecretsZero outside ℓ ∧ x'.lowInputs outside ℓ = x.lowInputs outside ℓ ∧
    x'.lowOutputs outside conf clearance ℓ = x.lowOutputs outside conf clearance ℓ

end Gabbro.Core.Axiomatic
