module

public import Core.Ast.LowLevel.Exec.CodeIn.Syntax

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.CodeIn

open Gabbro.Core.Text

/-- The neutral state of code placement. Code items and execution states are held
    as authority; a placement records the state in which a code item runs. -/
structure CodeInState where
  pc : Nat := 0
  codeItems : List Nat := []
  states : List Nat := []
  placed : List (Nat × Nat) := []
  deriving DecidableEq

/-- The state in which a code item is placed, resolved from the placements. -/
def placedIn (s : CodeInState) (code : Nat) : Option Nat :=
  match s.placed.find? (fun p => p.1 == code) with
  | some p => some p.2
  | none => none

/-- The checker's decision: the code item and the state are held, and the item is
    not already placed. -/
def codeInAdmissible (s : CodeInState) (code state : Nat) : Bool :=
  decide (s.codeItems.contains code = true ∧ s.states.contains state = true ∧
    placedIn s code = none)

theorem codeInAdmissible_iff (s : CodeInState) (code state : Nat) :
    codeInAdmissible s code state = true ↔
      s.codeItems.contains code = true ∧ s.states.contains state = true ∧
        placedIn s code = none := by
  unfold codeInAdmissible
  simp only [decide_eq_true_eq]

end Gabbro.Core.Ast.LowLevel.CodeIn
