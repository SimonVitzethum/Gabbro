module

public import Core.Trusted.Proofs.Ref.NonEmpty2

/-!
  The outside clearance of A is refutable: granting a cell of label one to an outside party whose
  clearance is zero violates it.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- A state with one secret cell at address 5. -/
def secretCellState : State :=
  { State.empty (fun _ => 0) with
    cells := fun l => if l = 5 then some ⟨1, 0, 0, 1, .data, 0, .live, fun _ => none, false⟩ else none }

theorem OutsideCleared_refutable (hw : Hw) : ∃ decl init run, ¬ OutsideCleared decl hw init run := by
  refine ⟨{ trivialDecl with outside := fun c => decide (c = 1) }, secretCellState,
    [.grant 0 1 { loc := 5, gen := 0, write := true } none 0], ?_⟩
  apply notAllSteps_of_notAt
  intro h
  have hl : Flows 1 0 := ((h rfl).1 (Or.inl rfl)).2.1
  exact absurd hl (by decide)

end Gabbro.Core.Ref
