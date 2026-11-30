module

public import Core.Trusted.Properties2
public import Core.Trusted.Proofs.Ref.NonEmpty

@[expose] public section

namespace Gabbro.Core.Ref

/-- A barrier is refuted when another member has not arrived yet. -/
theorem barrierComplete_refutable : ∃ init run, ¬ BarrierComplete init run := by
  let step : Step := .barrier 0 4
  let init : State := { State.empty (fun _ => 0) with groupMembers := fun _ => [0, 1] }
  refine ⟨init, [step], ?_⟩
  apply notAllSteps_of_notAt
  intro h
  simp only [barrierCompleteAt] at h
  rcases h with ⟨_, hmem⟩
  have hmem1 : 1 ∈ ([0, 1] : List Nat) := List.Mem.tail 0 (List.Mem.head ([] : List Nat))
  have hne10 : (1 : Nat) ≠ 0 := by intro heq; cases heq
  have hb := hmem 1 hmem1 hne10
  change 1 ∈ ([] : List Nat) at hb
  cases hb

end Gabbro.Core.Ref
