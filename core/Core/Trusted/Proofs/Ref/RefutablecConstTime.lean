module

public import Core.Trusted.Properties2
public import Core.Trusted.Proofs.Ref.NonEmpty

@[expose] public section

namespace Gabbro.Core.Ref

/-- Every constant duration is refuted by a comparison step with a different duration. -/
theorem constTime_refutable (d : Nat) : ∃ init run, ¬ ConstTime d init run := by
  let step : Step := .ctEq 0 1 2 (d + 1)
  let init : State := State.empty (fun _ => 0)
  refine ⟨init, [step], ?_⟩
  apply notAllSteps_of_notAt
  intro h
  simp only [ctEqDurAt] at h
  omega

end Gabbro.Core.Ref
