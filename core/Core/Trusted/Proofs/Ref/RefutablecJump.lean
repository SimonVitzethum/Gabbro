module

public import Core.Trusted.Properties2
public import Core.Trusted.Proofs.Ref.NonEmpty

@[expose] public section

namespace Gabbro.Core.Ref

/-- A jump is refuted by a target that was never declared. -/
theorem jumpDeclared_refutable : ∃ init run, ¬ JumpDeclared init run := by
  let step : Step := .jump 0 7
  let init : State := State.empty (fun _ => 0)
  refine ⟨init, [step], ?_⟩
  apply notAllSteps_of_notAt
  intro h
  simp only [jumpDeclaredAt] at h
  change 7 ∈ ([] : List Nat) at h
  cases h

end Gabbro.Core.Ref
