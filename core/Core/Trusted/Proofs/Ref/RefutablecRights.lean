module

public import Core.Trusted.Properties2
public import Core.Trusted.Proofs.Ref.NonEmpty

@[expose] public section

namespace Gabbro.Core.Ref

/-- Rights shrinking is refuted by granting more rights than the old handle holds. -/
theorem rightsOnlyShrink_refutable : ∃ init run, ¬ RightsOnlyShrink init run := by
  let cap : Cap := { loc := 1, gen := 0, write := true, rights := 0 }
  let step : Step := .protect 0 cap 5
  let init : State := { State.empty (fun _ => 0) with held := fun c => if c = 0 then [cap] else [] }
  refine ⟨init, [step], ?_⟩
  apply notAllSteps_of_notAt
  intro h
  simp only [rightsOnlyShrinkAt] at h
  rcases h with ⟨old, hold, hloc, hgen, hr⟩
  change old ∈ [cap] at hold
  have hold' : old = cap := List.eq_of_mem_singleton hold
  rw [hold'] at hr
  change Nat.land 5 0 = 5 at hr
  cases hr

end Gabbro.Core.Ref
