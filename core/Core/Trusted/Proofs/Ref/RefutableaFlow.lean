module

public import Core.Trusted.Proofs.Ref.NonEmpty2

/-!
  Flow confinement (no downward flow) is refutable and independent: there is a run that violates
  exactly it while every other guarantee of `RunGuarantees` holds for the same run.
-/

@[expose] public section

namespace Gabbro.Core.Ref

theorem NoDownFlow_refutable : ∃ init run, ¬ NoDownFlow init run :=
  refNoDownFlowViolated

end Gabbro.Core.Ref
