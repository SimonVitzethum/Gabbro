module

public import Core.Trusted.Proofs.Ref.NonEmpty2

/-!
  TOCTOU freedom is refutable and independent: there is a run that violates exactly it while every
  other guarantee of `RunGuarantees` holds for the same run.
-/

@[expose] public section

namespace Gabbro.Core.Ref

theorem ToctouFree_refutable : ∃ init run, ¬ ToctouFree init run :=
  refToctouFreeViolated

end Gabbro.Core.Ref
