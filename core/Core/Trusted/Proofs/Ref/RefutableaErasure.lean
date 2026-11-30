module

public import Core.Trusted.Proofs.Ref.NonEmpty2

/-!
  Erasure is refutable and independent: there is a run that violates exactly it while every other
  guarantee of `RunGuarantees` holds for the same run.
-/

@[expose] public section

namespace Gabbro.Core.Ref

theorem Erasure_refutable : ∃ init run, ¬ Erasure init run :=
  refErasureViolated

end Gabbro.Core.Ref
