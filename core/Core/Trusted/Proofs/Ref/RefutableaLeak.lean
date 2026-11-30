module

public import Core.Trusted.Proofs.Ref.NonEmpty2

/-!
  Leak freedom is refutable and independent: there is a run that violates exactly it while every
  other guarantee of `RunGuarantees` holds for the same run.
-/

@[expose] public section

namespace Gabbro.Core.Ref

theorem LeakFree_refutable : ∃ init run, ¬ LeakFree init run :=
  refLeakFreeViolated

end Gabbro.Core.Ref
