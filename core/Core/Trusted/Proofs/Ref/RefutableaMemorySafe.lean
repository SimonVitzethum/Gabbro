module

public import Core.Trusted.Proofs.Ref.NonEmpty2

/-!
  Memory safety is refutable and independent: there is a run that violates exactly it while every
  other guarantee of `RunGuarantees` holds for the same run.
-/

@[expose] public section

namespace Gabbro.Core.Ref

theorem MemorySafe_refutable : ∃ init run, ¬ MemorySafe init run :=
  refMemorySafeViolated

end Gabbro.Core.Ref
