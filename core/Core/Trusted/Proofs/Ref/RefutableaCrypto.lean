module

public import Core.Trusted.Proofs.Ref.NonEmpty2

/-!
  Cryptographic hygiene is refutable and independent: there is a run that violates exactly it while
  every other guarantee of `RunGuarantees` holds for the same run.
-/

@[expose] public section

namespace Gabbro.Core.Ref

theorem CryptoHygienic_refutable : ∃ init run, ¬ CryptoHygienic init run :=
  refCryptoHygienicViolated

end Gabbro.Core.Ref
