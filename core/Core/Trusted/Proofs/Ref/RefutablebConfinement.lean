module

public import Core.Trusted.Proofs.Ref.NonEmpty

@[expose] public section

namespace Gabbro.Core.Ref

/-- Confinement is refutable: granting a handle the granting context cannot use violates it. -/
theorem confinement_refutable : ∃ init steps, ¬ Confinement init steps :=
  refConfinementViolated

end Gabbro.Core.Ref
