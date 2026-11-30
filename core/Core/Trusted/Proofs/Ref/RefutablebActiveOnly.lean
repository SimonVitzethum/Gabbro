module

public import Core.Trusted.Proofs.Ref.NonEmpty2

@[expose] public section

namespace Gabbro.Core.Ref

/-- The activity rule is refutable: an effect performed while its context is suspended violates it. -/
theorem activeOnly_refutable : ∃ init steps, ¬ ActiveOnly init steps :=
  refActiveOnlyViolated

end Gabbro.Core.Ref
