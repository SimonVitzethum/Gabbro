module

public import Core.Trusted.Proofs.Ref.NonEmpty2

@[expose] public section

namespace Gabbro.Core.Ref

/-- Answer provenance is refutable: receiving a message for a question never asked violates it. -/
theorem askProvenance_refutable : ∃ init steps, ¬ AskProvenance init steps :=
  refAskProvenanceViolated

end Gabbro.Core.Ref
