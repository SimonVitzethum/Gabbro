module

public import Core.Trusted.Proofs.Ref.NonEmpty2

@[expose] public section

namespace Gabbro.Core.Ref

/-- Crash consistency is refutable: crashing with memory different from its durable image
    violates it. -/
theorem crashConsistent_refutable : ∃ init steps, ¬ CrashConsistent init steps :=
  refCrashConsistentViolated

end Gabbro.Core.Ref
