module

public import Core.Trusted.Proofs.Ref.NonEmpty2

@[expose] public section

namespace Gabbro.Core.Ref

/-- Lock discipline is refutable: acquiring a lock below a rank the context already holds violates it. -/
theorem lockDiscipline_refutable : ∃ init steps, ¬ LockDiscipline init steps :=
  refLockDisciplineViolated

end Gabbro.Core.Ref
