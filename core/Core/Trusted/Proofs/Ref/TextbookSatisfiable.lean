module

public import Core.Trusted.Textbook
public import Core.Trusted.Proofs.Ref.TextbookProofs
public import Core.Trusted.Proofs.Ref.NonEmpty

/-
  The five textbook formulations of `Textbook` hold together on the non-trivial run of `NonEmpty`.
-/

@[expose] public section

namespace Gabbro.Core.Ref

theorem textbook_satisfiable :
    ∃ init steps, steps ≠ [] ∧ SpatiallySafe init steps ∧ TemporallySafe init steps ∧
      NoStaleEffect init steps ∧ CtxEndsClean init steps := by
  rcases refSatisfyingRunNonTrivial with ⟨init, steps, hne, hmem, _, htoctou, hleak, _, _, _, _⟩
  exact ⟨init, steps, hne, memorySafe_spatial init steps hmem,
    memorySafe_temporal init steps hmem, toctouFree_noStale init steps htoctou,
    leakFree_clean init steps hleak⟩

end Gabbro.Core.Ref
