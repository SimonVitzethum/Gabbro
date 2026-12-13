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
  rcases refSatisfyingRunNonTrivial with ⟨_, dom, dur, steps, hne, _, _, _, _, _, _, hmem, _, htoctou, hleak, _⟩
  exact ⟨State.empty dom dur, steps, hne, memorySafe_spatial (State.empty dom dur) steps hmem,
    memorySafe_temporal (State.empty dom dur) steps hmem,
    toctouFree_noStale (State.empty dom dur) steps htoctou,
    leakFree_clean (State.empty dom dur) steps hleak⟩

end Gabbro.Core.Ref
