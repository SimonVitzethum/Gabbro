module

public import Core.Trusted.Platform.S.Taint

/-
  A crash and a warm restart of S leave the memory shape no answer, as on A and B.
-/

@[expose] public section

namespace Gabbro.Core.S

theorem step0_restart_shapeAns (img : SImage) (τ : Taint) (s : SState) :
    (Taint.step0 img τ (s, .crash)).shapeAns = [] ∧ (Taint.step0 img τ (s, .crashWarm)).shapeAns = [] :=
  ⟨rfl, rfl⟩

end Gabbro.Core.S
