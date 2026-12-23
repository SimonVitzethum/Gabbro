module

public import Core.Trusted.Proofs.Ideal.Move.RunA

/-
  A run of A is a run of A under every clock (`path_any`), since the clock of the hardware is one.
-/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref Gabbro.Core.IdealRun

variable {code : Code} {decl : Decl} {hw : Hw}

theorem path_map {M : Impl} {step' : M.State → Option M.Label → M.State → Prop}
    (h : ∀ s l t, M.step s l t → step' s l t) {s t : M.State} {tr : List (M.State × Option M.Label)}
    (hp : Path M s tr t) : Path { M with step := step' } s tr t := by
  induction hp with
  | nil s => apply Path.nil
  | cons h1 _ ih =>
      refine Path.cons ?_ ih
      exact h _ _ _ h1

/-- A run of A is one under every clock. -/
theorem path_any {u v : CSys} {tr : List (CSys × Option (CEv × Bool))} (hp : Path (implOf code decl hw) u tr v) :
    Path (implAny code decl hw) u tr v :=
  path_map (M := implOf code decl hw) (step' := (implAny code decl hw).step) (fun s l t h1 => by
    obtain ⟨e, hs, he⟩ := h1
    exact ⟨e, hw.clock, hs, he⟩) hp

end Gabbro.Core.Goal
