module

public import Core.Trusted.Ideal

/-
  The ideal run adds no behaviour: every ideal run is a run of the implementation that shows the same visible
  labels.
-/

@[expose] public section

namespace Gabbro.Core.IdealRun

/-- A path for a stronger step condition is a path for a weaker one. -/
theorem Path.mono {M : Impl} {P Q : M.State → Option M.Label → Prop} (hPQ : ∀ s l, P s l → Q s l) :
    ∀ {s ls t}, Path M P s ls t → Path M Q s ls t
  | _, _, _, .nil s => .nil s
  | _, _, _, .cons hs hp rest => .cons hs (hPQ _ _ hp) (Path.mono hPQ rest)

/-- Two paths in a row are one path. -/
theorem Path.append {M : Impl} {P : M.State → Option M.Label → Prop} :
    ∀ {s u t ls ms}, Path M P s ls u → Path M P u ms t → Path M P s (ls ++ ms) t
  | _, _, _, _, _, .nil _, h => h
  | _, _, _, _, _, .cons hs hp rest, h => .cons hs hp (Path.append rest h)

/-- Inversion of a path. -/
theorem Path.inv {M : Impl} {P : M.State → Option M.Label → Prop} {s ls t} (h : Path M P s ls t) :
    (ls = [] ∧ s = t) ∨ ∃ l u ms, ls = l :: ms ∧ M.step s l u ∧ P s l ∧ Path M P u ms t := by
  cases h with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons hs hp rest => exact Or.inr ⟨_, _, _, rfl, hs, hp, rest⟩

/-- Inversion of an ideal step. -/
theorem IStep.inv {M : Impl} {s o t} (h : IStep M s o t) :
    (∃ c ls, o = ls.filter M.shown ∧ IsUnit M c s ls t) ∨
    (∃ l, o = [l].filter M.shown ∧ M.step s l t ∧ M.actor s l = none) ∨
    ∃ c ls u l, o = (ls ++ [l]).filter M.shown ∧ M.step u l t ∧ M.forces u l = some c := by
  cases h with
  | unit hu => exact Or.inl ⟨_, _, rfl, hu⟩
  | env hs ha => exact Or.inr (Or.inl ⟨_, rfl, hs, ha⟩)
  | cut _ _ hs _ hf => exact Or.inr (Or.inr ⟨_, _, _, _, rfl, hs, hf⟩)

/-- Inversion of an ideal run. -/
theorem IRun.inv {M : Impl} {s obs t} (h : IRun M s obs t) :
    (obs = [] ∧ s = t) ∨ ∃ u o os, obs = o ++ os ∧ IStep M s o u ∧ IRun M u os t := by
  cases h with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons hs rest => exact Or.inr ⟨_, _, _, rfl, hs, rest⟩

/-- Every ideal step is a stretch of the implementation with the same shown labels. -/
theorem IStep.sound {M : Impl} {s o t} (h : IStep M s o t) :
    ∃ ls, Path M (fun _ _ => True) s ls t ∧ ls.filter M.shown = o := by
  cases h with
  | unit hu =>
      obtain ⟨hp, _, _, _⟩ := hu
      exact ⟨_, Path.mono (fun _ _ _ => trivial) hp, rfl⟩
  | env hs _ => exact ⟨_, .cons hs trivial (.nil _), rfl⟩
  | cut hp _ hs _ _ => exact ⟨_, Path.append (Path.mono (fun _ _ _ => trivial) hp) (.cons hs trivial (.nil _)), rfl⟩

/-- Every ideal run is a run of the implementation with the same shown labels. -/
theorem IRun.sound {M : Impl} : ∀ {s obs t}, IRun M s obs t →
    ∃ ls, Path M (fun _ _ => True) s ls t ∧ ls.filter M.shown = obs
  | _, _, _, .nil s => ⟨[], .nil s, rfl⟩
  | _, _, _, .cons hs rest => by
      obtain ⟨ls, hp, ho⟩ := hs.sound
      obtain ⟨ms, hq, hos⟩ := IRun.sound rest
      refine ⟨ls ++ ms, Path.append hp hq, ?_⟩
      rw [List.filter_append, ho, hos]

/-- Moving invisible error steps keeps the visible steps. -/
theorem Hoist.visible {M : Impl} {a b : List (Option M.Label)} (h : Hoist M a b) :
    a.filter M.visible = b.filter M.visible := by
  induction h with
  | refl => rfl
  | swap _ hv => simp only [List.filter_append, List.filter_cons, hv, Bool.false_eq_true, ↓reduceIte]
  | probe _ hv _ _ => simp only [List.filter_append, List.filter_cons, hv, Bool.false_eq_true, ↓reduceIte]
  | probe' _ hv _ _ => simp only [List.filter_append, List.filter_cons, hv, Bool.false_eq_true, ↓reduceIte]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

end Gabbro.Core.IdealRun
