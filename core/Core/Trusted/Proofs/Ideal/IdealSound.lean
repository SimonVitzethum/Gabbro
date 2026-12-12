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
theorem IStep.inv {M : Impl} {k s o t} (h : IStep M k s o t) :
    (∃ (c : Nat) (ls : List (Option M.Label)), k = some c ∧ o = ls.filter M.shown ∧ IsUnit M c s ls t) ∨
    (∃ l, k = none ∧ o = [l].filter M.shown ∧ M.step s l t ∧ M.actor s l = none) := by
  cases h with
  | unit hu => exact Or.inl ⟨_, _, rfl, rfl, hu⟩
  | env hs ha => exact Or.inr ⟨_, rfl, rfl, hs, ha⟩

/-- Inversion of an ideal run. -/
theorem IRun.inv {M : Impl} {E susp s obs t} (h : IRun M E susp s obs t) :
    ((∀ c ∈ susp, E c) ∧ obs = [] ∧ s = t) ∨
    (∃ (k : Option Nat) (u : M.State) (o os : List (Option M.Label)), obs = o ++ os ∧ IStep M k s o u ∧
      (∀ c, k = some c → c ∉ susp) ∧ IRun M E (susp.filter fun d => !Releases M d o) u os t) ∨
    ∃ (c : Nat) (ls : List (Option M.Label)) (u : M.State) (os : List (Option M.Label)),
      obs = ls.filter M.shown ++ os ∧ c ∉ susp ∧
      IRun M E (c :: susp.filter fun d => !Releases M d (ls.filter M.shown)) u os t := by
  cases h with
  | nil _ hn => exact Or.inl ⟨hn, rfl, rfl⟩
  | cons hs hk rest => exact Or.inr (Or.inl ⟨_, _, _, _, rfl, hs, hk, rest⟩)
  | part _ _ _ hc rest => exact Or.inr (Or.inr ⟨_, _, _, _, rfl, hc, rest⟩)

/-- Every ideal step is a stretch of the implementation with the same shown labels. -/
theorem IStep.sound {M : Impl} {k s o t} (h : IStep M k s o t) :
    ∃ ls, Path M (fun _ _ => True) s ls t ∧ ls.filter M.shown = o := by
  cases h with
  | unit hu =>
      obtain ⟨hp, _, _, _⟩ := hu
      exact ⟨_, Path.mono (fun _ _ _ => trivial) hp, rfl⟩
  | env hs _ => exact ⟨_, .cons hs trivial (.nil _), rfl⟩

/-- Every ideal run is a run of the implementation with the same shown labels. -/
theorem IRun.sound {M : Impl} {E : Nat → Prop} : ∀ {susp s obs t}, IRun M E susp s obs t →
    ∃ ls, Path M (fun _ _ => True) s ls t ∧ ls.filter M.shown = obs
  | _, _, _, _, .nil s _ => ⟨[], .nil s, rfl⟩
  | _, _, _, _, .cons hs _ rest => by
      obtain ⟨ls, hp, ho⟩ := hs.sound
      obtain ⟨ms, hq, hos⟩ := IRun.sound rest
      refine ⟨ls ++ ms, Path.append hp hq, ?_⟩
      rw [List.filter_append, ho, hos]
  | _, _, _, _, .part hp _ _ _ rest => by
      obtain ⟨ms, hq, hos⟩ := IRun.sound rest
      refine ⟨_ ++ ms, Path.append (Path.mono (fun _ _ _ => trivial) hp) hq, ?_⟩
      rw [List.filter_append, hos]

/-- Every label of a path is the label of a step. -/
theorem Path.step_of_mem {M : Impl} {P : M.State → Option M.Label → Prop} :
    ∀ {s ls t l}, Path M P s ls t → l ∈ ls → ∃ a b, M.step a l b
  | _, _, _, _, .nil _, hm => absurd hm List.not_mem_nil
  | _, _, _, _, .cons hs _ rest, hm => by
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨_, _, hs⟩
      · exact Path.step_of_mem rest hm

/-- Where no step forces a context out or ends every context and the run may leave none suspended, no ideal
    run suspends one: every ideal run from no suspended context takes whole units. -/
theorem IRun.susp_nil {M : Impl} {E : Nat → Prop} (hE : ∀ c, ¬ E c)
    (hr : ∀ a l b, M.step a l b → M.forces l = none ∧ M.endsAll l = false) :
    ∀ {susp s obs t}, IRun M E susp s obs t → susp = []
  | _, _, _, _, .nil _ hn => List.eq_nil_iff_forall_not_mem.mpr fun c hc => hE c (hn c hc)
  | susp, _, _, _, .cons (o := o) hs _ rest => by
      have ih := IRun.susp_nil hE hr rest
      have hkeep : susp.filter (fun d => !Releases M d o) = susp := by
        apply List.filter_eq_self.mpr
        intro d _
        have hno : Releases M d o = false := by
          apply List.any_eq_false.mpr
          intro l hl
          obtain ⟨ls, hp, ho⟩ := hs.sound
          rw [← ho] at hl
          obtain ⟨a, b, hst⟩ := Path.step_of_mem hp (List.mem_filter.mp hl).1
          obtain ⟨hf, he⟩ := hr a l b hst
          intro h
          rw [hf, he] at h
          cases h
        rw [hno]
        rfl
      rw [hkeep] at ih
      exact ih
  | _, _, _, _, .part _ _ _ _ rest => by
      have ih := IRun.susp_nil hE hr rest
      exact absurd ih (List.cons_ne_nil _ _)

/-- Moving invisible error steps keeps the visible steps. -/
theorem Hoist.visible {M : Impl} {a b : List (Option M.Label)} (h : Hoist M a b) :
    a.filter M.visible = b.filter M.visible := by
  induction h with
  | refl => rfl
  | swap _ hv _ _ _ => simp only [List.filter_append, List.filter_cons, hv, Bool.false_eq_true, ↓reduceIte]
  | late _ hv _ _ _ => simp only [List.filter_append, List.filter_cons, hv, Bool.false_eq_true, ↓reduceIte]
  | probe _ hv _ _ _ => simp only [List.filter_append, List.filter_cons, hv, Bool.false_eq_true, ↓reduceIte]
  | probe' _ hv _ _ _ => simp only [List.filter_append, List.filter_cons, hv, Bool.false_eq_true, ↓reduceIte]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

end Gabbro.Core.IdealRun
