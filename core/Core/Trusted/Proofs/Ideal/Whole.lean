module

public import Core.Trusted.Ideal
import Mathlib.Data.List.Induction

/-
  What `WholeUnits` gives: a run with whole units is, up to exchanging neighbours of different contexts that touch no
  common word, a run in which every unit stands in one piece (`whole_contiguous`). Any number of contexts may alternate
  with a unit any number of times. The proof reads a run newest step first.
-/

@[expose] public section

namespace Gabbro.Core.IdealRun

variable {M : Impl}

/-- The step is of context `c`, or completes an earlier step of `c`. -/
def Mine (M : Impl) (c : Nat) (x : M.State × Option M.Label) : Prop :=
  M.actor x.2 = some c ∨ M.completes x.2 = some c

/-- The step closes a unit of `c`: a visible step of `c`, or one that ends `c`. -/
def Closes (M : Impl) (c : Nat) (x : M.State × Option M.Label) : Prop :=
  M.actor x.2 = some c ∧ M.visible x.2 = true ∨ M.ends x.2 c = true

/-- The two steps touch no common word. -/
def Apart (M : Impl) (x y : M.State × Option M.Label) : Prop :=
  ∀ a, M.touches x.1 x.2 a = true → M.touches y.1 y.2 a = true → False

/-- A step that ends contexts is visible or the environment's, and only the environment completes a step. -/
structure Tame (M : Impl) : Prop where
  ends : ∀ l c, M.ends l c = true → M.actor l = none ∨ M.visible l = true
  completes : ∀ l c, M.completes l = some c → M.actor l = none

/-- Back to the last step closing a unit of `c`, every step of somebody else touches no word that `e` touches. -/
def Clear (M : Impl) (c : Nat) (e : M.State × Option M.Label) : List (M.State × Option M.Label) → Prop
  | [] => True
  | x :: r => Closes M c x ∨ (Mine M c x ∨ Apart M e x) ∧ Clear M c e r

/-- Every hidden step is clear of the steps before it. -/
def AllClear (M : Impl) : List (M.State × Option M.Label) → Prop
  | [] => True
  | x :: r => (∀ c, M.actor x.2 = some c → M.visible x.2 = false → Clear M c x r) ∧ AllClear M r

/-- `c` made no step since it last ended. -/
def Fresh (M : Impl) (c : Nat) : List (M.State × Option M.Label) → Prop
  | [] => True
  | x :: r => M.ends x.2 c = true ∨ ¬ Mine M c x ∧ Fresh M c r

/-- Every unit stands in one piece (newest step first): a hidden step of `c` comes directly after a step of `c`, unless
    it is the first one of `c`. -/
def Contiguous (M : Impl) : List (M.State × Option M.Label) → Prop
  | [] => True
  | x :: r => (∀ c, M.actor x.2 = some c → M.visible x.2 = false →
      (∃ y t, r = y :: t ∧ Mine M c y) ∨ Fresh M c r) ∧ Contiguous M r

/-- `Swaps M a b` (newest step first): `b` is `a` after exchanges of neighbours of different contexts that touch no
    common word, the newer one a hidden step of a context that the older one does not end and that made a
    step before. -/
inductive Swaps (M : Impl) : List (M.State × Option M.Label) → List (M.State × Option M.Label) → Prop
  | refl (a) : Swaps M a a
  | swap (p) (x y) (q) : (∀ c, Mine M c x → ¬ Mine M c y) → Apart M x y →
      (∃ c, M.actor x.2 = some c ∧ M.visible x.2 = false ∧ M.ends y.2 c = false ∧ ¬ Fresh M c q) →
      Swaps M (p ++ x :: y :: q) (p ++ y :: x :: q)
  | trans {a b c} : Swaps M a b → Swaps M b c → Swaps M a c

theorem Swaps.cons (z : M.State × Option M.Label) {a b : List (M.State × Option M.Label)} (h : Swaps M a b) :
    Swaps M (z :: a) (z :: b) := by
  induction h with
  | refl a => exact .refl _
  | swap p x y q hm ha hc => exact .swap (z :: p) x y q hm ha hc
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Exchanging neighbours keeps the steps of every context in their order. -/
theorem Swaps.course (c : Nat) {a b : List (M.State × Option M.Label)} (h : Swaps M a b) :
    a.filter (fun x => M.actor x.2 == some c) = b.filter (fun x => M.actor x.2 == some c) := by
  induction h with
  | refl a => rfl
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | swap p x y q hm _ _ =>
      rw [List.filter_append, List.filter_append]
      congr 1
      generalize hp : (fun x : M.State × Option M.Label => M.actor x.2 == some c) = f
      have hf : ∀ z, f z = true → Mine M c z := fun z hz => by
        rw [← hp] at hz
        exact Or.inl (eq_of_beq hz)
      by_cases hx : f x = true
      · have hy : ¬ f y = true := fun hy => hm c (hf x hx) (hf y hy)
        rw [List.filter_cons_of_pos hx, List.filter_cons_of_neg hy, List.filter_cons_of_neg hy,
          List.filter_cons_of_pos hx]
      · by_cases hy : f y = true
        · rw [List.filter_cons_of_neg hx, List.filter_cons_of_pos hy, List.filter_cons_of_pos hy,
            List.filter_cons_of_neg hx]
        · rw [List.filter_cons_of_neg hx, List.filter_cons_of_neg hy, List.filter_cons_of_neg hy,
            List.filter_cons_of_neg hx]

/-- Exchanging neighbours keeps the visible steps in their order. -/
theorem Swaps.shown {a b : List (M.State × Option M.Label)} (h : Swaps M a b) :
    a.filter (fun x => M.visible x.2) = b.filter (fun x => M.visible x.2) := by
  induction h with
  | refl a => rfl
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | swap p x y q _ _ hc =>
      obtain ⟨c, -, hv, -⟩ := hc
      rw [List.filter_append, List.filter_append]
      congr 1
      generalize hp : (fun x : M.State × Option M.Label => M.visible x.2) = f
      have hx : ¬ f x = true := by rw [← hp]; exact fun h1 => Bool.false_ne_true (hv.symm.trans h1)
      by_cases hy : f y = true
      · rw [List.filter_cons_of_neg hx, List.filter_cons_of_pos hy, List.filter_cons_of_pos hy,
          List.filter_cons_of_neg hx]
      · rw [List.filter_cons_of_neg hx, List.filter_cons_of_neg hy, List.filter_cons_of_neg hy,
          List.filter_cons_of_neg hx]

/-- An exchange makes no step and loses none. -/
theorem Swaps.mem {a b : List (M.State × Option M.Label)} (h : Swaps M a b) (x) : x ∈ b → x ∈ a := by
  induction h with
  | refl a => exact id
  | trans _ _ ih₁ ih₂ => exact fun h => ih₁ (ih₂ h)
  | swap p x y q _ _ _ => exact fun h => (List.Perm.append_left p (List.Perm.swap x y q)).mem_iff.mp h

theorem Mine.unique (h : Tame M) {c d : Nat} {x : M.State × Option M.Label} (hc : Mine M c x) (hd : Mine M d x) :
    c = d := by
  rcases hc with hc | hc <;> rcases hd with hd | hd
  · exact Option.some.inj (hc.symm.trans hd)
  · cases hc.symm.trans (h.completes _ _ hd)
  · cases hd.symm.trans (h.completes _ _ hc)
  · exact Option.some.inj (hc.symm.trans hd)

/-- A hidden step of a context closes no unit. -/
theorem not_closes (h : Tame M) {c d : Nat} {e : M.State × Option M.Label} (ha : M.actor e.2 = some c)
    (hv : M.visible e.2 = false) : ¬ Closes M d e := by
  rintro (⟨-, h1⟩ | h1)
  · cases hv.symm.trans h1
  · rcases h.ends _ _ h1 with h2 | h2
    · cases ha.symm.trans h2
    · cases hv.symm.trans h2

/-- A hidden step of `c`, clear of the steps before it, moves back behind the last step of `c`. -/
theorem place (h : Tame M) {c : Nat} {e : M.State × Option M.Label} (ha : M.actor e.2 = some c)
    (hv : M.visible e.2 = false) : ∀ r, ¬ Fresh M c r → Clear M c e r → Contiguous M r →
    ∃ r', Swaps M (e :: r) r' ∧ Contiguous M r' ∧ (∀ d f, Clear M d f (e :: r) → Clear M d f r') ∧
      (∀ d, d ≠ c → Fresh M d r → Fresh M d r') ∧
      (∀ y t, r = y :: t → Mine M c y ∨ ∃ t', r' = y :: t')
  | [], hf, _, _ => absurd True.intro hf
  | x :: t, hf, hcl, hco => by
      have he : Mine M c e := Or.inl ha
      have hends : ¬ M.ends x.2 c = true := fun h1 => hf (Or.inl h1)
      by_cases hx : Mine M c x
      · refine ⟨e :: x :: t, .refl _, ⟨fun d hd _ => Or.inl ⟨x, t, rfl, ?_⟩, hco⟩, fun _ _ h1 => h1, ?_, ?_⟩
        · cases ha.symm.trans hd; exact hx
        · exact fun d hd h1 => Or.inr ⟨fun h2 => hd (Mine.unique h h2 he), h1⟩
        · intro y t' ht; cases ht; exact Or.inl hx
      · have hft : ¬ Fresh M c t := fun h1 => hf (Or.inr ⟨hx, h1⟩)
        have hcl' : Apart M e x ∧ Clear M c e t := by
          rcases hcl with (⟨h1, -⟩ | h1) | ⟨h1 | h1, h2⟩
          · exact absurd (Or.inl h1) hx
          · exact absurd h1 hends
          · exact absurd h1 hx
          · exact ⟨h1, h2⟩
        obtain ⟨t', hs, hct, hclt, hfr, hhd⟩ := place h ha hv t hft hcl'.2 hco.2
        have hswap : Swaps M (e :: x :: t) (x :: e :: t) := .swap [] e x t
          (fun d h1 h2 => hx (Mine.unique h h1 he ▸ h2)) hcl'.1
          ⟨c, ha, hv, Bool.eq_false_iff.mpr hends, hft⟩
        refine ⟨x :: t', hswap.trans (hs.cons x), ⟨?_, hct⟩, ?_, ?_, ?_⟩
        · intro d hd hdv
          have hdc : d ≠ c := fun h1 => hx (Or.inl (h1 ▸ hd))
          rcases hco.1 d hd hdv with ⟨y, t0, ht, hy⟩ | h1
          · rcases hhd y t0 ht with h2 | ⟨t1, h2⟩
            · exact absurd (Mine.unique h hy h2) hdc
            · exact Or.inl ⟨y, t1, h2, hy⟩
          · exact Or.inr (hfr d hdc h1)
        · intro d f h1
          rcases h1 with h1 | ⟨h1, h2 | ⟨h2, h3⟩⟩
          · exact absurd h1 (not_closes h ha hv)
          · exact Or.inl h2
          · exact Or.inr ⟨h2, hclt d f (Or.inr ⟨h1, h3⟩)⟩
        · rintro d hd (h1 | ⟨h1, h2⟩)
          · exact Or.inl h1
          · exact Or.inr ⟨h1, hfr d hd h2⟩
        · intro y t0 ht; cases ht; exact Or.inr ⟨t', rfl⟩

/-- A run whose hidden steps are clear is, up to exchanges, one with every unit in one piece. -/
theorem allClear_contiguous (h : Tame M) : ∀ r, AllClear M r →
    ∃ r', Swaps M r r' ∧ Contiguous M r' ∧ ∀ d f, Clear M d f r → Clear M d f r'
  | [], _ => ⟨[], .refl _, True.intro, fun _ _ h1 => h1⟩
  | x :: r, hr => by
      obtain ⟨r', hs, hc, hcl⟩ := allClear_contiguous h r hr.2
      have hcons : ∀ d f, Clear M d f (x :: r) → Clear M d f (x :: r') := by
        rintro d f (h1 | ⟨h1, h2⟩)
        · exact Or.inl h1
        · exact Or.inr ⟨h1, hcl d f h2⟩
      by_cases hx : ∃ c, M.actor x.2 = some c ∧ M.visible x.2 = false ∧ ¬ Fresh M c r'
      · obtain ⟨c, ha, hv, hf⟩ := hx
        obtain ⟨q, hq, hcq, hclq, -⟩ := place h ha hv r' hf (hcl c x (hr.1 c ha hv)) hc
        exact ⟨q, (hs.cons x).trans hq, hcq, fun d f h1 => hclq d f (hcons d f h1)⟩
      · refine ⟨x :: r', hs.cons x, ⟨fun c ha hv => Or.inr ?_, hc⟩, hcons⟩
        exact Classical.not_not.mp fun hf => hx ⟨c, ha, hv, hf⟩

/-- Whole units leave every hidden step clear of the steps before it. -/
theorem clear_of_whole {c : Nat} {e : M.State × Option M.Label} (pre : List (M.State × Option M.Label)) :
    (∀ (j a : Nat) (y : M.State × Option M.Label), pre[j]? = some y → ¬ Mine M c y → M.touches e.1 e.2 a = true →
      M.touches y.1 y.2 a = true → ∃ k z, pre[k]? = some z ∧ j < k ∧ Closes M c z) →
    Clear M c e pre.reverse := by
  induction pre using List.reverseRecOn with
  | nil => exact fun _ => True.intro
  | append_singleton p y ih =>
      intro hp
      rw [List.reverse_append]
      change Closes M c y ∨ (Mine M c y ∨ Apart M e y) ∧ Clear M c e p.reverse
      by_cases hy : Closes M c y
      · exact Or.inl hy
      · have hlast : (p ++ [y])[p.length]? = some y := List.getElem?_concat_length
        have hlt : ∀ k z, (p ++ [y])[k]? = some z → k ≤ p.length := by
          intro k z hk
          have := (List.getElem?_eq_some_iff.mp hk).1
          rw [List.length_append, List.length_singleton] at this
          omega
        refine Or.inr ⟨?_, ih ?_⟩
        · by_cases hm : Mine M c y
          · exact Or.inl hm
          · refine Or.inr fun a h1 h2 => ?_
            obtain ⟨k, z, hk, hjk, -⟩ := hp p.length a y hlast hm h1 h2
            have := hlt k z hk
            omega
        · intro j a z hj hm h1 h2
          have hjl : j < p.length := (List.getElem?_eq_some_iff.mp hj).1
          obtain ⟨k, w, hk, hjk, hw⟩ := hp j a z (by rw [List.getElem?_append_left hjl]; exact hj) hm h1 h2
          have hkl := hlt k w hk
          rcases Nat.lt_or_eq_of_le hkl with h3 | h3
          · exact ⟨k, w, by rw [List.getElem?_append_left h3] at hk; exact hk, hjk, hw⟩
          · rw [h3, hlast] at hk
            cases hk
            exact absurd hw hy

/-- A beginning of a run with whole units has whole units. -/
theorem WholeUnits.prefix {p q : List (M.State × Option M.Label)} (h : WholeUnits M (p ++ q)) : WholeUnits M p := by
  intro c i j a x y hi hj h1 h2 h3 h4 h5 h6
  have hil : i < p.length := (List.getElem?_eq_some_iff.mp hi).1
  have hjl : j < p.length := (List.getElem?_eq_some_iff.mp hj).1
  obtain ⟨k, z, hk, hb, hz⟩ := h c i j a x y (by rw [List.getElem?_append_left hil]; exact hi)
    (by rw [List.getElem?_append_left hjl]; exact hj) h1 h2 h3 h4 h5 h6
  have hkl : k < p.length := by omega
  exact ⟨k, z, by rw [List.getElem?_append_left hkl] at hk; exact hk, hb, hz⟩

theorem allClear_of_whole (tr : List (M.State × Option M.Label)) (h : WholeUnits M tr) : AllClear M tr.reverse := by
  induction tr using List.reverseRecOn with
  | nil => exact True.intro
  | append_singleton p x ih =>
      rw [List.reverse_append]
      refine ⟨fun c ha hv => clear_of_whole p fun j a y hj hm h1 h2 => ?_, ih h.prefix⟩
      have hjl : j < p.length := (List.getElem?_eq_some_iff.mp hj).1
      obtain ⟨k, z, hk, hb, hz⟩ := h c p.length j a x y List.getElem?_concat_length
        (by rw [List.getElem?_append_left hjl]; exact hj) ha hv (fun h3 => hm (Or.inl h3)) (fun h3 => hm (Or.inr h3))
        h1 h2
      have hkl : k < p.length := by omega
      exact ⟨k, z, by rw [List.getElem?_append_left hkl] at hk; exact hk, by omega, hz⟩

/-- A run with whole units is the ideal one up to exchanging neighbours of different contexts that touch no common word:
    in `r` (newest step first) every unit stands in one piece, and every context makes its steps in the run's order
    (`Swaps.course`). -/
theorem whole_contiguous (h : Tame M) {tr : List (M.State × Option M.Label)} (hw : WholeUnits M tr) :
    ∃ r, Swaps M tr.reverse r ∧ Contiguous M r := by
  obtain ⟨r, hs, hc, -⟩ := allClear_contiguous h tr.reverse (allClear_of_whole tr hw)
  exact ⟨r, hs, hc⟩

/-- A run whose hidden steps touch no word has whole units, in whatever order the contexts alternate. -/
theorem whole_of_untouching {tr : List (M.State × Option M.Label)}
    (h : ∀ x ∈ tr, ∀ c, M.actor x.2 = some c → M.visible x.2 = false → ∀ a, M.touches x.1 x.2 a = false) :
    WholeUnits M tr := by
  intro c i j a x y hi _ h1 h2 _ _ h3 _
  rw [h x (List.mem_of_getElem? hi) c h1 h2 a] at h3
  cases h3

/-- Two steps on one word, a hidden one of `c` and one of somebody else, with no closing step of `c` between them, are
    refused wherever they stand. -/
theorem not_whole {tr : List (M.State × Option M.Label)} {c i j a : Nat} {x y : M.State × Option M.Label}
    (hi : tr[i]? = some x) (hj : tr[j]? = some y) (ha : M.actor x.2 = some c) (hv : M.visible x.2 = false)
    (hy : ¬ Mine M c y) (h1 : M.touches x.1 x.2 a = true) (h2 : M.touches y.1 y.2 a = true)
    (hk : ∀ k z, tr[k]? = some z → (i < k ∧ k < j ∨ j < k ∧ k < i) → ¬ Closes M c z) : ¬ WholeUnits M tr := by
  intro h
  obtain ⟨k, z, hz, hb, hc⟩ := h c i j a x y hi hj ha hv (fun h3 => hy (Or.inl h3)) (fun h3 => hy (Or.inr h3)) h1 h2
  exact hk k z hz hb hc

end Gabbro.Core.IdealRun
