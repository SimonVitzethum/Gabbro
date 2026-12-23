module

public import Core.Trusted.Proofs.Ideal.Whole
public import Mathlib.Data.List.Forall2

/-
  The rearranged sequence is a run. A machine whose hidden steps can be moved back past a step of somebody else that
  touches no common word (`Movable`) has, for every run with whole units, a run whose units stand in one piece, with
  the same visible steps in the same order, the same steps of every context in their order, and an end state that is
  alike. What "the same step" and "alike" leave out is the instance's to say.
-/

@[expose] public section

namespace Gabbro.Core.IdealRun

variable {M : Impl}

/-- What the machine needs for its runs to be rearranged: states that are `like` each other make the `same` steps, and
    a hidden step moves back past a neighbour that touches no common word. `live s c`: context `c` runs in `s`. -/
structure Movable (M : Impl) (like : M.State → M.State → Prop)
    (same : M.State × Option M.Label → M.State × Option M.Label → Prop) (ok : M.State × Option M.Label → Prop)
    (live : M.State → Nat → Prop) : Prop where
  likeRefl : ∀ s, like s s
  likeTrans : ∀ {a b c}, like a b → like b c → like a c
  sameRefl : ∀ x, same x x
  sameTrans : ∀ {a b c}, same a b → same b c → same a c
  sameOk : ∀ {x y}, same x y → ok x → ok y
  actor : ∀ {x y}, same x y → M.actor x.2 = M.actor y.2
  visible : ∀ {x y}, same x y → M.visible x.2 = M.visible y.2
  completes : ∀ {x y}, same x y → M.completes x.2 = M.completes y.2
  ends : ∀ {x y}, same x y → ∀ c, M.ends x.2 c = M.ends y.2 c
  touches : ∀ {x y}, same x y → ∀ a, M.touches x.1 x.2 a = M.touches y.1 y.2 a
  lives : ∀ {s l t c}, M.step s l t → ok (s, l) → M.ends l c = false → (Mine M c (s, l) ∨ live s c) → live t c
  follow : ∀ {s s' l t}, like s s' → ok (s, l) → M.step s l t →
    ∃ l' t', M.step s' l' t' ∧ like t t' ∧ same (s, l) (s', l')
  back : ∀ {u x v e w c}, M.step u x v → M.step v e w → ok (u, x) → ok (v, e) → M.actor e = some c →
    M.visible e = false → ¬ Mine M c (u, x) → M.ends x c = false → Apart M (v, e) (u, x) → live u c →
    ∃ e' v' x' w', M.step u e' v' ∧ M.step v' x' w' ∧ like w w' ∧ same (v, e) (u, e') ∧ same (u, x) (v', x')

/-- `Along s r r₀ t`: the run `r₀` (newest step first) leads from `s` to `t`, and its steps are those `r` lists. -/
inductive Along (M : Impl) (same : M.State × Option M.Label → M.State × Option M.Label → Prop) (s : M.State) :
    List (M.State × Option M.Label) → List (M.State × Option M.Label) → M.State → Prop
  | nil : Along M same s [] [] s
  | cons {r r₀ v l t x} : Along M same s r r₀ v → M.step v l t → same x (v, l) → Along M same s (x :: r) ((v,
      l) :: r₀) t

variable {like : M.State → M.State → Prop} {same : M.State × Option M.Label → M.State × Option M.Label → Prop}
  {ok : M.State × Option M.Label → Prop} {live : M.State → Nat → Prop}

theorem Along.older {s s₁ t : M.State} {l : Option M.Label} (h : Movable M like same ok live) (hs : M.step s l s₁)
    {r r₀ : List (M.State × Option M.Label)} (ha : Along M same s₁ r r₀ t) :
    Along M same s (r ++ [(s, l)]) (r₀ ++ [(s, l)]) t := by
  induction ha with
  | nil => exact .cons .nil hs (h.sameRefl _)
  | cons _ h1 h2 ih => exact .cons ih h1 h2

theorem along_of_path (h : Movable M like same ok live) {s t : M.State} {tr : List (M.State × Option M.Label)}
    (hp : Path M s tr t) : Along M same s tr.reverse tr.reverse t := by
  induction hp with
  | nil => exact .nil
  | cons hs _ ih => rw [List.reverse_cons]; exact ih.older h hs

theorem Path.snoc {s v t : M.State} {l : Option M.Label} {tr : List (M.State × Option M.Label)} (hp : Path M s tr v)
    (hs : M.step v l t) : Path M s (tr ++ [(v, l)]) t := by
  induction hp with
  | nil => exact .cons hs (.nil _)
  | cons h1 _ ih => exact .cons h1 (ih hs)

theorem Along.path {s t : M.State} {r r₀ : List (M.State × Option M.Label)} (h : Along M same s r r₀ t) :
    Path M s r₀.reverse t := by
  induction h with
  | nil => exact .nil _
  | cons _ h1 _ ih => rw [List.reverse_cons]; exact ih.snoc h1

theorem Along.pointwise {s t : M.State} {r r₀ : List (M.State × Option M.Label)} (h : Along M same s r r₀ t) :
    List.Forall₂ same r r₀ := by
  induction h with
  | nil => exact .nil
  | cons _ _ h1 ih => exact .cons h1 ih

/-- A context that made a step and has not ended since runs. -/
theorem Along.runs (h : Movable M like same ok live) {c : Nat} {s t : M.State}
    {r r₀ : List (M.State × Option M.Label)} (ha : Along M same s r r₀ t) (ho : ∀ x ∈ r, ok x) (hf : ¬ Fresh M c r) :
    live t c := by
  induction ha with
  | nil => exact absurd True.intro hf
  | @cons r r₀ v l t x _ h1 h2 ih =>
      have hx : ok (v, l) := h.sameOk h2 (ho x List.mem_cons_self)
      have he : M.ends l c = false := (h.ends h2 c).symm.trans (Bool.eq_false_iff.mpr fun h3 => hf (Or.inl h3))
      refine h.lives h1 hx he ?_
      by_cases hm : Mine M c x
      · refine Or.inl (hm.imp (fun h3 => ?_) fun h3 => ?_)
        · exact (h.actor h2).symm.trans h3
        · exact (h.completes h2).symm.trans h3
      · exact Or.inr (ih (fun y hy => ho y (List.mem_cons_of_mem _ hy)) fun h3 => hf (Or.inr ⟨hm, h3⟩))

/-- Steps after an exchange follow it. -/
theorem Along.graft (h : Movable M like same ok live) {s : M.State} {q q' : List (M.State × Option M.Label)}
    (hq : ∀ r₀ v, Along M same s q r₀ v → ∃ r₁ v', Along M same s q' r₁ v' ∧ like v v') :
    ∀ (p : List (M.State × Option M.Label)) {r₀ t}, (∀ x ∈ p, ok x) → Along M same s (p ++ q) r₀ t →
      ∃ r₁ t', Along M same s (p ++ q') r₁ t' ∧ like t t'
  | [], _, _, _, ha => hq _ _ ha
  | x :: p, _, _, ho, ha => by
      cases ha with
      | cons h1 h2 h3 =>
          obtain ⟨r₁, v', ha', hl⟩ := graft h hq p (fun y hy => ho y (List.mem_cons_of_mem _ hy)) h1
          obtain ⟨l', t', hs', hl', hsm⟩ := h.follow hl (h.sameOk h3 (ho x List.mem_cons_self)) h2
          exact ⟨_, t', .cons ha' hs' (h.sameTrans h3 hsm), hl'⟩

/-- Exchanges keep a run a run, to an end state alike. -/
theorem Swaps.along (h : Movable M like same ok live) {s : M.State} {a b : List (M.State × Option M.Label)}
    (hs : Swaps M a b) : (∀ x ∈ a, ok x) → ∀ {r₀ t}, Along M same s a r₀ t →
      ∃ r₁ t', Along M same s b r₁ t' ∧ like t t' := by
  induction hs with
  | refl a => exact fun _ {r₀ t} ha => ⟨r₀, t, ha, h.likeRefl t⟩
  | trans h1 _ ih₁ ih₂ =>
      intro ho r₀ t ha
      obtain ⟨r₁, t₁, ha₁, hl₁⟩ := ih₁ ho ha
      obtain ⟨r₂, t₂, ha₂, hl₂⟩ := ih₂ (fun x hx => ho x (h1.mem x hx)) ha₁
      exact ⟨r₂, t₂, ha₂, h.likeTrans hl₁ hl₂⟩
  | swap p e x q hm hap hc =>
      intro ho r₀ t ha
      refine Along.graft h (fun r₀ w ha => ?_) p (fun y hy => ho y (List.mem_append_left _ hy)) ha
      have hoq : ∀ y ∈ e :: x :: q, ok y := fun y hy => ho y (List.mem_append_right _ hy)
      obtain ⟨c, hac, hv, hen, hfr⟩ := hc
      cases ha with
      | cons ha he hse =>
          cases ha with
          | cons ha hx hsx =>
              have hl := ha.runs h (fun y hy => hoq y (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy))) hfr
              obtain ⟨e', v', x', w', h1, h2, h3, h4, h5⟩ := h.back hx he
                (h.sameOk hsx (hoq x (List.mem_cons_of_mem _ List.mem_cons_self)))
                (h.sameOk hse (hoq e List.mem_cons_self)) ((h.actor hse).symm.trans hac)
                ((h.visible hse).symm.trans hv)
                (fun hm' => hm c (Or.inl hac) (hm'.imp (fun h6 => (h.actor hsx).trans h6)
                  fun h6 => (h.completes hsx).trans h6))
                ((h.ends hsx c).symm.trans hen)
                (fun a h6 h7 => hap a ((h.touches hse a).trans h6) ((h.touches hsx a).trans h7)) hl
              exact ⟨_, w', .cons (.cons ha h1 (h.sameTrans hse h4)) h2 (h.sameTrans hsx h5), h3⟩

theorem forall₂_filter {α : Type _} {R : α → α → Prop} {p : α → Bool} (hp : ∀ x y, R x y → p x = p y) {a b : List α}
    (h : List.Forall₂ R a b) : List.Forall₂ R (a.filter p) (b.filter p) := by
  induction h with
  | nil => exact .nil
  | @cons x y _ _ h1 _ ih =>
      by_cases hx : p x = true
      · rw [List.filter_cons_of_pos hx, List.filter_cons_of_pos ((hp _ _ h1).symm.trans hx)]
        exact .cons h1 ih
      · rw [List.filter_cons_of_neg hx, List.filter_cons_of_neg fun h2 => hx ((hp _ _ h1).trans h2)]
        exact ih

theorem fresh_same (h : Movable M like same ok live) {c : Nat} {a b : List (M.State × Option M.Label)}
    (hs : List.Forall₂ same a b) (hf : Fresh M c a) : Fresh M c b := by
  induction hs with
  | nil => exact True.intro
  | cons h1 _ ih =>
      rcases hf with h2 | ⟨h2, h3⟩
      · exact Or.inl ((h.ends h1 c).symm.trans h2)
      · exact Or.inr ⟨fun h4 => h2 (h4.imp (fun h5 => (h.actor h1).trans h5) fun h5 => (h.completes h1).trans h5),
            ih h3⟩

theorem contiguous_same (h : Movable M like same ok live) {a b : List (M.State × Option M.Label)}
    (hs : List.Forall₂ same a b) (hc : Contiguous M a) : Contiguous M b := by
  induction hs with
  | nil => exact True.intro
  | cons h1 h2 ih =>
      refine ⟨fun c ha hv => ?_, ih hc.2⟩
      rcases hc.1 c ((h.actor h1).trans ha) ((h.visible h1).trans hv) with ⟨y, t, rfl, hy⟩ | hf
      · cases h2 with
        | cons h3 _ =>
            exact Or.inl ⟨_, _, rfl, hy.imp (fun h5 => (h.actor h3).symm.trans h5)
              fun h5 => (h.completes h3).symm.trans h5⟩
      · exact Or.inr (fresh_same h h2 hf)

/-- For every run with whole units there is a run of the machine in which every unit stands in one piece, which shows
    the same visible steps in the same order, in which every context makes the same steps in the same order, and which
    ends in a state alike. -/
theorem whole_run (h : Movable M like same ok live) (ht : Tame M) {s t : M.State}
    {tr : List (M.State × Option M.Label)} (hp : Path M s tr t) (hw : WholeUnits M tr) (ho : ∀ x ∈ tr, ok x) :
    ∃ tr' t', Path M s tr' t' ∧ like t t' ∧ Contiguous M tr'.reverse ∧
      List.Forall₂ same (tr.filter fun x => M.visible x.2) (tr'.filter fun x => M.visible x.2) ∧
      ∀ c, List.Forall₂ same (tr.filter fun x => M.actor x.2 == some c) (tr'.filter fun x => M.actor x.2 == some c) :=
  by
  obtain ⟨r, hs, hc⟩ := whole_contiguous ht hw
  obtain ⟨r₁, t', ha, hl⟩ := hs.along h (fun x hx => ho x (List.mem_reverse.mp hx)) (along_of_path h hp)
  have hf := ha.pointwise
  have back : ∀ p : M.State × Option M.Label → Bool, (∀ x y, same x y → p x = p y) →
      tr.reverse.filter p = r.filter p → List.Forall₂ same (tr.filter p) (r₁.reverse.filter p) := by
    intro p hp' he
    have h1 := forall₂_filter hp' hf
    rw [← he, List.filter_reverse] at h1
    rw [List.filter_reverse]
    have h2 := List.rel_reverse h1
    rw [List.reverse_reverse] at h2
    exact h2
  refine ⟨r₁.reverse, t', ha.path, hl, ?_, back _ (fun _ _ h1 => h.visible h1) hs.shown,
    fun c => back _ (fun x y h1 => ?_) (hs.course c)⟩
  · rw [List.reverse_reverse]; exact contiguous_same h hf hc
  · change (M.actor x.2 == some c) = (M.actor y.2 == some c)
    rw [h.actor h1]

end Gabbro.Core.IdealRun
