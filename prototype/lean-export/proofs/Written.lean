import ReadTrees
/-!
# From the tokens to the page

What the program puts on the page for a group of declarations is the text of the Lean trees of these declarations, as
the grammar reads them.
-/
open Gab' Spec Source Grammar

/-- The functions among declarations. -/
def functions (ds : List Decl) : List Function := ds.filterMap fun | .function f => some f | _ => none

theorem functions_all {ds : List Decl} (h : ∀ d ∈ ds, ∃ f, d = .function f) : ds = (functions ds).map .function := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨f, rfl⟩ := h d (.head _)
    exact congrArg (Decl.function f :: ·) (ih fun e k => h e (.tail _ k))

/-- The Lean trees of a group: one declaration, or functions that call each other. -/
def leanOf (D : Desk) (circle : Bool) (ds : List Decl) : List Tree :=
  if circle then Lower.group D (functions ds) else ds.map (Lower.declaration D)

theorem line_of_some (D : Desk) (k : Int) : Prog.translate.line_of D k ≠ 0 := by
  unfold Prog.translate.line_of
  refine body_of (Q := (· ≠ 0)) ?_
  rw [wp_ite]
  exact ⟨fun _ => Int.one_ne_zero, fun h k => h (.inr k)⟩

theorem line_of_item_some (D : Desk) (k : Int) : Prog.translate.line_of_item D k ≠ 0 := by
  unfold Prog.translate.line_of_item
  refine body_of (Q := (· ≠ 0)) ?_
  rw [wp_ite]
  exact ⟨fun _ => Int.one_ne_zero, fun _ => line_of_some D _⟩

theorem not_circle {D : Desk} {first last : Int} (h : Prog.parse.is_circle D first last = false) : last ≤ first + 1 := by
  refine Decidable.byContradiction fun k => ?_
  revert h
  unfold Prog.parse.is_circle
  refine body_of (Q := fun b => b = false → False) ?_
  rw [ite_eq_left (show last > first + 1 by omega)]
  exact fun h => Bool.noConfusion h

/-- Functions that call each other have measures. -/
theorem trees_measured (D : Desk) {s o : Wds} (hs : Good s) (ho : Good o) {ds : List Decl} (h : s.all = forest (ds.map Decl.tree))
    (h1 : ds ≠ []) (hf : ∀ d ∈ ds, ∃ f, d = .function f) (h2 : (Prog.«lower».trees D s true o).1 = .ok ()) :
    ∀ f ∈ functions ds, f.measure.isSome = true := by
  have h3 := functions_all hf
  generalize functions ds = fs at *
  subst h3
  cases fs with
  | nil => exact absurd rfl h1
  | cons f fs => exact group_measured D hs f fs (by rw [h, List.map_map]; rfl) ho h2

theorem trees_lean (D : Desk) {s o : Wds} (hs : Good s) (ho : Good o) (h0 : o.all = []) {c : Bool} {ds : List Decl}
    (h : s.all = forest (ds.map Decl.tree)) (h1 : ds ≠ []) (hc : c = false → ds.length = 1)
    (hf : c = true → ∀ d ∈ ds, ∃ f, d = .function f) : Adds o (forest (leanOf D c ds)) (Prog.«lower».trees D s c o) := by
  cases c with
  | false =>
    obtain ⟨d, rfl⟩ := List.length_eq_one_iff.1 (hc rfl)
    rw [List.map_singleton, forest_one] at h
    rw [show leanOf D false [d] = [Lower.declaration D d] from rfl, forest_one]
    exact trees_adds D hs d h ho
  | true =>
    have h2 := functions_all (hf rfl)
    rw [show leanOf D true ds = Lower.group D (functions ds) from rfl]
    generalize functions ds = fs at *
    subst h2
    cases fs with
    | nil => exact absurd rfl h1
    | cons f fs => exact group_adds D hs f fs (by rw [h, List.map_map]; rfl) ho

/-- What a circle is: functions with measures. What is none is one declaration. -/
def Circle (c : Bool) (ds : List Decl) : Prop :=
  (c = true → (∀ d ∈ ds, ∃ f, d = .function f) ∧ ∀ f ∈ functions ds, f.measure.isSome = true) ∧ (c = false → ds.length = 1)

/-- What a group owes that is translated. -/
structure Translated (D : Desk) (first last : Int) (y : Desk × Reading × Wds × Wds) : Prop where
  desk : OnlyReady D y.1
  read : ∃ ds : List Decl, (ds.length : Int) = last - first ∧ Listed y.1 first ds ∧
    y.2.2.2.all = forest (leanOf y.1 (Prog.parse.is_circle D first last) ds) ∧ Circle (Prog.parse.is_circle D first last) ds
  good : Good y.2.2.2

theorem group_translated (D : Desk) {r : Reading} {s o : Wds} {first last : Int} (h : Room r)
    (hs : s.word.len = Prog.tree.WORDS) (ho : o.word.len = Prog.tree.WORDS) (hl : first < last) (hb : ∀ k, first ≤ k → k < last → 0 ≤ D.t.begins[D.order[k]!]!) :
    (Prog.translate.group D r s o first last).1 = 0 →
    Translated D first last (Prog.translate.group D r s o first last).2 := by
  have h1 := trees_get D h hs hl hb
  have h2 := fun (d : Desk) (s o : Wds) hs ho h0 ds h h1 hc hf =>
    trees_lean d (s := s) (o := o) hs ho h0 (c := Prog.parse.is_circle D first last) (ds := ds) h h1 hc hf
  have h3 := cleared ho
  unfold Prog.translate.group
  cover tr := Prog.parse.trees at h1
  have h2m := fun (d : Desk) (s o : Wds) hs ho ds h h1 hf => trees_measured d (s := s) (o := o) hs ho (ds := ds) h h1 hf
  have h22 := And.intro h2 h2m; clear h2 h2m
  cover low := Prog.«lower».trees at h22
  obtain ⟨h2, h2m⟩ := h22
  cover q := Prog.tree.Words.set'used o 0 at h3
  obtain ⟨h3, h4⟩ := h3
  refine body_of (Q := fun x : Int × Desk × Reading × Wds × Wds => x.1 = 0 → Translated D first last x.2) ?_
  revert h1
  obtain ⟨v, d, r1, s1⟩ := tr D r s first last
  intro h1
  rw [wp_must]
  refine ⟨fun e _ k => absurd k (line_of_some _ _), fun u k => ?_⟩
  obtain ⟨g1, ⟨ds, g2, g3, g4⟩, g6, g7⟩ := h1 u k
  dsimp only at g1 g2 g3 g4 g6 g7
  have h5 : ds ≠ [] := fun e => by subst e; rw [List.length_nil] at g2; omega
  have hfun : Prog.parse.is_circle D first last = true → ∀ d ∈ ds, ∃ f, d = .function f := by
    intro k e he
    obtain ⟨n, hn, k2⟩ := List.mem_iff_getElem.1 he
    have k3 := g3 n e (by rw [List.getElem?_eq_getElem hn, k2])
    have k4 := g7 k (first + n) (by omega) (by omega)
    rw [← g1.sort, ← g1.order] at k4
    cases k3 with
    | function => exact ⟨_, rfl⟩
    | record a => rw [k4] at a; exact absurd a (by decide)
    | union a => rw [k4] at a; exact absurd a (by decide)
    | constant a => rw [k4] at a; exact absurd a (by decide)
  have hone : Prog.parse.is_circle D first last = false → ds.length = 1 := fun k => by have := not_circle k; omega
  have h6 := h2 d s1 q g6 h3 h4 ds g4 h5 hone hfun
  rw [wp_must]
  refine ⟨fun e _ k => absurd k (line_of_item_some _ _), fun u k _ => ?_⟩
  have h7 := h6 u k
  exact ⟨g1, ⟨ds, g2, g3, by rw [h7.2, h4, List.nil_append], fun c => ⟨hfun c, h2m d s1 q g6 h3 ds g4 h5 (hfun c) (by rw [← c]; exact k)⟩, hone⟩, h7.1⟩

theorem group_desk (D : Desk) (r : Reading) (s o : Wds) (first last : Int) :
    OnlyReady D (Prog.translate.group D r s o first last).2.1 := by
  have h1 := trees_desk D r s first last
  unfold Prog.translate.group
  cover tr := Prog.parse.trees at h1
  hide low := Prog.«lower».trees
  refine body_of (Q := fun x : Int × Desk × Reading × Wds × Wds => OnlyReady D x.2.1) ?_
  dsimp only
  rw [wp_must]; refine ⟨fun _ _ => h1, fun _ _ => ?_⟩
  rw [wp_must]; exact ⟨fun _ _ => h1, fun _ _ => h1⟩

#print axioms group_translated
