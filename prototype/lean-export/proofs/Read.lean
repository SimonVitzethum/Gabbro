import Build
import Lower
/-! # Reading the source tree, and going through the children of a node -/
open Gab' Spec Source

theorem upto_get {α : Type} [Inhabited α] (xs : List α) {i u : Int} (h0 : 0 ≤ i) (h : i < u) : (upto xs u)[i]! = xs[i]! := by
  rw [get_eq _ h0, get_eq _ h0, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega)]

/-- The node at `i`: its row, its value, where it ends, where its children stand. -/
theorem node_at {s : Wds} {i r v : Int} {ks : List Tree} (hs : Good s) (h : At s.all i (Tree.node r v ks).words) :
    Prog.tree.at s i = r ∧ Prog.tree.second s i = v ∧ Prog.tree.past s i = i + (Tree.node r v ks).words.len ∧
      i + 3 ≤ Prog.tree.WORDS ∧ At s.all (i + 3) (forest ks) := by
  have hl := h.len
  have h0 := h.1
  obtain ⟨a, b, c, d⟩ := h.node
  have h5 := len_nonneg (forest ks)
  rw [hs.len, words_len] at hl
  obtain ⟨_, _, h1⟩ := hs
  unfold Prog.tree.Words.all at a b c
  rw [upto_get _ h0 (by omega)] at a
  rw [upto_get _ (by omega) (by omega)] at b c
  have at_ : ∀ j x, j < s.used → s.word[j]! = x → Prog.tree.at s j = x := by
    intro j x hj hx
    unfold Prog.tree.at
    rw [ite_eq_right (by omega)]; exact hx
  refine ⟨at_ _ _ (by omega) a, ?_, ?_, by omega, d⟩
  · unfold Prog.tree.second; rw [ite_eq_right (by omega)]; exact at_ _ _ (by omega) b
  · unfold Prog.tree.past Prog.tree.at_size
    rw [ite_eq_right (by omega), at_ _ _ (by omega) c, words_len]
    show i + 3 + (forest ks).len = _; omega

/-- A loop over the children from `i` to `e`: each pass handles one and adds `low` of it. -/
theorem kids_loop {β ρ σ : Type} {s : Wds} {enc : β → Tree} {low : β → List Int} {e : Int} {R : ρ → Prop} {S A : σ → Prop}
    {G : Wds × Int → Prop} {f : Wds × Int → Flow (Wds × Int) (Wds × Int) ρ} (o : Wds) (ho : Good o) (xs : List β) (i : Int)
    (h : At s.all i (forest (xs.map enc))) (he : i + (forest (xs.map enc)).len = e)
    (step : ∀ x o i, Good o → At s.all i (enc x).words → i + (enc x).words.len ≤ e →
      (f (o, i)).wp (fun t => Since o (low x) t.1 ∧ t.2 = i + (enc x).words.len) (fun _ => False) (fun _ => False) R)
    (out : ∀ q, Since o (xs.flatMap low) q → G (q, e)) :
    (Gab'.loop (o, i) (fun t => e - t.2) (fun t => Gab'.dec (t.2 < e)) f).wp G S A R := by
  refine loop_wp (fun t => ∃ (a b : List β), xs = a ++ b ∧ Since o (a.flatMap low) t.1 ∧ At s.all t.2 (forest (b.map enc)) ∧
    t.2 + (forest (b.map enc)).len = e) ⟨[], xs, rfl, .start ho, h, he⟩ ?_ ?_
  · rintro ⟨q, j⟩ ⟨a, b, h1, h2, h3, h4⟩ hc
    have hj : j < e := of_decide_eq_true hc
    dsimp only at h2 h3 h4
    cases b with
    | nil => have : (forest (List.map enc [])).len = 0 := rfl; omega
    | cons x b =>
      rw [List.map_cons] at h3 h4; unfold forest at h3 h4
      rw [len_append] at h4
      have h5 := words_pos (enc x)
      have h6 := len_nonneg (forest (b.map enc))
      refine Flow.wp_mono (step x q j h2.1 h3.left (by omega)) ?_ (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => h)
      rintro ⟨q', j'⟩ ⟨h7, h8⟩
      dsimp only at h7 h8
      subst h8
      refine ⟨⟨a ++ [x], b, by rw [h1, List.append_assoc]; rfl, ?_, h3.right, by dsimp only; omega⟩, by dsimp only; omega⟩
      rw [List.flatMap_append]
      have := h2.trans h7
      simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using this
  · rintro ⟨q, j⟩ ⟨a, b, h1, h2, h3, h4⟩ hc
    have hj : ¬ j < e := of_decide_eq_false hc
    dsimp only at h2 h3 h4
    cases b with
    | nil =>
      have h5 : (forest (List.map enc [])).len = 0 := rfl
      have : j = e := by omega
      subst this
      rw [List.append_nil] at h1; subst h1; exact out q h2
    | cons x b =>
      rw [List.map_cons] at h4; unfold forest at h4; rw [len_append] at h4
      have h5 := words_pos (enc x); have h6 := len_nonneg (forest (b.map enc)); omega

theorem forest_flat {β : Type} (f : β → Tree) (xs : List β) : xs.flatMap (fun x => (f x).words) = forest (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons, ih]; rfl

theorem partTrees_map (xs : List Part) : partTrees xs = xs.map Part.tree := by
  induction xs with | nil => rfl | cons x xs ih => unfold partTrees; rw [ih]; rfl
theorem exprTrees_map (xs : List Expr) : exprTrees xs = xs.map Expr.tree := by
  induction xs with | nil => rfl | cons x xs ih => unfold exprTrees; rw [ih]; rfl
theorem stepTrees_map (xs : List Step) : stepTrees xs = xs.map Step.tree := by
  induction xs with | nil => rfl | cons x xs ih => unfold stepTrees; rw [ih]; rfl
def Source.Field.tree : Field → Tree | .of f e => .node Prog.source.FIELD_IS f [e.tree]
theorem fieldTrees_map (xs : List Field) : fieldTrees xs = xs.map Field.tree := by
  induction xs with | nil => rfl | cons x xs ih => obtain ⟨f, e⟩ := x; unfold fieldTrees; rw [ih]; rfl

section
variable (D : Prog.desk.Desk) (M : Lower.Me)
theorem parts_map (xs : List Part) : Lower.parts D M xs = xs.map (Lower.part D M) := by
  induction xs with | nil => rfl | cons x xs ih => unfold Lower.parts; rw [ih]; rfl
theorem values_map (xs : List Expr) : Lower.values D M xs = xs.map (Lower.value D M) := by
  induction xs with | nil => rfl | cons x xs ih => unfold Lower.values; rw [ih]; rfl
theorem steps_map (xs : List Step) : Lower.steps D M xs = xs.map (Lower.step D M) := by
  induction xs with | nil => rfl | cons x xs ih => unfold Lower.steps; rw [ih]; rfl
def Lower.field : Field → Tree | .of f e => .node Prog.pattern.FIELD_IS f [Lower.value D M e]
theorem fields_map (xs : List Field) : Lower.fields D M xs = xs.map (Lower.field D M) := by
  induction xs with | nil => rfl | cons x xs ih => obtain ⟨f, e⟩ := x; unfold Lower.fields; rw [ih]; rfl
end

/-- Where any tree ends. -/
theorem past_at {s : Wds} {i : Int} {t : Tree} (hs : Good s) (h : At s.all i t.words) :
    Prog.tree.past s i = i + t.words.len ∧ i + 3 ≤ i + t.words.len ∧ i + 3 ≤ Prog.tree.WORDS := by
  have := words_pos t
  obtain ⟨r, v, ks⟩ := t; have h1 := node_at hs h; exact ⟨h1.2.2.1, by omega, h1.2.2.2.1⟩

/-- A loop over the children from `i` to `e` that only looks: `P` holds for each that it goes past. -/
theorem scan_loop {β ρ σ : Type} {s : Wds} {enc : β → Tree} {P : β → Prop} {e : Int} {R : ρ → Prop} {S A : σ → Prop}
    {G : Int → Prop} {f : Int → Flow Int Int ρ} (xs : List β) (i : Int)
    (h : At s.all i (forest (xs.map enc))) (he : i + (forest (xs.map enc)).len = e)
    (step : ∀ a x b i, xs = a ++ x :: b → (∀ y ∈ a, P y) → At s.all i (enc x).words →
      i + (enc x).words.len + (forest (b.map enc)).len = e →
      (f i).wp (fun t => P x ∧ t = i + (enc x).words.len) (fun _ => False) (fun _ => False) R)
    (out : (∀ y ∈ xs, P y) → G e) :
    (Gab'.loop i (fun t => e - t) (fun t => Gab'.dec (t < e)) f).wp G S A R := by
  refine loop_wp (fun t => ∃ (a b : List β), xs = a ++ b ∧ (∀ y ∈ a, P y) ∧ At s.all t (forest (b.map enc)) ∧
    t + (forest (b.map enc)).len = e) ⟨[], xs, rfl, (fun _ h => by cases h), h, he⟩ ?_ ?_
  · rintro j ⟨a, b, h1, h2, h3, h4⟩ hc
    have hj : j < e := of_decide_eq_true hc
    cases b with
    | nil => have : (forest (List.map enc [])).len = 0 := rfl; omega
    | cons x b =>
      rw [List.map_cons, forest_cons] at h3 h4
      rw [len_append] at h4
      have h5 := words_pos (enc x)
      refine Flow.wp_mono (step a x b j h1 h2 h3.left (by omega)) ?_ (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => h)
      rintro j' ⟨h7, h8⟩
      subst h8
      refine ⟨⟨a ++ [x], b, by rw [h1, List.append_assoc]; rfl, ?_, h3.right, by omega⟩, by omega⟩
      intro y hy
      rcases List.mem_append.1 hy with hy | hy
      · exact h2 y hy
      · rw [List.mem_singleton.1 hy]; exact h7
  · rintro j ⟨a, b, h1, h2, h3, h4⟩ hc
    have hj : ¬ j < e := of_decide_eq_false hc
    cases b with
    | nil =>
      have h5 : (forest (List.map enc [])).len = 0 := rfl
      have : j = e := by omega
      subst this
      rw [List.append_nil] at h1; subst h1; exact out h2
    | cons x b =>
      rw [List.map_cons, forest_cons, len_append] at h4
      have h5 := words_pos (enc x); have h6 := len_nonneg (forest (b.map enc)); omega
