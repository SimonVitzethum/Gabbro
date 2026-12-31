import Spec
/-! # Words that lie in a list, and trees among them

Ported from `proofs/Words.lean` (for the old translator) over `Spec.lean`
here; `after_tree`, which speaks of the program's `tree.after`, stands in
`Node.lean`. -/
open Gab' Spec

variable {α : Type}

theorem len_nonneg (xs : List α) : 0 ≤ xs.len := Int.natCast_nonneg _

theorem get_eq {α : Type} [Inhabited α] (xs : List α) {i : Int} (h : 0 ≤ i) : xs[i]! = xs.getD i.toNat default := by
  show (if 0 ≤ i then xs[i.toNat]? else none).getD default = _
  rw [ite_eq_left h]; exact (List.getD_eq_getElem?_getD ..).symm

theorem len_cons (x : α) (xs : List α) : (x :: xs).len = xs.len + 1 := by
  simp only [List.len, List.length_cons]; omega
theorem len_append (xs ys : List α) : (xs ++ ys).len = xs.len + ys.len := by
  simp only [List.len, List.length_append]; omega
theorem len_nil : ([] : List α).len = 0 := rfl

/-- The words `ws` stand from place `i` on. -/
def At (xs : List α) (i : Int) (ws : List α) : Prop := 0 ≤ i ∧ i ≤ xs.len ∧ ∃ rest, xs.drop i.toNat = ws ++ rest

theorem At.len {xs ws : List α} {i : Int} (h : At xs i ws) : i + ws.len ≤ xs.len := by
  obtain ⟨h0, h1, r, h⟩ := h
  have := congrArg List.length h
  simp only [List.length_drop, List.length_append] at this
  simp only [List.len] at *; omega

theorem At.cons [Inhabited α] {xs ws : List α} {x : α} {i : Int} (h : At xs i (x :: ws)) :
    xs[i]! = x ∧ At xs (i + 1) ws := by
  have hl := h.len
  obtain ⟨h0, h1, r, h⟩ := h
  have := len_nonneg ws
  rw [len_cons] at hl
  have h3 : i.toNat < xs.length := by simp only [List.len] at *; omega
  rw [List.drop_eq_getElem_cons h3, List.cons_append, List.cons.injEq] at h
  refine ⟨?_, by omega, by omega, r, ?_⟩
  · rw [get_eq _ h0, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h3]; exact h.1
  · rw [show (i + 1).toNat = i.toNat + 1 by omega]; exact h.2

theorem At.left {xs a b : List α} {i : Int} (h : At xs i (a ++ b)) : At xs i a := by
  obtain ⟨h0, h1, r, h⟩ := h; exact ⟨h0, h1, b ++ r, by rw [h, List.append_assoc]⟩

theorem At.right {xs a b : List α} {i : Int} (h : At xs i (a ++ b)) : At xs (i + a.len) b := by
  have hl := h.len
  obtain ⟨h0, h1, r, h⟩ := h
  have := len_nonneg a; have := len_nonneg b
  rw [len_append] at hl
  refine ⟨by omega, by omega, r, ?_⟩
  rw [show (i + a.len).toNat = i.toNat + a.length by simp only [List.len] at *; omega, ← List.drop_drop, h,
    List.append_assoc, List.drop_left]

theorem At.none (xs : List α) {i : Int} (h0 : 0 ≤ i) (h1 : i ≤ xs.len) : At xs i [] := ⟨h0, h1, _, rfl⟩

theorem forest_nil : forest [] = [] := rfl
theorem forest_cons (t : Tree) (ts : List Tree) : forest (t :: ts) = t.words ++ forest ts := rfl
theorem forest_one (t : Tree) : forest [t] = t.words := List.append_nil _

theorem forest_append (a b : List Tree) : forest (a ++ b) = forest a ++ forest b := by
  induction a with
  | nil => rfl
  | cons t ts ih => simp only [List.cons_append, forest, ih, List.append_assoc]

theorem words_len (r v : Int) (ks : List Tree) : (Tree.node r v ks).words.len = 3 + (forest ks).len := by
  simp only [Tree.words, len_cons]; omega

theorem words_pos (t : Tree) : 3 ≤ t.words.len := by
  obtain ⟨r, v, ks⟩ := t; have := len_nonneg (forest ks); rw [words_len]; omega

/-- What stands at the start of a tree. -/
theorem At.node {xs : List Int} {i r v : Int} {ks : List Tree} (h : At xs i (Tree.node r v ks).words) :
    xs[i]! = r ∧ xs[i + 1]! = v ∧ xs[i + 2]! = (forest ks).len ∧ At xs (i + 3) (forest ks) := by
  unfold Tree.words at h
  obtain ⟨a, h⟩ := h.cons; obtain ⟨b, h⟩ := h.cons; obtain ⟨c, h⟩ := h.cons
  refine ⟨a, b, ?_, ?_⟩
  · rw [← c, Int.add_assoc]; rfl
  · rw [Int.add_assoc, Int.add_assoc] at h; exact h

theorem leaf_len (r v : Int) : (Tree.node r v []).words.len = 3 := rfl
