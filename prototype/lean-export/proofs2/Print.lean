import Base
import Floats
import Scalars
import self

/-! # The print crate of the new translator, proved step by step

`self` is the text the new translator writes of lean-export itself (the
`self` list), compiled as one module. What is proved here is about that
text, in the words of `proofs/Spec.lean` and `proofs/Print.lean` for the
old translator: a page being written holds its text behind the places
already written. Continued function by function (`line`, `all`, `decimal`,
`name`, `gap`, `node`, `write`); only `put` stands so far.
-/

abbrev upto {α : Type} (xs : List α) (u : Int) : List α := xs.take u.toNat

def Wrote {τ : Type} (p : List Int) (u : Int) (P : List Int → Prop) (r : Except τ Int × List Int) : Prop :=
  ∀ u', r.1 = .ok u' → r.2.len = p.len ∧ 0 ≤ u' ∧ u' ≤ p.len ∧ ∃ s, P s ∧ upto r.2 u' = upto p u ++ s

theorem set_len (xs : List Int) (i : Int) (v : Int) : (Gab'.set xs i v).len = xs.len :=
  congrArg Int.ofNat List.length_set

theorem upto_set (xs : List Int) {u : Int} (v : Int) (h0 : 0 ≤ u) (h : u < xs.len) :
    upto (Gab'.set xs u v) (u + 1) = upto xs u ++ [v] := by
  have h1 : u.toNat < xs.length := by
    have : (xs.len : Int) = xs.length := rfl
    omega
  unfold upto Gab'.set
  rw [show (u + 1).toNat = u.toNat + 1 by omega, List.take_add_one, List.take_set_of_le (Nat.le_refl _),
    List.getElem?_set_self h1]; rfl

theorem put_eq (c : Int) (p : List Int) (u : Int) :
    Prog.«.scratch-syntax/lean-export/crates/print.print».«put» c p u =
      if u = p.len then ((.error Prog.«.scratch-syntax/lean-export/crates/tree.tree».Trouble.full), p)
      else ((.ok (u + 1)), Gab'.set p u c) := by
  unfold Prog.«.scratch-syntax/lean-export/crates/print.print».«put»
  by_cases he : u = p.len
  · simp [he, Gab'.body, Gab'.next]
  · simp [he, Gab'.body, Gab'.next]

theorem put_wrote (c : Int) (p : List Int) (u : Int) (h0 : 0 ≤ u) (h : u ≤ p.len) :
    Wrote p u (· = [c]) (Prog.«.scratch-syntax/lean-export/crates/print.print».«put» c p u) := by
  intro u' hu'
  rw [put_eq] at hu'
  by_cases he : u = p.len
  · rw [ite_eq_left he] at hu'; cases hu'
  · rw [ite_eq_right he] at hu'
    have hu1 : u' = u + 1 := by cases hu'; rfl
    rw [put_eq, ite_eq_right he, hu1]
    exact ⟨set_len .., by omega, by omega, _, rfl, upto_set p c h0 (by omega)⟩
