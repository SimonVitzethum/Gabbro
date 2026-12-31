import Base
import Floats
import Scalars
import self
import Wp
import Spec
import Words
import Print
import PageSpec
import PageNode

/-! # The book crate: names, and one declaration alone

`book.names` says whether the tree of `i` names `to`; `book.names_of`
gives the variable names of `i`; `book.alone` writes the first tree of
`i` with the page crate. The order (`put`, `order`), the groups
(`write`, `every`) and the trees themselves (`view`) are in later
files. What is proved here is over the text the new translator writes
of the book crate (`self`).
-/
open Gab' Spec

abbrev BookT := Prog.«.scratch-syntax/lean-export/crates/book.book».«Book»

/-- What `names` looks for in the links of `i`. -/
def Found (b : BookT) (i to k : Int) : Prop :=
  k < b.«link».len ∧ b.«link»[k]! = to

/-- `names b i to` is true exactly where a link of `i` is `to`. -/
theorem names_cases (b : BookT) (i to : Int) :
    (Prog.«.scratch-syntax/lean-export/crates/book.book».«names» b i to = true ∧
      ∃ k, b.«of»[i]!.«link_from» ≤ k ∧ k < b.«of»[i]!.«link_to» ∧ Found b i to k) ∨
    (Prog.«.scratch-syntax/lean-export/crates/book.book».«names» b i to = false ∧
      ∀ k, b.«of»[i]!.«link_from» ≤ k → k < b.«of»[i]!.«link_to» → ¬ Found b i to k) := by
  unfold Prog.«.scratch-syntax/lean-export/crates/book.book».«names»
  refine Gab'.body_of (Q := fun r => (r = true ∧
      ∃ k, b.«of»[i]!.«link_from» ≤ k ∧ k < b.«of»[i]!.«link_to» ∧ Found b i to k) ∨
    (r = false ∧ ∀ k, b.«of»[i]!.«link_from» ≤ k → k < b.«of»[i]!.«link_to» → ¬ Found b i to k)) ?_
  refine Gab'.next_of (fun () => ∀ k, b.«of»[i]!.«link_from» ≤ k → k < b.«of»[i]!.«link_to» →
      ¬ Found b i to k) ?_ ?_
  · refine Gab'.eachFlow_wp
      (fun n () => ∀ k, b.«of»[i]!.«link_from» ≤ k → k < n → ¬ Found b i to k)
      ?_ ?_ ?_
    · intro k hk1 hk2; omega
    · intro n s hn1 hn2 hI
      by_cases hf : Found b i to n
      · have hf' : n < b.«link».len ∧ b.«link»[n]! = to := hf
        rw [Gab'.wp_next_ite]
        refine ⟨fun _ => ?_, fun h => absurd hf' h⟩
        simp only [Gab'.wp_next, Gab'.wp_ret]
        exact Or.inl ⟨trivial, n, hn1, hn2, hf⟩
      · have hf' : ¬ (n < b.«link».len ∧ b.«link»[n]! = to) := hf
        rw [Gab'.wp_next_ite]
        refine ⟨fun h => absurd h hf', fun _ => ?_⟩
        simp only [Gab'.wp_next, Gab'.wp_go]
        intro k hk1 hk2
        by_cases hk : k < n
        · exact hI k hk1 hk
        · have hkn : k = n := by omega
          subst hkn; exact hf
    · intro s hs k hk1 hk2
      exact hs k hk1 (by omega)
  · intro u hu
    simp only [Gab'.wp_ret]
    exact Or.inr ⟨trivial, hu⟩

/-- `names` as an iff. -/
theorem names_true_iff (b : BookT) (i to : Int) :
    Prog.«.scratch-syntax/lean-export/crates/book.book».«names» b i to = true ↔
      ∃ k, b.«of»[i]!.«link_from» ≤ k ∧ k < b.«of»[i]!.«link_to» ∧ Found b i to k := by
  rcases names_cases b i to with ⟨h, hk⟩ | ⟨h, hk⟩
  · exact ⟨fun _ => hk, fun _ => h⟩
  · refine ⟨fun ht => ?_, fun ⟨k, hk1, hk2, hk3⟩ => ?_⟩
    · rw [h] at ht; cases ht
    · exfalso; exact hk k hk1 hk2 hk3

/-- The false case of `names`. -/
theorem names_false_iff (b : BookT) (i to : Int) :
    Prog.«.scratch-syntax/lean-export/crates/book.book».«names» b i to = false ↔
      ∀ k, b.«of»[i]!.«link_from» ≤ k → k < b.«of»[i]!.«link_to» → ¬ Found b i to k := by
  rcases names_cases b i to with ⟨h, hk⟩ | ⟨h, hk⟩
  · refine ⟨fun hf => ?_, fun hf2 => ?_⟩
    · rw [h] at hf; cases hf
    · exfalso
      obtain ⟨k, hk1, hk2, hk3⟩ := hk
      exact hf2 k hk1 hk2 hk3
  · exact ⟨fun _ => hk, fun _ => h⟩

/-- The variables of `i`, with their bounds clamping as `names_of` does. -/
def clamped (b : BookT) (i : Int) : Int × Int :=
  if (b.«of»[i]!.«name_from» > b.«of»[i]!.«name_to» ∨ b.«of»[i]!.«name_to» > b.«name».len) ∨
      b.«of»[i]!.«name_to» > b.«serial».len then (0, 0)
  else (b.«of»[i]!.«name_from», b.«of»[i]!.«name_to»)

/-- `names_of` is the program with the clamped slices of the names. -/
theorem names_of_name (b : BookT) (p : Prog.«.scratch-syntax/lean-export/crates/program.tables».«Program») (i : Int) :
    (Prog.«.scratch-syntax/lean-export/crates/book.book».«names_of» b p i).«name» =
      b.«name»[((clamped b i).1, (clamped b i).2)]! := by
  unfold Prog.«.scratch-syntax/lean-export/crates/book.book».«names_of» clamped
  by_cases hbad : (b.«of»[i]!.«name_from» > b.«of»[i]!.«name_to» ∨ b.«of»[i]!.«name_to» > b.«name».len) ∨
      b.«of»[i]!.«name_to» > b.«serial».len
  · simp only [hbad, ite_true]
  · simp only [hbad, ite_false]

/-- `names_of` is the program with the clamped slices of the serials. -/
theorem names_of_serial (b : BookT) (p : Prog.«.scratch-syntax/lean-export/crates/program.tables».«Program») (i : Int) :
    (Prog.«.scratch-syntax/lean-export/crates/book.book».«names_of» b p i).«serial» =
      b.«serial»[((clamped b i).1, (clamped b i).2)]! := by
  unfold Prog.«.scratch-syntax/lean-export/crates/book.book».«names_of» clamped
  by_cases hbad : (b.«of»[i]!.«name_from» > b.«of»[i]!.«name_to» ∨ b.«of»[i]!.«name_to» > b.«name».len) ∨
      b.«of»[i]!.«name_to» > b.«serial».len
  · simp only [hbad, ite_true]
  · simp only [hbad, ite_false]

/-- The part of a list that a tree at `i` occupies whole. -/
theorem at_slice {xs ws : List Int} {i : Int} (h : At xs i ws) : xs[(i, i + ws.len)]! = ws := by
  obtain ⟨h0, -, r, hr⟩ := h
  have hs : xs[(i, i + ws.len)]! = (xs.take (i + ws.len).toNat).drop i.toNat := rfl
  rw [hs, List.drop_take, hr,
    show (i + ws.len).toNat - i.toNat = ws.length by simp only [List.len]; omega]
  exact List.take_left

/-- `alone` writes the text of the first tree of `i`. -/
theorem alone_correct (b : BookT) (p : Prog.«.scratch-syntax/lean-export/crates/program.tables».«Program»)
    (i : Int) (t : Tree) (sheet : List Int) (used : Int)
    (h0 : 0 ≤ used) (h1 : used ≤ sheet.len)
    (hle : b.«of»[i]!.«from» ≤ b.«of»[i]!.«to») (hto : b.«of»[i]!.«to» ≤ b.«word».len)
    (hAt : At b.«word» b.«of»[i]!.«from» t.words)
    (hEnd : b.«of»[i]!.«from» + t.words.len ≤ b.«of»[i]!.«to») :
    Wrote sheet used
      (fun s => PageSpec.ptext Prog.«.scratch-syntax/lean-export/crates/rows.rows».«TEXTS»
        (Prog.«.scratch-syntax/lean-export/crates/book.book».«names_of» b p i) t 0 = some s)
      (Prog.«.scratch-syntax/lean-export/crates/book.book».«alone» b p i sheet used) := by
  unfold Prog.«.scratch-syntax/lean-export/crates/book.book».«alone»
  refine Gab'.body_of ?_
  by_cases hbad : b.«of»[i]!.«from» > b.«of»[i]!.«to» ∨ b.«of»[i]!.«to» > b.«word».len
  · simp only [hbad, Gab'.wp_next, ite_true, Gab'.wp_ret]
    intro u' hu'; cases hu'
  · have hnot : ¬ (b.«of»[i]!.«from» > b.«of»[i]!.«to» ∨ b.«of»[i]!.«to» > b.«word».len) := hbad
    simp only [hnot, Gab'.wp_next, ite_false, Gab'.wp_go]
    rw [after_tree hAt hEnd]
    simp only [Gab'.wp_go]
    have hslice : b.«word»[(b.«of»[i]!.«from», b.«of»[i]!.«from» + t.words.len)]! = t.words :=
      at_slice hAt
    unfold Prog.«.scratch-syntax/lean-export/crates/page.page».«lean»
    cases hwrite : Prog.«.scratch-syntax/lean-export/crates/page.page».«write»
        Prog.«.scratch-syntax/lean-export/crates/rows.rows».«TEXTS»
        (Prog.«.scratch-syntax/lean-export/crates/book.book».«names_of» b p i)
        b.«word»[(b.«of»[i]!.«from», b.«of»[i]!.«from» + t.words.len)]! sheet used with
    | mk r q =>
      cases r with
      | error e =>
        simp only [Gab'.wp_ret]
        intro u' hu'; cases hu'
      | ok v =>
        have hw := page_write_correct Prog.«.scratch-syntax/lean-export/crates/rows.rows».«TEXTS»
          (Prog.«.scratch-syntax/lean-export/crates/book.book».«names_of» b p i) t sheet used h0 h1
        rw [hslice] at hwrite
        have hw2 := hw v (by rw [hwrite])
        rw [hwrite] at hw2
        simp only [Gab'.wp_ret]
        intro u' hu'; cases hu'
        simp only [Gab'.body, Gab'.next] at hw2 ⊢
        exact hw2

#print axioms names_true_iff
#print axioms alone_correct
