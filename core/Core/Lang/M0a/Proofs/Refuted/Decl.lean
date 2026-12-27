module

public import Core.Lang.M0a.Proofs.Refuted.Line
import Core.Trusted.Proofs.Decl.PrintDeclText

/-
  The line of any declaration: its words, and that it is a line of the header and no instruction.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref

theorem alnum_app {a b : List (List Char)} (ha : ∀ w ∈ a, Alnum w) (hb : ∀ w ∈ b, Alnum w) :
    ∀ w ∈ a ++ b, Alnum w := fun w hw => (List.mem_append.mp hw).elim (ha w) (hb w)

local macro "words" : tactic =>
  `(tactic|
    repeat' first
      | exact alnum_nil
      | exact alnum_nums _
      | refine alnum_cons ?_ ?_
      | exact Alnum.num _
      | exact Alnum.lit rfl)

theorem alnum_atoms : ∀ as : List RecoverAtom, ∀ w ∈ printAtoms as, Alnum w
  | [] => alnum_nil
  | [a] => by
    show ∀ w ∈ atomWords a ++ [], Alnum w
    cases a <;> words
  | a :: b :: as => by
    show ∀ w ∈ atomWords a ++ "or".toList :: printAtoms (b :: as), Alnum w
    refine alnum_app ?_ (alnum_cons (.lit rfl) (alnum_atoms (b :: as)))
    cases a <;> words

theorem alnum_flat3 : ∀ ts : List (Nat × Nat × Nat), ∀ w ∈ flatten3Word ts, Alnum w
  | [] => alnum_nil
  | (_, _, _) :: ts => alnum_cons (.num _) (alnum_cons (.num _) (alnum_cons (.num _) (alnum_flat3 ts)))

theorem alnum_flat4 : ∀ ts : List (Nat × Bool × Nat × Nat), ∀ w ∈ flatten4Word ts, Alnum w
  | [] => alnum_nil
  | (_, _, _, _) :: ts =>
    alnum_cons (.num _) (alnum_cons (.num _) (alnum_cons (.num _) (alnum_cons (.num _) (alnum_flat4 ts))))

theorem alnum_device_name (d : Gabbro.Core.LibAB.Device) : Alnum (nameOfDevice d) := by cases d <;> exact .lit rfl

/-- The words of the line of a declaration are of letters and digits. -/
theorem alnum_decl (d : DeclLine) : ∀ w ∈ printDeclWords d, Alnum w := by
  refine alnum_cons (.lit rfl) ?_
  cases d
  case recover as => exact alnum_cons (.lit rfl) (alnum_atoms as)
  case opens t => cases t <;> exact alnum_cons (.lit rfl) alnum_nil
  case protocol ch ts => exact alnum_cons (.lit rfl) (alnum_cons (.num _) (alnum_flat3 ts))
  case session ch q side ts =>
    exact alnum_cons (.lit rfl) (alnum_cons (.num _) (alnum_cons (.num _) (alnum_cons (.num _) (alnum_flat4 ts))))
  case device d c ps =>
    exact alnum_cons (.lit rfl) (alnum_cons (alnum_device_name d) (alnum_cons (.num _) (alnum_nums ps)))
  case faults k p => cases p <;> simp only [declWordsOf] <;> words
  case entry c l n =>
    simp only [declWordsOf]
    split <;> words
  all_goals simp only [declWordsOf] <;> words

/-- The line of a declaration. -/
def declLine (d : DeclLine) : List Char := joinWords (printDeclWords d)

theorem headerLine_decl (d : DeclLine) : headerLine (declLine d) = true := headerLine_joinWords_printDeclWords d

theorem classifyLine_decl (d : DeclLine) : classifyLine (declLine d) = .bad := by
  have hw := Wordy.join (alnum_decl d)
  have hr : ∀ a ws, parseRmw ['d', 'e', 'c', 'l', 'a', 'r', 'e'] (a :: ws) = none := fun _ _ => rfl
  have hn : ∃ a ws, declWordsOf d = a :: ws := by
    cases d
    case faults k p => cases p <;> exact ⟨_, _, rfl⟩
    all_goals exact ⟨_, _, rfl⟩
  obtain ⟨a, ws, hn⟩ := hn
  have hp : parseLineWords (printDeclWords d) = none := by
    rw [printDeclWords, hn]
    simp only [parseLineWords, hr, beq_iff_eq, String.reduceToList, List.cons.injEq, Char.reduceEq, false_and,
      and_false, ↓reduceIte, Bool.or_eq_true, or_false]
  simp only [declLine, classifyLine, contains_false (hw.ne (d := '{') rfl (cne rfl)),
    contains_false (hw.ne (d := '}') rfl (cne rfl)), contains_false (hw.ne (d := '=') rfl (cne rfl)), hw.all,
    Bool.or_false, Bool.false_eq_true, ↓reduceIte, parseLine, splitChars_words (alnum_decl d), hp]
  rw [printDeclWords]
  rfl

theorem wordsOf_decl (d : DeclLine) : wordsOf (declLine d) = "declare".toList :: declWordsOf d :=
  wordsOf_words (alnum_decl d)

end Gabbro.Core.Lang.M0a
