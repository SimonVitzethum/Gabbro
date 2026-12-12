module

public import Core.Trusted.Decl.RoundTrip

@[expose] public section

namespace Gabbro.Core.Ref

/-
  Printing at text depth: a form's printed words joined by single spaces form its printed line,
  and the line split of `parseLine` reads the words back. A word fits a printed line when it is
  nonempty and free of separator characters (`WordOk`); the separator predicate is the one
  `parseLine` splits on.
-/

/-- The separator predicate of the word split in `parseLine`. -/
def wordSep (c : Char) : Bool :=
  !(c.isAlphanum || c == '_' || (127 < c.toNat && c.toNat ≠ 160))

/-- A word fit for a printed line: nonempty, and no character of it is a separator. -/
def WordOk (w : List Char) : Prop :=
  w ≠ [] ∧ ∀ c ∈ w, ¬ wordSep c

/-- The printed line of a word list: the words joined by single spaces. -/
def joinWords : List (List Char) → List Char
  | [] => []
  | w :: ws => w ++ (if ws.isEmpty then [] else ' ' :: joinWords ws)

/-- A form fit for a printed line: printable, and every word of its printed form is a word. -/
def StmtTextOk (s : Stmt) : Prop :=
  StmtPrintable s ∧ ∀ w ∈ printStmt s, WordOk w

/-- One step of the fold behind `splitChars`, named so the lemmas below rewrite at one shape. -/
def splitStep (sep : Char → Bool) (ch : Char) (acc : List (List Char)) : List (List Char) :=
  if sep ch then [] :: acc else
    match acc with
    | [] => [[ch]]
    | w :: ws => (ch :: w) :: ws

theorem splitChars_eq (sep : Char → Bool) (cs : List Char) :
    splitChars sep cs =
      (cs.foldr (splitStep sep) [[]]).filter (fun w => !w.isEmpty) :=
  rfl

theorem foldr_splitStep_ne_nil {sep : Char → Bool} {cs : List Char} {a : List Char}
    {acc : List (List Char)} :
    (cs.foldr (splitStep sep) (a :: acc)) ≠ [] := by
  induction cs generalizing a acc with
  | nil => exact List.cons_ne_nil _ _
  | cons c cs ih =>
    obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil (ih (a := a) (acc := acc))
    simp only [List.foldr_cons, hx, splitStep]
    split
    · exact List.cons_ne_nil _ _
    · exact List.cons_ne_nil _ _

theorem foldr_splitStep_append_word {sep : Char → Bool} {w cs : List Char}
    (hw : ∀ c ∈ w, ¬ sep c) {a : List Char} {acc : List (List Char)} :
    (w ++ cs).foldr (splitStep sep) (a :: acc) =
      match cs.foldr (splitStep sep) (a :: acc) with
      | [] => [w]
      | x :: xs => (w ++ x) :: xs := by
  induction w generalizing a with
  | nil =>
    obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil
      (foldr_splitStep_ne_nil (sep := sep) (cs := cs) (a := a) (acc := acc))
    simp only [List.nil_append, hx]
  | cons c w ih =>
    have hc : ¬ sep c := hw c List.mem_cons_self
    have hw' : ∀ x ∈ w, ¬ sep x := fun x hx => hw x (List.mem_cons_of_mem c hx)
    obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil
      (foldr_splitStep_ne_nil (sep := sep) (cs := cs) (a := a) (acc := acc))
    simp only [List.cons_append, List.foldr_cons, hx, ih hw', hc, Bool.false_eq_true, ite_false,
      splitStep]

theorem splitChars_joinWords {ws : List (List Char)} (h : ∀ w ∈ ws, WordOk w) :
    splitChars wordSep (joinWords ws) = ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have hw := h w List.mem_cons_self
    have hws : ∀ u ∈ ws, WordOk u := fun u hu => h u (List.mem_cons_of_mem w hu)
    have hne : w.isEmpty = false := by
      cases w with
      | nil => exact absurd rfl hw.1
      | cons c t => rfl
    cases ws with
    | nil =>
      have hj : joinWords [w] = w := by
        simp only [joinWords, List.isEmpty_nil, ite_true, List.append_nil]
      rw [hj, splitChars_eq]
      have hF := foldr_splitStep_append_word (sep := wordSep) (w := w) (cs := ([] : List Char))
        hw.2 (a := ([] : List Char)) (acc := ([] : List (List Char)))
      simp only [List.append_nil, List.foldr_nil] at hF
      rw [hF]
      simp only [List.filter_cons, hne, Bool.not_false, ite_true, List.filter_nil]
    | cons u us =>
      have hj : joinWords (w :: u :: us) = w ++ ' ' :: joinWords (u :: us) := by
        simp only [joinWords, List.isEmpty_cons, Bool.false_eq_true, ite_false]
      rw [hj, splitChars_eq]
      have hF := foldr_splitStep_append_word (sep := wordSep) (w := w)
        (cs := ' ' :: joinWords (u :: us)) hw.2 (a := ([] : List Char))
        (acc := ([] : List (List Char)))
      have hspace : wordSep ' ' = true := rfl
      have hFcs : (' ' :: joinWords (u :: us)).foldr (splitStep wordSep) [[]] =
          [] :: (joinWords (u :: us)).foldr (splitStep wordSep) [[]] := by
        simp only [List.foldr_cons, splitStep, hspace, ite_true]
      rw [hFcs] at hF
      simp only [List.append_nil] at hF
      rw [hF]
      simp only [List.filter_cons, hne, Bool.not_false, ite_true]
      exact congrArg (List.cons w) (ih hws)

theorem numWord_ne_nil (n : Nat) : numWord n ≠ [] := by
  cases n with
  | zero =>
    have h0 : numWord 0 = ['0'] := by simp only [numWord]
    rw [h0]
    exact List.cons_ne_nil _ _
  | succ n =>
    intro hcon
    have h1 : numWord (n + 1) = numWord ((n + 1) / 10) ++
        [['0', '1', '2', '3', '4', '5', '6', '7', '8', '9'][(n + 1) % 10]'(Nat.mod_lt _ (by decide))] := by
      simp only [numWord]
    have hlen := congrArg List.length hcon
    rw [h1] at hlen
    simp only [List.length_append, List.length_singleton, List.length_nil] at hlen
    exact absurd hlen (Nat.succ_ne_zero _)

theorem isAlphanum_of_isDigit {c : Char} (hd : c.isDigit) : c.isAlphanum = true := by
  show (c.isAlpha || c.isDigit) = true
  rw [Bool.or_eq_true]
  exact Or.inr hd

theorem not_wordSep_of_isAlphanum {c : Char} (ha : c.isAlphanum = true) : ¬ wordSep c := by
  intro hsep
  simp only [wordSep] at hsep
  cases hα : c.isAlphanum with
  | false =>
    rw [hα] at ha
    exact Bool.false_ne_true ha
  | true =>
    rw [hα] at hsep
    exact Bool.false_ne_true hsep

theorem wordOk_numWord (n : Nat) : WordOk (numWord n) := by
  refine ⟨numWord_ne_nil n, ?_⟩
  intro c hc
  have hd : c.isDigit := (numWord_digitsValue n).2 c hc
  exact not_wordSep_of_isAlphanum (isAlphanum_of_isDigit hd)

/-- The printed line of a printable form parses back to the form. -/
theorem parseLine_printStmt {s : Stmt} (hs : StmtTextOk s) :
    parseLine (joinWords (printStmt s)) = some s := by
  show parseLineWords (splitChars wordSep (joinWords (printStmt s))) = some s
  rw [splitChars_joinWords hs.2]
  exact parse_printStmt hs.1


/-- A nonempty word whose characters are all alphanumeric is a word. -/
theorem wordOk_of_all_isAlphanum {w : List Char} (hne : w ≠ [])
    (h : ∀ c ∈ w, c.isAlphanum) : WordOk w :=
  ⟨hne, fun c hc => not_wordSep_of_isAlphanum (h c hc)⟩


end Gabbro.Core.Ref
