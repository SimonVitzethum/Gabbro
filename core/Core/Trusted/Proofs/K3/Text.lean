module

public import Core.Trusted.Decl.Elaborate
public import Core.Trusted.Decl.WellFormed
public import Core.Trusted.Runs.Forms
public import Core.Trusted.Proofs.Decl.PrintTextTheorems
public import Core.Trusted.Proofs.Decl.TextInstances

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref

/-!
  The text `p0` (a sending loop of two lines) and its ground facts, all derived from the
  general printed-text theorems: `p0` is a printed text, so its raw lines, forms, header and
  declarations follow without evaluating the elaborator over the string.
-/

/-- The sending form of `p0`: send the numeral `0` on channel `0` with label `0`, unreleased,
    without an authority question. -/
def p0Send : Stmt := .send (.num 0) (.num 0) 0 0 false none

/-- The catalogue rows every text of `M1` selects, in one place: row `19` (fairness) and rows `24` to `27`
    (`noUndeclaredAccess`, `residentPrivate`, `noPhysicalObservation`, `noRestore`), which
    `GabbroGoal` requires of every accepted text. Every header below is its own lines
    followed by these rows, so a further row is added here alone. -/
def m1Rows : List Nat := [19, 24, 25, 26, 27]

/-- The header lines selecting the rows of `m1Rows`. -/
def m1RowDecls : List DeclLine := m1Rows.map DeclLine.row

/-- The header lines selecting the rows of `m1Rows`, as a literal list. -/
theorem m1RowDecls_eq :
    m1RowDecls = [.row 19, .row 24, .row 25, .row 26, .row 27] := rfl

/-- The header of `p0`: rows `7`, `3` and `18`, then the rows of `m1Rows`. -/
def p0D : List DeclLine := [.row 7, .row 3, .row 18] ++ m1RowDecls

/-- The two forms of `p0`: the loop head is at the first body line, `p0D.length`. -/
def p0Stmts : List Stmt := [p0Send, .jump p0D.length]

/-- The printed line of the sending form. -/
def p0SendLine : List Char := joinWords (printStmt p0Send)

/-- The printed line of the jump form. -/
def p0JumpLine : List Char := joinWords (printStmt (.jump p0D.length))

/-- The sending form is fit for a printed line. -/
theorem stmtTextOk_p0Send : StmtTextOk p0Send := by
  refine ⟨⟨True.intro, True.intro, True.intro⟩, ?_⟩
  intro w hw
  simp only [p0Send, printStmt, optSuffix, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact wordOk_send_word
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0
  · exact wordOk_numWord 0

/-- The jump form of `p0` is fit for a printed line. -/
theorem stmtTextOk_p0Jump : StmtTextOk (.jump p0D.length) := by
  refine ⟨?_, ?_⟩
  · exact True.intro
  · intro w hw
    simp only [printStmt, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact wordOk_jump_word
    · exact wordOk_numWord p0D.length

/-- The stop form is fit for a printed line. -/
theorem stmtTextOk_stop : StmtTextOk .stop := by
  refine ⟨True.intro, ?_⟩
  intro w hw
  simp only [printStmt, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl
  exact wordOk_stop_word

/-- Every form of `p0` is fit for a printed line. -/
theorem p0Stmts_textOk : ∀ s ∈ p0Stmts, StmtTextOk s := by
  intro s hs
  simp only [p0Stmts, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact stmtTextOk_p0Send
  · exact stmtTextOk_p0Jump

/-- No character of a printed text of printable forms is a comment or literal starter. -/
theorem no_bad_chars_joinLines_print {ss : List Stmt} (hss : ∀ s ∈ ss, StmtTextOk s) :
    ∀ c ∈ joinLines (ss.map fun s => joinWords (printStmt s)),
      c ≠ '/' ∧ c ≠ '"' ∧ c ≠ '\'' := by
  intro c hc
  rcases mem_joinLines hc with rfl | ⟨l, hl, hc'⟩
  · exact ⟨char_ne_of_toNat_ne (by decide), char_ne_of_toNat_ne (by decide),
      char_ne_of_toNat_ne (by decide)⟩
  · simp only [List.mem_map] at hl
    obtain ⟨s, hs, rfl⟩ := hl
    have hok := (hss s hs).2
    rcases mem_joinWords hc' with rfl | ⟨w, hw, hc''⟩
    · exact ⟨char_ne_of_toNat_ne (by decide), char_ne_of_toNat_ne (by decide),
        char_ne_of_toNat_ne (by decide)⟩
    · have hwok := hok w hw
      refine ⟨?_, ?_, ?_⟩ <;> intro heq
      · exact (hwok.2 _ hc'') (heq ▸ (show wordSep '/' = true from rfl))
      · exact (hwok.2 _ hc'') (heq ▸ (show wordSep '"' = true from rfl))
      · exact (hwok.2 _ hc'') (heq ▸ (show wordSep '\'' = true from rfl))

/-- No printed line of a printable form holds a newline. -/
theorem newline_not_mem_printLine {ss : List Stmt} (hss : ∀ s ∈ ss, StmtTextOk s) :
    ∀ l ∈ ss.map (fun s => joinWords (printStmt s)), '\n' ∉ l := by
  intro l hl hnl
  simp only [List.mem_map] at hl
  obtain ⟨s, hs, rfl⟩ := hl
  have hok := (hss s hs).2
  rcases mem_joinWords hnl with hsp | ⟨w, hw, hc'⟩
  · exact char_ne_of_toNat_ne (by decide) hsp
  · exact (hok w hw).2 _ hc' (show wordSep '\n' = true from rfl)

/-- The raw lines of a nonempty printed text are its printed lines. -/
theorem rawLines_printText {ss : List Stmt} (hss : ∀ s ∈ ss, StmtTextOk s) (hne : ss ≠ []) :
    rawLines (printText ss) = ss.map fun s => joinWords (printStmt s) := by
  have hmapne : ss.map (fun s => joinWords (printStmt s)) ≠ [] := by
    cases ss with
    | nil => exact absurd rfl hne
    | cons s ss => exact List.cons_ne_nil _ _
  show splitCharsAll (· == '\n') (stripText 0 (printText ss).toList) = _
  rw [show (printText ss).toList =
      joinLines (ss.map fun s => joinWords (printStmt s)) from String.toList_ofList,
    stripText_zero_id (no_bad_chars_joinLines_print hss),
    splitCharsAll_joinLines hmapne (newline_not_mem_printLine hss)]

/-- The line forms of a nonempty printed text are its forms as atoms. -/
theorem lineForms_printText {ss : List Stmt} (hss : ∀ s ∈ ss, StmtTextOk s) (hne : ss ≠ []) :
    lineForms (printText ss) = ss.map LineForm.atom := by
  show (rawLines (printText ss)).map classifyLine = _
  rw [rawLines_printText hss hne, List.map_map]
  exact List.map_congr_left (fun s hs => classifyLine_printStmt (hss s hs))

/-- A word of a printed line is no separator of `wordsOf`. -/
theorem not_sep_of_not_wordSep {c : Char} (h : ¬ wordSep c) : ¬ isSepChar c := by
  intro hs
  cases hw : isWordChar c with
  | false =>
    have hweq : wordSep c = !isWordChar c := rfl
    exact h (by simp only [hweq, hw, Bool.not_false])
  | true =>
    simp only [isSepChar, hw, Bool.not_true, Bool.false_and] at hs
    exact Bool.false_ne_true hs

/-- `wordsOf` of a printed line is the printed word list. -/
theorem wordsOf_printStmt {s : Stmt} (hs : StmtTextOk s) :
    wordsOf (joinWords (printStmt s)) = printStmt s :=
  splitChars_joinWords_gen (show isSepChar ' ' = true from rfl)
    (fun w hw => ⟨(hs.2 w hw).1, fun c hc => not_sep_of_not_wordSep ((hs.2 w hw).2 c hc)⟩)

/-- A printed line whose head word is nonempty is nonempty. -/
theorem isEmpty_false_of_mem_joinWords {ws : List (List Char)} {c : Char}
    (hc : c ∈ joinWords ws) : (joinWords ws).isEmpty = false := by
  cases h2 : joinWords ws with
  | nil =>
    rw [h2] at hc
    simp only [List.not_mem_nil] at hc
  | cons c t => rfl

/-- The character `s` stands in the printed sending line. -/
theorem mem_p0SendLine : 's' ∈ p0SendLine := by
  have hj : p0SendLine =
      "send".toList ++ (' ' :: joinWords (printStmt p0Send).tail) := by
    simp only [p0SendLine, p0Send, printStmt, List.tail_cons, joinWords, List.isEmpty_cons,
      Bool.false_eq_true, ite_false, optSuffix]
  rw [hj]
  exact List.mem_append_left _ List.mem_cons_self

/-- The character `j` stands in the printed jump line. -/
theorem mem_p0JumpLine : 'j' ∈ p0JumpLine := by
  have hj : p0JumpLine =
      "jump".toList ++ (' ' :: joinWords (printStmt (.jump p0D.length)).tail) := by
    simp only [p0JumpLine, printStmt, List.tail_cons, joinWords, List.isEmpty_cons,
      Bool.false_eq_true, ite_false]
  rw [hj]
  exact List.mem_append_left _ List.mem_cons_self

/-- The printed sending line is nonempty. -/
theorem p0SendLine_isEmpty : p0SendLine.isEmpty = false :=
  isEmpty_false_of_mem_joinWords mem_p0SendLine

/-- The printed jump line is nonempty. -/
theorem p0JumpLine_isEmpty : p0JumpLine.isEmpty = false :=
  isEmpty_false_of_mem_joinWords mem_p0JumpLine

/-- The head word `send` is not `declare` (their lengths differ). -/
theorem beq_send_declare_false : ("send".toList == "declare".toList) = false := by
  cases h : "send".toList == "declare".toList with
  | false => rfl
  | true =>
    have hne := beq_iff_eq.mp h
    have hl := congrArg List.length hne
    change (4 : Nat) = 7 at hl
    exact absurd hl (by omega)

/-- The head word `jump` is not `declare` (their lengths differ). -/
theorem beq_jump_declare_false : ("jump".toList == "declare".toList) = false := by
  cases h : "jump".toList == "declare".toList with
  | false => rfl
  | true =>
    have hne := beq_iff_eq.mp h
    have hl := congrArg List.length hne
    change (4 : Nat) = 7 at hl
    exact absurd hl (by omega)

/-- The sending line is no header line: its head word is not `declare`. -/
theorem headerLine_p0SendLine : headerLine p0SendLine = false := by
  have hno : p0SendLine.contains '=' = false :=
    contains_printStmt_false stmtTextOk_p0Send (c := '=') rfl
      (char_ne_of_toNat_ne (by decide))
  have hhead : isAssignHead p0SendLine = false := by
    simp only [isAssignHead, hno, Bool.false_and]
  have hwords : wordsOf p0SendLine = printStmt p0Send := wordsOf_printStmt stmtTextOk_p0Send
  simp only [headerLine, hhead, ↓reduceIte, hwords, p0Send, printStmt, optSuffix,
    beq_send_declare_false, Bool.false_and, Bool.false_eq_true, ite_false]

/-- The jump line is no header line: its head word is not `declare`. -/
theorem headerLine_p0JumpLine : headerLine p0JumpLine = false := by
  have hno : p0JumpLine.contains '=' = false :=
    contains_printStmt_false stmtTextOk_p0Jump (c := '=') rfl
      (char_ne_of_toNat_ne (by decide))
  have hhead : isAssignHead p0JumpLine = false := by
    simp only [isAssignHead, hno, Bool.false_and]
  have hwords : wordsOf p0JumpLine = printStmt (.jump p0D.length) :=
    wordsOf_printStmt stmtTextOk_p0Jump
  simp only [headerLine, hhead, ↓reduceIte, hwords, printStmt, beq_jump_declare_false,
    Bool.false_and, Bool.false_eq_true, ite_false]

/- The text, header and declaration facts of `p0` itself (its header selects rows
   `7`, `3` and `18`) are in `M1.TextOf`, where the printed-text transport for a
   header/body text lives. -/

end Gabbro.Core.Goal
