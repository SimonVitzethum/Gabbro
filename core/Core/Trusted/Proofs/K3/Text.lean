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

/-- The two forms of `p0`. -/
def p0Stmts : List Stmt := [p0Send, .jump 0]

/-- The program text of the model `M0`: the printed two-line sending loop. -/
def p0 : String := printText p0Stmts

/-- The printed line of the sending form. -/
def p0SendLine : List Char := joinWords (printStmt p0Send)

/-- The printed line of the jump form. -/
def p0JumpLine : List Char := joinWords (printStmt (.jump 0))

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

/-- Every form of `p0` is fit for a printed line. -/
theorem p0Stmts_textOk : ∀ s ∈ p0Stmts, StmtTextOk s := by
  intro s hs
  simp only [p0Stmts, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact stmtTextOk_p0Send
  · exact stmtTextPrintable_jump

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
      "jump".toList ++ (' ' :: joinWords (printStmt (.jump 0)).tail) := by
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
    contains_printStmt_false stmtTextPrintable_jump (c := '=') rfl
      (char_ne_of_toNat_ne (by decide))
  have hhead : isAssignHead p0JumpLine = false := by
    simp only [isAssignHead, hno, Bool.false_and]
  have hwords : wordsOf p0JumpLine = printStmt (.jump 0) :=
    wordsOf_printStmt stmtTextPrintable_jump
  simp only [headerLine, hhead, ↓reduceIte, hwords, printStmt, beq_jump_declare_false,
    Bool.false_and, Bool.false_eq_true, ite_false]

/-- The raw lines of `p0`. -/
theorem p0_rawLines : rawLines p0 = [p0SendLine, p0JumpLine] :=
  rawLines_printText p0Stmts_textOk (List.cons_ne_nil _ _)

/-- The line forms of `p0`: two atoms, no trailing empty line (the printed text has no
    trailing newline). -/
theorem p0_lineForms : lineForms p0 = [.atom p0Send, .atom (.jump 0)] :=
  lineForms_printText p0Stmts_textOk (List.cons_ne_nil _ _)

/-- The header of `p0` is empty, so it has no header length. -/
theorem p0_headerLen : headerLen p0 = 0 := by
  simp only [headerLen, p0_rawLines, headerLine_p0SendLine, List.takeWhile_cons,
    Bool.false_eq_true, ↓reduceIte, List.length_nil]

/-- The split lines of `p0` (empty pieces dropped) are its two printed lines. -/
theorem p0_splitLines :
    splitChars (· == '\n') (stripText 0 p0.toList) = [p0SendLine, p0JumpLine] := by
  have hfilter : splitChars (· == '\n') (stripText 0 p0.toList) =
      (rawLines p0).filter (fun w => !w.isEmpty) := rfl
  rw [hfilter, p0_rawLines]
  simp only [List.filter_cons, p0SendLine_isEmpty, p0JumpLine_isEmpty, Bool.not_false, ite_true,
    List.filter_nil]

/-- The header lines of `p0` are none. -/
theorem p0_headerOf : headerOf p0 = [] := by
  simp only [headerOf, p0_splitLines, headerLine_p0SendLine, List.takeWhile_cons,
    Bool.false_eq_true, ↓reduceIte]

/-- `p0` declares nothing. -/
theorem p0_declsOf : declsOf p0 = [] := by
  simp only [declsOf, p0_headerOf, List.filterMap_nil]

/-- `p0` has no declaration lines. -/
theorem p0_declLines : declLines p0 = [] := by
  simp only [declLines, p0_declsOf, List.filterMap_nil]

/-- The program lines of `p0` are its two printed lines (its header is empty). -/
theorem p0_progLinesOf : progLinesOf p0 = [p0SendLine, p0JumpLine] := by
  have hprog : progLinesOf p0 = (rawLines p0).dropWhile headerLine := rfl
  rw [hprog, p0_rawLines]
  simp only [List.dropWhile_cons, headerLine_p0SendLine, Bool.false_eq_true, ite_false]

/-- The text facts of `p0`: its raw lines, its two line forms, its empty header, its
    declarations and its program lines. -/
theorem p0_text : rawLines p0 = [p0SendLine, p0JumpLine] ∧
    lineForms p0 = [.atom p0Send, .atom (.jump 0)] ∧ headerLen p0 = 0 ∧
    declsOf p0 = [] ∧ declLines p0 = [] ∧
    progLinesOf p0 = [p0SendLine, p0JumpLine] ∧
    headerLine p0SendLine = false ∧ headerLine p0JumpLine = false := by
  refine ⟨p0_rawLines, p0_lineForms, p0_headerLen, p0_declsOf, p0_declLines, p0_progLinesOf,
    headerLine_p0SendLine, headerLine_p0JumpLine⟩

/-- The declarations `p0` makes: every field stands at its empty default, since it has no
    declaration lines. -/
theorem p0_decl : (∀ c, (Decl.ofText p0).outside c = false) ∧
    (∀ c, (Decl.ofText p0).clearance c = 0) ∧ (∀ d, (Decl.ofText p0).level d = 0) ∧
    (∀ q, (Decl.ofText p0).qlabel q = 0) ∧ (Decl.ofText p0).deterministic = false ∧
    (Decl.ofText p0).faults = none ∧ (∀ q, (Decl.ofText p0).random q = []) ∧
    (Decl.ofText p0).ends = [] ∧ (∀ c, (Decl.ofText p0).terminates c = false) ∧
    (∀ c, (Decl.ofText p0).expected c = none) ∧ (∀ q, (Decl.ofText p0).privacy q = none) ∧
    (∀ q, (Decl.ofText p0).guess q = none) ∧ (∀ ch, (Decl.ofText p0).protocol ch = none) ∧
    (∀ ch, (Decl.ofText p0).session ch = none) ∧ (∀ c, (Decl.ofText p0).reach c = none) ∧
    (∀ d, (Decl.ofText p0).share d = none) ∧
    (∀ d, (Decl.ofText p0).budget d = none) ∧ (∀ d, (Decl.ofText p0).memLimit d = none) ∧
    (∀ l, (Decl.ofText p0).holdLimit l = none) ∧ (Decl.ofText p0).constDuration = none ∧
    (∀ w, (Decl.ofText p0).recover w = true) ∧
    (∀ c ch, (Decl.ofText p0).release c ch = false) ∧
    (∀ d e, (Decl.ofText p0).switches d e = decide (d = e)) ∧
    (∀ c, (Decl.ofText p0).device c = false) ∧ durableOfText p0 = none ∧
    (∀ c, domainsOfText p0 c = 0) ∧ (∀ q, labelOfText p0 q = 0) := by
  have hdl : declLines p0 = [] := p0_declLines
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Decl.ofText, hdl, domainsOfText, labelOfText, durableOfText, List.foldl_nil,
      List.any_nil, List.all_nil, List.filterMap_nil, Bool.false_or, Bool.or_false,
      Bool.false_eq_true, ite_false] <;>
    first
      | exact True.intro
      | (intro _; first | exact True.intro | rfl)
      | (intro _ _; first | exact True.intro | rfl)

/-- The catalogue selections of `p0`: no rows, the first host contract, no durable region,
    no devices, the default device base and no entries. -/
theorem p0_selections : rowsOfText p0 = [] ∧ osOfText p0 = 0 ∧ durableOfText p0 = none ∧
    devicesOfText p0 = [] ∧ deviceBaseOfText p0 = 2 ^ 40 ∧ entriesOfText p0 = [] := by
  have hdl : declLines p0 = [] := p0_declLines
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [rowsOfText, osOfText, durableOfText, devicesOfText, deviceBaseOfText,
      entriesOfText, hdl, List.foldl_nil, List.filterMap_nil]

end Gabbro.Core.Goal
