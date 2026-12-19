module

public import Core.Trusted.Proofs.K3.Text
public import Core.Trusted.Proofs.K3.M1.PrintHeads
public import Core.Trusted.Proofs.Decl.PrintDeclText
public import Core.Trusted.Proofs.Decl.PrintTextTheorems
public import Core.Trusted.Decl.Elaborate
public import Core.Trusted.Runs.Forms
public import Core.Trusted.Proofs.K3.M1.Model.TextOf.TextOfLines

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref

/-!
  The program text `p0` of the model `M0` (and of `M1`): a sending loop behind the three
  header lines selecting catalogue rows `7`, `3` and `18`, proved from the transport above.
-/

/-- The header of `p0`: rows `7` (`reliableCompute`), `3` (`reliable`, no fault envelope
    is declared) and `18` (`imageIntact`) are selected in the text. -/
def p0D : List DeclLine := [.row 7, .row 3, .row 18]

/-- The program text of the model `M0`: the printed sending loop with its selecting header. -/
def p0 : String := M1.printTextOf p0D p0Stmts

theorem p0_ne : p0D.length + p0Stmts.length ≠ 0 := by
  simp only [p0D, p0Stmts, p0Send, List.length_cons, List.length_nil]; omega

theorem p0_declPrintable : ∀ d ∈ p0D, DeclPrintable d := by
  intro d hd
  simp only [p0D, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl <;> exact True.intro

/-- The raw lines of `p0`. -/
theorem p0_rawLines : rawLines p0 =
    (p0D.map fun d => joinWords (printDeclWords d)) ++ [p0SendLine, p0JumpLine] :=
  M1.rawLines_printTextOf p0Stmts_textOk p0_ne

/-- The line forms of `p0`: three bad header lines, then the two body atoms. -/
theorem p0_lineForms : lineForms p0 =
    [.bad, .bad, .bad, .atom p0Send, .atom (.jump 3)] :=
  M1.lineForms_printTextOf p0Stmts_textOk p0_ne

/-- The header of `p0` has length `3`. -/
theorem p0_headerLen : headerLen p0 = 3 :=
  M1.headerLen_printTextOf p0Stmts_textOk p0_ne

/-- The split lines of `p0` (empty pieces dropped) are its printed lines. -/
theorem p0_splitLines : splitChars (· == '\n') (stripText 0 p0.toList) =
    (p0D.map fun d => joinWords (printDeclWords d)) ++ [p0SendLine, p0JumpLine] :=
  M1.splitLines_printTextOf p0Stmts_textOk p0_ne

/-- The header lines of `p0` are its three declaration lines. -/
theorem p0_headerOf : headerOf p0 = p0D.map fun d => joinWords (printDeclWords d) :=
  M1.headerOf_printTextOf p0Stmts_textOk p0_ne

/-- `p0` declares its three selected rows. -/
theorem p0_declsOf : declsOf p0 = [some (DeclLine.row 7), some (DeclLine.row 3),
    some (DeclLine.row 18)] :=
  M1.declsOf_printTextOf p0_declPrintable p0Stmts_textOk p0_ne

/-- The declaration lines of `p0` are its header. -/
theorem p0_declLines : declLines p0 = p0D :=
  M1.declLines_printTextOf p0_declPrintable p0Stmts_textOk p0_ne

/-- The program lines of `p0` are its two printed body lines. -/
theorem p0_progLinesOf : progLinesOf p0 = [p0SendLine, p0JumpLine] :=
  M1.progLinesOf_printTextOf p0Stmts_textOk p0_ne

/-- The text facts of `p0`: its raw lines, its line forms, its header length, its
    declarations and its program lines. -/
theorem p0_text : rawLines p0 =
      (p0D.map fun d => joinWords (printDeclWords d)) ++ [p0SendLine, p0JumpLine] ∧
    lineForms p0 =
      [.bad, .bad, .bad, .atom p0Send, .atom (.jump 3)] ∧ headerLen p0 = 3 ∧
    declsOf p0 = [some (DeclLine.row 7), some (DeclLine.row 3), some (DeclLine.row 18)] ∧
    declLines p0 = p0D ∧
    progLinesOf p0 = [p0SendLine, p0JumpLine] ∧
    headerLine p0SendLine = false ∧ headerLine p0JumpLine = false :=
  ⟨p0_rawLines, p0_lineForms, p0_headerLen, p0_declsOf, p0_declLines, p0_progLinesOf,
    headerLine_p0SendLine, headerLine_p0JumpLine⟩

/-- The declarations `p0` makes: every field stands at its empty default, since its header
    selects rows only. -/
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
  have hdl : declLines p0 = p0D := p0_declLines
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Decl.ofText, hdl, p0D, domainsOfText, labelOfText, durableOfText, List.foldl_cons,
      List.foldl_nil, List.any_cons, List.any_nil, List.all_cons, List.all_nil, List.filterMap_cons,
      List.filterMap_nil, Bool.false_or, Bool.or_false, Bool.false_eq_true, ite_false,
      Bool.and_false] <;>
    first
      | exact True.intro
      | (intro _; first | exact True.intro | rfl)
      | (intro _ _; first | exact True.intro | rfl)

/-- The catalogue selections of `p0`: rows `7`, `3`, `18` and `29` (stable hardware, selected for
    every text), the first host contract, no durable region, no devices, the default device base
    and no entries. -/
theorem p0_selections : rowsOfText p0 = [7, 3, 18, 29] ∧ osOfText p0 = 0 ∧
    durableOfText p0 = none ∧
    devicesOfText p0 = [] ∧ deviceBaseOfText p0 = 2 ^ 40 ∧ entriesOfText p0 = [] := by
  have hdl : declLines p0 = p0D := p0_declLines
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [rowsOfText, osOfText, durableOfText, devicesOfText, deviceBaseOfText,
      entriesOfText, hdl, p0D, List.foldl_cons, List.foldl_nil, List.filterMap_cons,
      List.filterMap_nil, List.any_cons, List.any_nil, List.append_nil, List.cons_append, List.nil_append, reduceCtorEq,
      Bool.false_or, Bool.false_eq_true, ↓reduceIte]

end Gabbro.Core.Goal
