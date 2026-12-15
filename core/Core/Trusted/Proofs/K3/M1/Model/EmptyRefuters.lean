module

public import Core.Trusted.Proofs.K3.M1.Model.DeclRefuters
public import Core.Trusted.Proofs.K3.M1.RefNamed.Continues280
public import Core.Trusted.Proofs.K3.M1.RefNamed.Easy1
public import Core.Trusted.Proofs.K3.M1.RefNamed.Easy2a
public import Core.Trusted.Proofs.K3.M1.RefNamed.FlowA
public import Core.Trusted.Proofs.K3.M1.RefNamed.Site327Text
public import Core.Trusted.Proofs.K3.M1.RefNamed2.Progress277Text

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal.M1.RefNamed

/-!
  The empty-header discharge for `M1` (assignment K3-W16a): the refuter texts with no
  header can only be one of `p0`, `p_inout`, `p_mem`; their line counts separate all
  but `p0`, and the first instruction separates the length-two texts from `p0`.
-/

/-- The raw-line count of a printed header/body text is its line count. -/
theorem rawLines_length_printTextOf {ds : List DeclLine} {ss : List Stmt}
    (hss : ∀ s ∈ ss, StmtTextOk s) (hne : ds.length + ss.length ≠ 0) :
    (rawLines (printTextOf ds ss)).length = ds.length + ss.length := by
  rw [rawLines_printTextOf hss hne, List.length_append, List.length_map, List.length_map]

/-- The first instruction of a headerless printed text is its head form elaborated. -/
theorem instr0_printTextOf_nil {ss : List Stmt}
    (hss : ∀ s ∈ ss, StmtTextOk s) (hne : ([] : List DeclLine).length + ss.length ≠ 0)
    {s : Stmt} (hs : ss[0]? = some s) :
    (elaborateText (printTextOf [] ss)).instr 0 =
      some (elaborateStmt (namedRegs (printTextOf [] ss)) s) := by
  have h := elaborateText_printTextOf_instr hss hne hs
  simpa only [List.length_nil, Nat.zero_add] using h

/-- The line count of `p_inout` is five. -/
theorem rawLines_length_p_inout : (rawLines p_inout).length = 5 := by
  show (rawLines (printTextOf pInoutD pInoutS)).length = 5
  rw [rawLines_length_printTextOf pInout_textOk pInout_ne]
  simp only [pInoutD, pInoutS, inoutBody, List.length_cons, List.length_nil]
  omega

/-- The line count of `p_mem` is eight. -/
theorem rawLines_length_p_mem : (rawLines p_mem).length = 8 := by
  show (rawLines (printTextOf pMemD pMemS)).length = 8
  rw [rawLines_length_printTextOf pMem_textOk pMem_ne]
  simp only [pMemD, pMemS, List.length_cons, List.length_nil]
  omega

/-- The line count of `p0` is two. -/
theorem rawLines_length_p0 : (rawLines p0).length = 2 := by
  rw [p0_rawLines]
  simp only [List.length_cons, List.length_nil]

/-- The first instruction of `p0` is its sending form. -/
theorem p0_instr0 : (elaborateText p0).instr 0 = some (.send 0 0 0 0 false none) := by
  have h0 := p0_code 0 p0Send (by simp only [p0Stmts, List.getElem?_cons_zero])
  simp only [p0Send, elaborateStmt, elaborateOperand, Option.map_none] at h0
  exact h0

/-- The header of `r277` is empty. -/
theorem declLines_r277 : declLines r277 = [] := by
  show declLines (printTextOf [] r277S) = []
  exact declLines_printTextOf (fun d hd => by cases hd) r277_textOk r277_ne

/-- The line count of `r277` is two. -/
theorem rawLines_length_r277 : (rawLines r277).length = 2 := by
  show (rawLines (printTextOf [] r277S)).length = 2
  rw [rawLines_length_printTextOf r277_textOk r277_ne]
  simp only [r277S, List.length_cons, List.length_nil, List.length_nil]

/-- The first instruction of `r277` sets register `0` to `7`. -/
theorem r277_instr0 : (elaborateText r277).instr 0 = some (.const 0 7) := by
  have h0 := instr0_printTextOf_nil r277_textOk r277_ne
    (s := .const (.num 0) 7) (by simp only [r277S, List.getElem?_cons_zero])
  simp only [elaborateStmt, elaborateOperand] at h0
  exact h0

/-- `r277` is outside `L`: against `p0` by its first instruction, else by line count. -/
theorem r277_not_mem_L : r277 ∉ L := by
  intro hx
  obtain h | h | h := l_eq_of_declLines_nil hx declLines_r277
  · have hi := congrArg (fun t => (elaborateText t).instr 0) h
    rw [r277_instr0, p0_instr0] at hi
    simp only [Option.some.injEq, reduceCtorEq] at hi
  · have hl := congrArg (fun t => (rawLines t).length) h
    rw [rawLines_length_r277, rawLines_length_p_inout] at hl
    omega
  · have hl := congrArg (fun t => (rawLines t).length) h
    rw [rawLines_length_r277, rawLines_length_p_mem] at hl
    omega

/-- The header of `r280` is empty. -/
theorem declLines_r280 : declLines r280 = [] := by
  show declLines (printTextOf [] r280S) = []
  exact declLines_printTextOf (fun d hd => by cases hd) r280_textOk r280_ne

/-- The line count of `r280` is two. -/
theorem rawLines_length_r280 : (rawLines r280).length = 2 := by
  show (rawLines (printTextOf [] r280S)).length = 2
  rw [rawLines_length_printTextOf r280_textOk r280_ne]
  simp only [r280S, List.length_cons, List.length_nil, List.length_nil]

/-- The first instruction of `r280` sets register `0` to `0`. -/
theorem r280_instr0 : (elaborateText r280).instr 0 = some (.const 0 0) := by
  have h0 := instr0_printTextOf_nil r280_textOk r280_ne
    (s := .const (.num 0) 0) (by simp only [r280S, List.getElem?_cons_zero])
  simp only [elaborateStmt, elaborateOperand] at h0
  exact h0

/-- `r280` is outside `L`: against `p0` by its first instruction, else by line count. -/
theorem r280_not_mem_L : r280 ∉ L := by
  intro hx
  obtain h | h | h := l_eq_of_declLines_nil hx declLines_r280
  · have hi := congrArg (fun t => (elaborateText t).instr 0) h
    rw [r280_instr0, p0_instr0] at hi
    simp only [Option.some.injEq, reduceCtorEq] at hi
  · have hl := congrArg (fun t => (rawLines t).length) h
    rw [rawLines_length_r280, rawLines_length_p_inout] at hl
    omega
  · have hl := congrArg (fun t => (rawLines t).length) h
    rw [rawLines_length_r280, rawLines_length_p_mem] at hl
    omega

/-- The header of `r335` is empty. -/
theorem declLines_r335 : declLines r335 = [] := by
  show declLines (printTextOf [] r335S) = []
  exact declLines_printTextOf (fun d hd => by cases hd) r335_textOk r335_ne

/-- The line count of `r335` is two. -/
theorem rawLines_length_r335 : (rawLines r335).length = 2 := by
  show (rawLines (printTextOf [] r335S)).length = 2
  rw [rawLines_length_printTextOf r335_textOk r335_ne]
  simp only [r335S, List.length_cons, List.length_nil, List.length_nil]

/-- The first instruction of `r335` sets register `0` to `2 ^ 64`. -/
theorem r335_instr0 : (elaborateText r335).instr 0 = some (.const 0 (2 ^ 64)) := by
  have h0 := instr0_printTextOf_nil r335_textOk r335_ne
    (s := .const (.num 0) (2 ^ 64)) (by simp only [r335S, List.getElem?_cons_zero])
  simp only [elaborateStmt, elaborateOperand] at h0
  exact h0

/-- `r335` is outside `L`: against `p0` by its first instruction, else by line count. -/
theorem r335_not_mem_L : r335 ∉ L := by
  intro hx
  obtain h | h | h := l_eq_of_declLines_nil hx declLines_r335
  · have hi := congrArg (fun t => (elaborateText t).instr 0) h
    rw [r335_instr0, p0_instr0] at hi
    simp only [Option.some.injEq, reduceCtorEq] at hi
  · have hl := congrArg (fun t => (rawLines t).length) h
    rw [rawLines_length_r335, rawLines_length_p_inout] at hl
    omega
  · have hl := congrArg (fun t => (rawLines t).length) h
    rw [rawLines_length_r335, rawLines_length_p_mem] at hl
    omega

/-- The header of `r305` is empty. -/
theorem declLines_r305 : declLines r305 = [] := by
  show declLines (printTextOf [] r305S) = []
  exact declLines_printTextOf (fun d hd => by cases hd) r305_textOk r305_ne

/-- The line count of `r305` is two. -/
theorem rawLines_length_r305 : (rawLines r305).length = 2 := by
  show (rawLines (printTextOf [] r305S)).length = 2
  rw [rawLines_length_printTextOf r305_textOk r305_ne]
  simp only [r305S, List.length_cons, List.length_nil, List.length_nil]

/-- The first instruction of `r305` sends with label `1`. -/
theorem r305_instr0 : (elaborateText r305).instr 0 = some (.send 0 0 1 0 false none) := by
  have h0 := instr0_printTextOf_nil r305_textOk r305_ne
    (s := .send (.num 0) (.num 0) 1 0 false none)
    (by simp only [r305S, List.getElem?_cons_zero])
  simp only [elaborateStmt, elaborateOperand, Option.map_none] at h0
  exact h0

/-- `r305` is outside `L`: against `p0` by the label of its first instruction, else by
    line count. -/
theorem r305_not_mem_L : r305 ∉ L := by
  intro hx
  obtain h | h | h := l_eq_of_declLines_nil hx declLines_r305
  · have hi := congrArg (fun t => (elaborateText t).instr 0) h
    rw [r305_instr0, p0_instr0] at hi
    simp only [Option.some.injEq, Instr.send.injEq] at hi
    omega
  · have hl := congrArg (fun t => (rawLines t).length) h
    rw [rawLines_length_r305, rawLines_length_p_inout] at hl
    omega
  · have hl := congrArg (fun t => (rawLines t).length) h
    rw [rawLines_length_r305, rawLines_length_p_mem] at hl
    omega

/-- The header of `r336` is empty. -/
theorem declLines_r336 : declLines r336 = [] := by
  show declLines (printTextOf [] r336S) = []
  exact declLines_printTextOf (fun d hd => by cases hd) r336_textOk r336_ne

/-- The line count of `r336` is one. -/
theorem rawLines_length_r336 : (rawLines r336).length = 1 := by
  show (rawLines (printTextOf [] r336S)).length = 1
  rw [rawLines_length_printTextOf r336_textOk r336_ne]
  simp only [r336S, List.length_cons, List.length_nil, List.length_nil]

/-- `r336` is outside `L` by its single line. -/
theorem r336_not_mem_L : r336 ∉ L := by
  intro hx
  obtain h | h | h := l_eq_of_declLines_nil hx declLines_r336
  · have hl := congrArg (fun t => (rawLines t).length) h
    rw [rawLines_length_r336, rawLines_length_p0] at hl
    omega
  · have hl := congrArg (fun t => (rawLines t).length) h
    rw [rawLines_length_r336, rawLines_length_p_inout] at hl
    omega
  · have hl := congrArg (fun t => (rawLines t).length) h
    rw [rawLines_length_r336, rawLines_length_p_mem] at hl
    omega

/-- The header of `r327` is empty. -/
theorem declLines_r327 : declLines r327 = [] := by
  show declLines (printTextOf [] r327S) = []
  exact declLines_printTextOf (fun d hd => by cases hd) r327_textOk r327_ne

/-- The line count of `r327` is four. -/
theorem rawLines_length_r327 : (rawLines r327).length = 4 := by
  show (rawLines (printTextOf [] r327S)).length = 4
  rw [rawLines_length_printTextOf r327_textOk r327_ne]
  simp only [r327S, List.length_cons, List.length_nil, List.length_nil]
  omega

/-- `r327` is outside `L` by its four lines. -/
theorem r327_not_mem_L : r327 ∉ L := by
  intro hx
  obtain h | h | h := l_eq_of_declLines_nil hx declLines_r327
  · have hl := congrArg (fun t => (rawLines t).length) h
    rw [rawLines_length_r327, rawLines_length_p0] at hl
    omega
  · have hl := congrArg (fun t => (rawLines t).length) h
    rw [rawLines_length_r327, rawLines_length_p_inout] at hl
    omega
  · have hl := congrArg (fun t => (rawLines t).length) h
    rw [rawLines_length_r327, rawLines_length_p_mem] at hl
    omega

/-- The header of the lone literal starter `r345` is empty: its only line has no words
    of a declaration. -/
theorem declLines_r345 : declLines r345 = [] := by
  simp only [r345, declLines, declsOf, headerOf, stripText, splitChars, splitStep,
    headerLine, wordsOf, isAssignHead, List.filterMap_nil]

/-- The line count of `r345` is one. -/
theorem rawLines_length_r345 : (rawLines r345).length = 1 := by
  simp only [r345, rawLines, stripText, splitCharsAll, List.foldr_cons, List.foldr_nil,
    List.length_cons, List.length_nil]

/-- `r345` is outside `L` by its single line. -/
theorem r345_not_mem_L : r345 ∉ L := by
  intro hx
  obtain h | h | h := l_eq_of_declLines_nil hx declLines_r345
  · have hl := congrArg (fun t => (rawLines t).length) h
    rw [rawLines_length_r345, rawLines_length_p0] at hl
    omega
  · have hl := congrArg (fun t => (rawLines t).length) h
    rw [rawLines_length_r345, rawLines_length_p_inout] at hl
    omega
  · have hl := congrArg (fun t => (rawLines t).length) h
    rw [rawLines_length_r345, rawLines_length_p_mem] at hl
    omega

end Gabbro.Core.Goal.M1
