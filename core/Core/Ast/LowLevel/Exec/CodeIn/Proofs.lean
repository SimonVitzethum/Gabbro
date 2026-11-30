module

public import Core.Ast.LowLevel.Exec.CodeIn.Obligations

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.CodeIn

theorem codeIn_print : CodeInPrintAussage := by
  intro form tree
  exact codeIn_production_print tree

theorem codeIn_elaborate : CodeInElaborateAussage := by
  intro form tree scope op helab
  cases tree with
  | codeIn code state elseHandler =>
      cases hc : scope.codeItem code with
      | none =>
          simp only [elaborateCodeIn, hc] at helab
          cases helab
      | some c =>
          cases hs : scope.state state with
          | none =>
              simp only [elaborateCodeIn, hc, hs] at helab
              cases helab
          | some s =>
              cases hh : scope.handler elseHandler with
              | none =>
                  simp only [elaborateCodeIn, hc, hs, hh] at helab
                  cases helab
              | some h =>
                  simp only [elaborateCodeIn, hc, hs, hh] at helab
                  cases helab
                  exact ⟨c, s, h, hc, hs, hh, rfl⟩

theorem codeIn_admissible : CodeInAdmissibleAussage := by
  constructor
  · intro s code state h
    exact (codeInAdmissible_iff s code state).1 h
  · intro s code state h
    exact (codeInAdmissible_iff s code state).2 h

theorem codeIn_else : CodeInElseAussage := by
  intro s code state handler h
  unfold evaluateCodeIn
  simp only [h, if_true]

theorem codeIn_placed : CodeInPlacedAussage := by
  intro s code state handler h
  unfold evaluateCodeIn
  simp only [h, Bool.true_eq_false, if_false]
  rfl

theorem codeIn_frame : CodeInFrameAussage := by
  intro s code state handler outcome heval
  unfold evaluateCodeIn at heval
  by_cases h : codeInAdmissible s code state = false
  · simp only [h, if_true] at heval
    cases heval
    exact ⟨rfl, rfl⟩
  · simp only [h, if_false] at heval
    cases heval
    exact ⟨rfl, rfl⟩

theorem codeIn_test_admissible :
    codeInAdmissible ({ codeItems := [0], states := [0] } : CodeInState) 0 0 = true := by
  unfold codeInAdmissible
  simp only [decide_eq_true_eq]
  constructor
  · simp only [List.contains_cons, beq_self_eq_true, Bool.true_or]
  constructor
  · simp only [List.contains_cons, beq_self_eq_true, Bool.true_or]
  · simp only [placedIn, List.find?_nil]

theorem codeIn_satisfiable : CodeInSatisfiableAussage := by
  let s : CodeInState := { codeItems := [0], states := [0] }
  let op : CodeInInstruction := .place 0 0 0
  let outcome : CodeInState × CodeInResult :=
    ({ s with pc := s.pc + 1, placed := (0, 0) :: s.placed }, .placed)
  refine ⟨op, s, outcome, rfl, ?_, rfl⟩
  have hadm : codeInAdmissible s 0 0 = true := by
    simpa only [s] using codeIn_test_admissible
  have hplaced := codeIn_placed s 0 0 0 hadm
  simpa only [CodeInInstruction.evaluate, op, outcome] using hplaced

end Gabbro.Core.Ast.LowLevel.CodeIn
