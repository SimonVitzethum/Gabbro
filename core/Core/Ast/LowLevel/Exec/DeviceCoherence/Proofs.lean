module

public import Core.Ast.LowLevel.Exec.DeviceCoherence.Obligations

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Exec.DeviceCoherence

theorem coherence_print : CoherencePrintAussage := by
  intro form tree
  exact coherence_production_print tree

theorem coherence_elaborate : CoherenceElaborateAussage := by
  intro form tree scope op helab
  cases tree with
  | coherenceDecl device mode retention elseHandler =>
      cases hd : scope.device device with
      | none =>
          simp only [elaborateCoherence, hd] at helab
          cases helab
      | some d =>
          cases hh : scope.handler elseHandler with
          | none =>
              simp only [elaborateCoherence, hd, hh] at helab
              cases helab
          | some h =>
              simp only [elaborateCoherence, hd, hh] at helab
              cases helab
              exact ⟨d, h, hd, hh, rfl⟩

theorem coherence_admissible : CoherenceAdmissibleAussage := by
  constructor
  · intro s device h
    exact (coherenceAdmissible_iff s device).1 h
  · intro s device h
    exact (coherenceAdmissible_iff s device).2 h

theorem coherence_else : CoherenceElseAussage := by
  intro s device mode retention handler h
  unfold evaluateCoherence
  simp only [h, if_true]

theorem coherence_declared : CoherenceDeclaredAussage := by
  intro s device mode retention handler h
  unfold evaluateCoherence
  simp only [h, Bool.true_eq_false, if_false]
  rfl

theorem coherence_frame : CoherenceFrameAussage := by
  intro s device mode retention handler outcome heval
  unfold evaluateCoherence at heval
  by_cases h : coherenceAdmissible s device = false
  · simp only [h, if_true] at heval
    cases heval
    exact rfl
  · simp only [h, if_false] at heval
    cases heval
    exact rfl

theorem coherence_test_admissible :
    coherenceAdmissible ({ devices := [0] } : CoherenceState) 0 = true := by
  unfold coherenceAdmissible
  simp only [decide_eq_true_eq]
  constructor
  · simp only [List.contains_cons, beq_self_eq_true, Bool.true_or]
  · simp only [declaredCoherence, List.find?_nil]

theorem coherence_satisfiable : CoherenceSatisfiableAussage := by
  let s : CoherenceState := { devices := [0] }
  let op : CoherenceInstruction := .declare 0 .coherent .retained 0
  let outcome : CoherenceState × CoherenceResult :=
    ({ s with
      pc := s.pc + 1,
      declarations := (0, .coherent, .retained) :: s.declarations,
      maintained := 0 :: s.maintained }, .declared .coherent .retained)
  refine ⟨op, s, outcome, rfl, ?_, rfl⟩
  have hadm : coherenceAdmissible s 0 = true := by
    simpa only [s] using coherence_test_admissible
  have hdecl := coherence_declared s 0 .coherent .retained 0 hadm
  simpa only [CoherenceInstruction.evaluate, op, outcome] using hdecl

end Gabbro.Core.Ast.LowLevel.Exec.DeviceCoherence
