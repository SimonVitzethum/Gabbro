module

public import Core.Ast.LowLevel.Exec.CoreLocal.CoreId.Obligations

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.CoreId

theorem coreId_print : CoreIdPrintAussage := by
  intro form tree
  exact coreId_production_print tree

theorem coreId_elaborate : CoreIdElaborateAussage := by
  intro form tree scope op helab
  cases tree with
  | read destination elseHandler =>
      cases hd : scope.destination destination with
      | none =>
          simp only [elaborateCoreId, hd] at helab
          cases helab
      | some d =>
          cases hh : scope.handler elseHandler with
          | none =>
              simp only [elaborateCoreId, hd, hh] at helab
              cases helab
          | some h =>
              simp only [elaborateCoreId, hd, hh] at helab
              cases helab
              exact ⟨d, h, hd, hh, rfl⟩

theorem coreId_admissible : CoreIdAdmissibleAussage := by
  constructor
  · intro s h
    exact (coreIdAdmissible_iff s).1 h
  · intro s h
    exact (coreIdAdmissible_iff s).2 h

theorem coreId_else : CoreIdElseAussage := by
  intro s destination handler h
  unfold evaluateCoreId
  simp only [h, if_true]

theorem coreId_stability : CoreIdStabilityAussage := by
  intro s destination handler next id heval
  unfold evaluateCoreId at heval
  by_cases h : coreIdAdmissible s = false
  · simp only [h, if_true] at heval
    cases heval
  · simp only [h, Bool.true_eq_false, if_false] at heval
    cases heval
    refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
    ·         simp only [bindCoreId, if_pos rfl, if_true]
    · intro value hv
      have hbound : (bindCoreId s destination).werte destination = some s.core := by
        simp only [bindCoreId, if_pos rfl, if_true]
      rw [hbound] at hv
      exact Option.some.inj hv.symm
    · intro slot hneq
      simp only [bindCoreId, hneq, if_false]

theorem coreId_bound : CoreIdBoundAussage := by
  intro s destination value hadm hstable hbound
  have hc := (coreIdAdmissible_iff s).1 hadm
  have hvalue := hstable value hbound
  rw [hvalue]
  exact hc.2

theorem coreId_satisfiable : CoreIdSatisfiableAussage := by
  let s : CoreIdState := { coreCount := 4, core := 2 }
  have hadm : coreIdAdmissible s = true := by
    unfold coreIdAdmissible
    simp only [decide_eq_true_eq, s]
    constructor <;> omega
  refine ⟨.read 0 0, s, (bindCoreId s 0, .read 2), rfl, rfl, rfl, ?_, rfl, ?_⟩
  · simp only [evaluateCoreId, hadm, Bool.true_eq_false, if_false, s]
  · simp only [bindCoreId, s, if_pos rfl, if_true]

end Gabbro.Core.Ast.LowLevel.CoreId
