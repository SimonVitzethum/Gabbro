module

public import Core.Ast.LowLevel.Exec.CoreLocal.PerCore.Obligations

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.PerCore

theorem perCore_print : PerCorePrintAussage := by
  intro form tree
  exact perCore_production_print tree

theorem perCore_elaborate : PerCoreElaborateAussage := by
  intro form tree scope op helab
  cases tree with
  | declare name bytes elseHandler =>
      cases hs : scope.slot name with
      | none =>
          simp only [elaboratePerCore, hs] at helab
          cases helab
      | some slot =>
          cases hh : scope.handler elseHandler with
          | none =>
              simp only [elaboratePerCore, hs, hh] at helab
              cases helab
          | some handler =>
              simp only [elaboratePerCore, hs, hh] at helab
              cases helab
              exact ⟨slot, handler, hs, hh, rfl⟩

theorem perCore_admissible : PerCoreAdmissibleAussage := by
  constructor
  · intro s slot bytes h
    exact (perCoreAdmissible_iff s slot bytes).1 h
  · intro s slot bytes h
    exact (perCoreAdmissible_iff s slot bytes).2 h

theorem perCore_else : PerCoreElseAussage := by
  intro s slot bytes handler h
  unfold evaluatePerCore
  simp only [h, if_true]

theorem perCore_install : PerCoreInstallAussage := by
  intro s slot bytes handler outcome heval hdecl
  unfold evaluatePerCore at heval
  by_cases h : perCoreAdmissible s slot bytes = false
  · simp only [h, if_true] at heval
    cases heval
    cases hdecl
  · simp only [h, Bool.true_eq_false, if_false] at heval
    cases heval
    refine ⟨?_, ?_, ?_, rfl, rfl, rfl⟩
    · intro core hc
      simp only [perCoreCell, installCells, beq_self_eq_true, hc, and_true, if_true]
    · simp only [List.contains_cons, beq_self_eq_true, Bool.true_or]
    · simp only [slotSize, List.find?_cons, beq_self_eq_true, if_true]

theorem perCore_isolation : PerCoreIsolationAussage := by
  intro s slot core₁ core₂ value hneq
  have hne : (slot, core₂) ≠ (slot, core₁) := by
    intro hp
    have hc : core₂ = core₁ := congrArg Prod.snd hp
    exact hneq hc.symm
  simp only [perCoreCell, perCoreStore]
  rw [if_neg hne]

theorem perCore_own_access : PerCoreOwnAccessAussage := by
  intro s slot core value
  simp only [perCoreLoad, perCoreStore, perCoreCell, if_pos]

theorem perCore_satisfiable : PerCoreSatisfiableAussage := by
  let s : PerCoreState := { coreCount := 2, core := 0 }
  let outcome : PerCoreState × PerCoreResult :=
    ({ s with
      pc := s.pc + 1
      slots := 0 :: s.slots
      sizes := (0, 4) :: s.sizes
      cells := installCells s.coreCount 0 }, .declared)
  have hadm : perCoreAdmissible s 0 4 = true := by
    unfold perCoreAdmissible
    simp only [decide_eq_true_eq, s]
    refine ⟨?_, ?_, ?_, ?_⟩
    · omega
    · omega
    · omega
    · rfl
  refine ⟨.declare 0 4 0, s, outcome, rfl, rfl, rfl, ?_, rfl, ?_⟩
  · simp only [evaluatePerCore, hadm, Bool.true_eq_false, if_false, outcome]
  · intro core hc
    simp only [outcome, perCoreCell, installCells, beq_self_eq_true, hc, and_true, if_true]

end Gabbro.Core.Ast.LowLevel.PerCore
