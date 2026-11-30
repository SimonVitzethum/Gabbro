module

public import Core.Ast.LowLevel.Accel.Dispatch.Obligations

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.AccelDispatch

theorem accelDispatch_print : AccelDispatchPrintAussage := by
  intro form tree
  exact accelDispatch_production_print tree

theorem accelDispatch_elaborate : AccelDispatchElaborateAussage := by
  intro form tree scope op helab
  cases tree with
  | launch device code args fence target elseHandler =>
      cases hd : scope.device device with
      | none =>
          simp only [elaborateAccelDispatch, hd] at helab
          cases helab
      | some d =>
          cases hc : scope.code code with
          | none =>
              simp only [elaborateAccelDispatch, hd, hc] at helab
              cases helab
          | some c =>
              cases ha : scope.argument args with
              | none =>
                  simp only [elaborateAccelDispatch, hd, hc, ha] at helab
                  cases helab
              | some a =>
                  cases hf : scope.fence fence with
                  | none =>
                      simp only [elaborateAccelDispatch, hd, hc, ha, hf] at helab
                      cases helab
                  | some f =>
                      cases hh : scope.handler elseHandler with
                      | none =>
                          simp only [elaborateAccelDispatch, hd, hc, ha, hf, hh] at helab
                          cases helab
                      | some h =>
                          simp only [elaborateAccelDispatch, hd, hc, ha, hf, hh] at helab
                          cases helab
                          exact ⟨d, c, a, f, h, hd, hc, ha, hf, hh, rfl⟩

theorem accelDispatch_admissible : AccelDispatchAdmissibleAussage := by
  constructor
  · intro s device code args h
    exact (dispatchAdmissible_iff s device code args).1 h
  · intro s device code args h
    exact (dispatchAdmissible_iff s device code args).2 h

theorem accelDispatch_else : AccelDispatchElseAussage := by
  intro s device code args fence handler h
  unfold evaluateLaunch
  simp only [h, if_true]

theorem accelDispatch_mismatch : DispatchMismatchAussage := by
  intro s device code args fence handler c a hpair hkernel
  unfold evaluateLaunch
  have hbad : dispatchAdmissible s device code args = false := by
    rw [dispatchAdmissible_iff]
    intro ⟨c', a', hp, _, hk, _, _⟩
    rw [hpair] at hp
    cases hp
    exact hkernel rfl
  simp only [hbad, if_true]

theorem accelDispatch_typed : AccelDispatchTypedAussage := by
  intro s device code args fence handler next entry hprior heval
  unfold evaluateLaunch at heval
  cases hb : dispatchAdmissible s device code args with
  | false =>
      simp only [hb, if_true] at heval
      cases heval
  | true =>
      simp only [hb, Bool.true_eq_false, if_false] at heval
      cases heval
      obtain ⟨c, a, hpair, hdev, hkernel, hcode, hargs⟩ :=
        (dispatchAdmissible_iff s device code args).1 hb
      obtain ⟨hc, ha⟩ := typedPair_getD hpair
      rw [hc, ha]
      refine ⟨⟨hkernel, hcode, hargs⟩, ?_, ?_⟩
      · simp only [List.mem_cons]
        exact Or.inl rfl
      · intro e hmem
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hmem
        · exact ⟨hkernel, hcode, hargs⟩
        · exact hprior e hmem

theorem accelDispatch_completion : AccelDispatchCompletionAussage := by
  intro s device handler next entry heval
  unfold evaluateCompletion at heval
  cases hfind : s.submitted.find? (fun e => e.device == device) with
  | none =>
      simp only [hfind] at heval
      cases heval
  | some found =>
      simp only [hfind] at heval
      cases hready : s.completionAnswer = true ∧ s.fenceValue ≥ found.fence with
      | false =>
          cases hb : s.budget = 0 with
          | false =>
              simp only [hready, hb, if_false] at heval
              cases heval
          | true =>
              simp only [hready, hb, if_false, if_true] at heval
              cases heval
      | true =>
          simp only [hready, if_true] at heval
          cases heval
          refine ⟨List.mem_of_find?_eq_some hfind, ?_, hready.2, ?_⟩
          · exact beq_iff_eq.mp (List.find?_some hfind)
          · simp only [List.mem_cons]
            exact Or.inl rfl

theorem accelDispatch_budget : AccelDispatchBudgetAussage := by
  intro s device handler next hbudget heval
  unfold evaluateCompletion at heval
  cases hfind : s.submitted.find? (fun e => e.device == device) with
  | none =>
      simp only [hfind] at heval
      cases heval
      exact ⟨rfl, rfl⟩
  | some entry =>
      simp only [hfind] at heval
      cases hready : s.completionAnswer = true ∧ s.fenceValue ≥ entry.fence with
      | false =>
          simp only [hready, hbudget, if_false, if_true] at heval
          cases heval
          exact ⟨rfl, rfl⟩
      | true =>
          simp only [hready, if_true] at heval
          cases heval
          cases hbudget

theorem accelDispatch_satisfiable : AccelDispatchSatisfiableAussage := by
  let s : AccelDispatchState :=
    { layout := 2, devices := [0], codes := [⟨0, 2⟩], argumentRecords := [⟨0, 2⟩]
      fenceValue := 5, completionAnswer := true, budget := 1 }
  have hadm : dispatchAdmissible s 0 0 0 = true := by decide
  let next : AccelDispatchState :=
    { s with pc := s.pc + 1, submitted := [⟨0, ⟨0, 2⟩, ⟨0, 2⟩, 3⟩] }
  let next2 : AccelDispatchState :=
    { next with pc := next.pc + 1, submitted := [], completed := [⟨0, ⟨0, 2⟩, ⟨0, 2⟩, 3⟩] }
  refine ⟨.launch 0 0 0 3 0, s, next, next2, ⟨0, ⟨0, 2⟩, ⟨0, 2⟩, 3⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · simp only [evaluateLaunch, hadm, Bool.true_eq_false, if_false, next, s,
      List.getElem?_cons_zero, Option.getD_some]
  · exact ⟨rfl, rfl, rfl⟩
  · simp only [evaluateCompletion, next, List.find?_cons, beq_self_eq_true, if_true,
      Nat.reduceLE, Bool.true_eq_false, if_false, next2, List.filter_cons_of_neg,
      beq_self_eq_true, Bool.not_eq_true, List.filter_nil]

end Gabbro.Core.Ast.LowLevel.AccelDispatch
