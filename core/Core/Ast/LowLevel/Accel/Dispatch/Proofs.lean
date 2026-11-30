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
  have hnotTrue : dispatchAdmissible s device code args ≠ true := by
    intro ht
    obtain ⟨c', a', hp, _, hk, _, _⟩ := (dispatchAdmissible_iff s device code args).1 ht
    rw [hpair] at hp
    cases hp
    exact hkernel hk
  have hbad : dispatchAdmissible s device code args = false := by
    cases hb : dispatchAdmissible s device code args with
    | false => rfl
    | true => exact (hnotTrue hb).elim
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
        exact Or.inl True.intro
      · intro e hmem
        change e ∈ ({ device := device, code := c, args := a, fence := fence } :: s.submitted) at hmem
        change typedEntry s.layout e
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
      by_cases hready : s.completionAnswer = true ∧ s.fenceValue ≥ found.fence
      · simp only [hready, if_true] at heval
        cases heval
        refine ⟨List.mem_of_find?_eq_some hfind, ?_, hready.2, ?_⟩
        · exact beq_iff_eq.mp (List.find?_some (p := fun e : DispatchEntry => e.device == device) hfind)
        · simp only [List.mem_cons]
          exact Or.inl True.intro
      · by_cases hb : s.budget = 0
        · simp only [hready, hb, if_false, if_true] at heval
          cases heval
        · simp only [hready, hb, if_false] at heval
          cases heval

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
      by_cases hready : s.completionAnswer = true ∧ s.fenceValue ≥ entry.fence
      · simp only [hready, if_true] at heval
        cases heval
      · simp only [hready, hbudget, if_false, if_true] at heval
        cases heval
        exact ⟨rfl, rfl⟩

theorem accelDispatch_satisfiable : AccelDispatchSatisfiableAussage := by
  let s : AccelDispatchState :=
    { layout := 2, devices := [0], codes := [⟨0, 2⟩], argumentRecords := [⟨0, 2⟩]
      fenceValue := 5, completionAnswer := true, budget := 1 }
  have hadm : dispatchAdmissible s 0 0 0 = true := by
    unfold dispatchAdmissible typedPair
    simp only [s, List.getElem?_cons_zero, List.getElem?_nil, decide_eq_true_eq,
      List.contains_cons, beq_self_eq_true, Bool.true_or, and_self, reduceCtorEq]
  let entry : DispatchEntry := ⟨0, ⟨0, 2⟩, ⟨0, 2⟩, 3⟩
  let next : AccelDispatchState := { s with pc := s.pc + 1, submitted := [entry] }
  let next2 : AccelDispatchState :=
    { next with pc := next.pc + 1, submitted := [], completed := [entry] }
  refine ⟨.launch 0 0 0 3 0, s, next, next2, entry,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · simp only [evaluateLaunch, hadm, Bool.true_eq_false, if_false, next, entry, s,
      List.getElem?_cons_zero, Option.getD_some]
  · exact ⟨rfl, rfl, rfl⟩
  · have hready : s.completionAnswer = true ∧ s.fenceValue ≥ 3 := by
      constructor
      · rfl
      · change 5 ≥ 3
        decide
    have hne : ((0 : Nat) != 0) = false := bne_self_eq_false 0
    simp only [evaluateCompletion, next, entry, List.find?_cons, beq_self_eq_true,
      hready, and_true, if_true, next2, List.filter_cons, hne,
      Bool.false_eq_true, if_false, List.filter_nil, s]

end Gabbro.Core.Ast.LowLevel.AccelDispatch
