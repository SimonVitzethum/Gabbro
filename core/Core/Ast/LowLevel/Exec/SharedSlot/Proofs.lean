module

public import Core.Ast.LowLevel.Exec.SharedSlot.Obligations

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.SharedSlot

theorem sharedSlot_print : SharedSlotPrintAussage := by
  intro form tree
  cases tree <;> rfl

theorem sharedSlot_elaborate : SharedSlotElaborateAussage := by
  intro form tree scope op helab
  cases tree with
  | copyFromShared ring slot count into elseHandler =>
      cases hr : scope.ring ring with
      | none =>
          simp only [elaborateSharedSlot, hr] at helab
          cases helab
      | some r =>
          cases hb : scope.buffer into with
          | none =>
              simp only [elaborateSharedSlot, hr, hb] at helab
              cases helab
          | some b =>
              cases hh : scope.handler elseHandler with
              | none =>
                  simp only [elaborateSharedSlot, hr, hb, hh] at helab
                  cases helab
              | some h =>
                  simp only [elaborateSharedSlot, hr, hb, hh] at helab
                  cases helab
                  exact ⟨r, b, h, hr, hb, hh, rfl⟩
  | copyToShared source ring slot count elseHandler =>
      cases hf : scope.buffer source with
      | none =>
          simp only [elaborateSharedSlot, hf] at helab
          cases helab
      | some src =>
          cases hr : scope.ring ring with
          | none =>
              simp only [elaborateSharedSlot, hf, hr] at helab
              cases helab
          | some r =>
              cases hh : scope.handler elseHandler with
              | none =>
                  simp only [elaborateSharedSlot, hf, hr, hh] at helab
                  cases helab
              | some h =>
                  simp only [elaborateSharedSlot, hf, hr, hh] at helab
                  cases helab
                  exact ⟨src, r, h, hf, hr, hh, rfl⟩

theorem sharedSlot_admissible : SharedSlotAdmissibleAussage := by
  constructor
  · intro s ring slot count buffer h
    exact (sharedSlotAdmissible_iff s ring slot count buffer).1 h
  · intro s ring slot count buffer h
    exact (sharedSlotAdmissible_iff s ring slot count buffer).2 h

theorem sharedSlot_else : SharedSlotElseAussage := by
  intro direction s ring slot count buffer handler h
  unfold evaluateSharedSlot
  simp only [h, if_true]

theorem sharedSlot_copied : SharedSlotCopiedAussage := by
  intro direction s ring slot count buffer handler h
  unfold evaluateSharedSlot
  simp only [h, Bool.true_eq_false, if_false]

theorem sharedSlot_never_halt : SharedSlotNeverHaltAussage := by
  intro op s outcome heval
  cases outcome with
  | mk st res =>
      cases res <;> rfl

theorem sharedSlot_frame : SharedSlotFrameAussage := by
  intro direction s ring slot count buffer handler outcome heval
  unfold evaluateSharedSlot at heval
  by_cases h : sharedSlotAdmissible s ring slot count buffer = false
  · simp only [h, if_true] at heval
    cases heval
    exact ⟨rfl, rfl⟩
  · simp only [h, if_false] at heval
    cases heval
    exact ⟨rfl, rfl⟩

theorem sharedSlot_test_admissible :
    sharedSlotAdmissible
      ({ rings := [0], slotCounts := [(0, 0, 8)], buffers := [0], sharedBytes := 16 } :
        SharedSlotState) 0 0 4 0 = true := by
  apply (sharedSlotAdmissible_iff
    ({ rings := [0], slotCounts := [(0, 0, 8)], buffers := [0], sharedBytes := 16 } :
      SharedSlotState) 0 0 4 0).2
  refine ⟨8, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [slotLength, List.find?_cons, List.find?_nil, beq_self, Bool.and_self]
  · simp only [List.contains_cons, beq_self, Bool.true_or]
  · simp only [List.contains_cons, beq_self, Bool.true_or]
  · omega
  · omega
  · simp only [Prod.mk.injEq, Nat.zero_eq, false_and, List.not_mem_nil, Bool.not_false]

theorem copyFromShared_satisfiable : CopyFromSharedSatisfiableAussage := by
  let s : SharedSlotState :=
    { rings := [0], slotCounts := [(0, 0, 8)], buffers := [0], sharedBytes := 16 }
  let op : SharedSlotInstruction := .copy .fromShared 0 0 4 0 0
  let outcome : SharedSlotState × SharedSlotResult :=
    ({ s with pc := s.pc + 1, consumed := (0, 0) :: s.consumed }, .copied 4)
  refine ⟨op, s, outcome, rfl, ?_, rfl⟩
  have hcop := sharedSlot_copied .fromShared s 0 0 4 0 0 (by
    simpa only [s] using sharedSlot_test_admissible)
  simpa only [SharedSlotInstruction.evaluate, op, outcome] using hcop

theorem copyToShared_satisfiable : CopyToSharedSatisfiableAussage := by
  let s : SharedSlotState :=
    { rings := [0], slotCounts := [(0, 0, 8)], buffers := [0], sharedBytes := 16 }
  let op : SharedSlotInstruction := .copy .toShared 0 0 4 0 0
  let outcome : SharedSlotState × SharedSlotResult :=
    ({ s with pc := s.pc + 1, consumed := (0, 0) :: s.consumed }, .copied 4)
  refine ⟨op, s, outcome, rfl, ?_, rfl⟩
  have hcop := sharedSlot_copied .toShared s 0 0 4 0 0 (by
    simpa only [s] using sharedSlot_test_admissible)
  simpa only [SharedSlotInstruction.evaluate, op, outcome] using hcop

end Gabbro.Core.Ast.LowLevel.SharedSlot
