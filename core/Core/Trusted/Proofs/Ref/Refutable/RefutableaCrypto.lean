module

public import Core.Trusted.Proofs.Ref.NonEmpty2

/-!
  Cryptographic hygiene is refutable and independent: there is a run that violates exactly it while
  every other guarantee of `RunGuarantees` holds for the same run.
-/

@[expose] public section

namespace Gabbro.Core.Ref

theorem CryptoHygienic_refutable : ∃ init run, ¬ CryptoHygienic init run :=
  refCryptoHygienicViolated

/-- Cryptographic hygiene is independent: reading a key cell as data violates it, while every
    other guarantee (including memory safety, since the handle is usable) holds for the same run. -/
theorem CryptoHygienic_independent :
    ∃ init run, ¬ CryptoHygienic init run ∧ MemorySafe init run ∧ ToctouFree init run ∧ LeakFree init run ∧
      NoDownFlow init run ∧ Erasure (fun _ => false) init run ∧ Confinement init run ∧ LockDiscipline init run ∧
      AskProvenance init run ∧ ConstTime (some 7) init run ∧ RaceFree init run ∧
      BudgetsMet (fun _ => none) init run ∧ Required init run ∧ CrashConsistent trivialDecl init run ∧
      ClausesHold init run ∧ BoundsMet trivialDecl init run ∧ Faithful init run := by
  let allocStep : Step := .alloc 0 7 1 1 .key 0 0 (fun off => if off < 1 then some (0, 1) else none) false
  let cap : Cap := { loc := 7, gen := 0, write := true }
  let ev : Event := { ctx := 0, kind := .write, loc := 7, order := .na, value := 0, rf := none, width := 1, ty := 0 }
  let accessStep : Step := .access 0 cap ev none 0
  let init : State := State.empty (fun _ => 0)
  let keyCell : Cell :=
    { size := 1, owner := 0, gen := 0, label := 1, kind := .key, purpose := 0, state := .live,
      layout := fun off => if off < 1 then some (0, 1) else none, exec := false }
  refine ⟨init, [allocStep, accessStep], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 := h.1 1 accessStep rfl
    simp only [cryptoHygienicAt] at h1
    have hc := h1 keyCell rfl
    exact hc rfl
  · apply allSteps_double_of
    · refine ⟨?_, ?_, ?_, fun h => (by cases h), by omega, by show (7 : Nat) + 1 ≤ 2 ^ 64; omega, ?_, fun _ _ hd => (by cases hd)⟩
      · intro b x hm hl
        change none = some x at hm
        cases hm
      · intro x hm
        change none = some x at hm
        cases hm
      · intro off ty w hl
        simp only at hl
        by_cases hoff : off < 1
        · simp only [hoff, ite_true] at hl
          injection hl with hp
          cases hp
          omega
        · simp only [hoff, ite_false] at hl
          cases hl
      · intro off ty w hl
        simp only at hl
        by_cases hoff : off < 1
        · simp only [hoff, ite_true] at hl
          injection hl with hp
          cases hp
          omega
        · simp only [hoff, ite_false] at hl
          cases hl
    · constructor
      · constructor
        · change cap ∈ [cap]
          simp only [List.mem_cons]
          left
          trivial
        · exact ⟨keyCell, rfl, rfl, rfl⟩
      · refine ⟨?_, keyCell, rfl, by decide, by decide, ?_, ?_, ?_⟩
        · show (7 : Nat) < 2 ^ 64
          omega
        · intro hwrite
          rfl
        · rfl
        · intro hwrite
          rfl
  · exact allSteps_double_of init allocStep accessStep trivial (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact allSteps_double_of init allocStep accessStep trivial (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact allSteps_double_of init allocStep accessStep trivial (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact allSteps_double_of init allocStep accessStep trivial (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact allSteps_double_of init allocStep accessStep trivial (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact allSteps_double_of init allocStep accessStep trivial (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact allSteps_double_of init allocStep accessStep trivial (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact allSteps_double_of init allocStep accessStep trivial (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact raceFree_of_length (Nat.le_of_ble_eq_true rfl)
  · exact budgetsMet_none
  · refine ⟨?_, requiredOrdered_of_all rfl⟩
    exact allSteps_double_of init allocStep accessStep trivial (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact allSteps_double_of init allocStep accessStep trivial (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact allSteps_double_of init allocStep accessStep trivial (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact boundsMet_trivial
  · exact allSteps_double_of init allocStep accessStep
      (by first | exact True.intro | exact faithfulAt_access_read rfl rfl rfl | exact faithfulAt_access_write rfl rfl rfl)
      (by first | exact True.intro | exact faithfulAt_access_read rfl rfl rfl | exact faithfulAt_access_write rfl rfl rfl)

end Gabbro.Core.Ref
