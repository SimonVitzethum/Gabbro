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
    ∃ init run, ¬ CryptoHygienic init run ∧ MemorySafe init run ∧ ToctouFree init run ∧
      LeakFree init run ∧ NoDownFlow init run ∧ Erasure init run ∧
      Confinement init run ∧ LockDiscipline init run ∧ AskProvenance init run ∧
      DevicePhase init run ∧ ActiveOnly init run ∧ CrashConsistent init run ∧
      ConstTime 7 init run ∧ BarrierComplete init run ∧ RightsOnlyShrink init run ∧
      JumpDeclared init run ∧ ErasureOrder init run ∧
      RaceFree init run ∧ BudgetsMet (fun _ => none) init run := by
  let allocStep : Step := .alloc 0 7 1 1 .key 0 0
  let cap : Cap := { loc := 7, gen := 0, write := true }
  let ev : Event := { ctx := 0, kind := .write, loc := 7, order := .na, value := 0, rf := none }
  let accessStep : Step := .access 0 cap ev none 0
  let init : State := State.empty (fun _ => 0)
  let keyCell : Cell :=
    { size := 1, owner := 0, gen := 0, label := 1, kind := .key, purpose := 0, state := .live }
  refine ⟨init, [allocStep, accessStep], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 := h 1 accessStep rfl
    simp only [cryptoHygienicAt] at h1
    have hc := h1 keyCell (by rfl)
    exact hc rfl
  · apply allSteps_double_of
    · intro b x hm hl
      change none = some x at hm
      cases hm
    · constructor
      · constructor
        · change cap ∈ [cap]
          simp only [List.mem_cons]
          left
          trivial
        · exact ⟨keyCell, rfl, rfl, rfl⟩
      · refine ⟨keyCell, rfl, by decide, by decide, ?_⟩
        intro hwrite
        rfl
  · exact allSteps_double_of init allocStep accessStep trivial trivial
  · exact allSteps_double_of init allocStep accessStep trivial trivial
  · exact allSteps_double_of init allocStep accessStep trivial trivial
  · exact allSteps_double_of init allocStep accessStep trivial trivial
  · exact allSteps_double_of init allocStep accessStep trivial trivial
  · exact allSteps_double_of init allocStep accessStep trivial trivial
  · exact allSteps_double_of init allocStep accessStep trivial trivial
  · exact allSteps_double_of init allocStep accessStep trivial trivial
  · exact allSteps_double_of init allocStep accessStep rfl rfl
  · exact allSteps_double_of init allocStep accessStep trivial trivial
  · exact allSteps_double_of init allocStep accessStep trivial trivial
  · exact allSteps_double_of init allocStep accessStep trivial trivial
  · exact allSteps_double_of init allocStep accessStep trivial trivial
  · exact allSteps_double_of init allocStep accessStep trivial trivial
  · exact allSteps_double_of init allocStep accessStep trivial trivial
  · exact raceFree_of_length (Nat.le_of_ble_eq_true rfl)
  · exact budgetsMet_none

end Gabbro.Core.Ref
