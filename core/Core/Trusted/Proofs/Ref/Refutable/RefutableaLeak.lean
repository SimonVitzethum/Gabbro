module

public import Core.Trusted.Proofs.Ref.NonEmpty2

/-!
  Leak freedom is refutable and independent: there is a run that violates exactly it while every
  other guarantee of `RunGuarantees` holds for the same run.
-/

@[expose] public section

namespace Gabbro.Core.Ref

theorem LeakFree_refutable : ∃ init run, ¬ LeakFree init run :=
  refLeakFreeViolated

/-- Leak freedom is independent: allocating and then ending the context without freeing violates
    it, while every other guarantee holds for the same run. -/
theorem LeakFree_independent :
    ∃ init run, ¬ LeakFree init run ∧ MemorySafe init run ∧ ToctouFree init run ∧
      NoDownFlow init run ∧ CryptoHygienic init run ∧ Erasure init run ∧
      Confinement init run ∧ LockDiscipline init run ∧ AskProvenance init run ∧
      DevicePhase init run ∧ ActiveOnly init run ∧ CrashConsistent init run ∧
      ConstTime 7 init run ∧ BarrierComplete init run ∧ RightsOnlyShrink init run ∧
      JumpDeclared init run ∧ ErasureOrder init run ∧
      RaceFree init run ∧ BudgetsMet (fun _ => none) init run := by
  let allocStep : Step := .alloc 0 7 1 0 .data 0 0
  let endStep : Step := .endCtx 0
  let cap : Cap := { loc := 7, gen := 0, write := true }
  let cell : Cell :=
    { size := 1, owner := 0, gen := 0, label := 0, kind := .data, purpose := 0, state := .live }
  let init : State := State.empty (fun _ => 0)
  refine ⟨init, [allocStep, endStep], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 := h 1 endStep rfl
    simp only [leakFreeAt] at h1
    have hcap : cap ∈ (init.after [allocStep]).held 0 := by
      change cap ∈ [cap]
      simp only [List.mem_cons]
      left
      trivial
    have hne := h1 cap hcap cell (by rfl) (by rfl)
    exact hne rfl
  · apply allSteps_double_of
    · intro b x hm hl
      change none = some x at hm
      cases hm
    · trivial
  · exact allSteps_double_of init allocStep endStep trivial trivial
  · exact allSteps_double_of init allocStep endStep trivial trivial
  · exact allSteps_double_of init allocStep endStep trivial trivial
  · exact allSteps_double_of init allocStep endStep trivial trivial
  · exact allSteps_double_of init allocStep endStep trivial trivial
  · exact allSteps_double_of init allocStep endStep trivial trivial
  · exact allSteps_double_of init allocStep endStep trivial trivial
  · exact allSteps_double_of init allocStep endStep trivial trivial
  · exact allSteps_double_of init allocStep endStep rfl rfl
  · exact allSteps_double_of init allocStep endStep trivial trivial
  · exact allSteps_double_of init allocStep endStep trivial trivial
  · exact allSteps_double_of init allocStep endStep trivial trivial
  · exact allSteps_double_of init allocStep endStep trivial trivial
  · exact allSteps_double_of init allocStep endStep trivial trivial
  · exact allSteps_double_of init allocStep endStep trivial trivial
  · exact raceFree_of_length (Nat.le_of_ble_eq_true rfl)
  · exact budgetsMet_none

end Gabbro.Core.Ref
