module

public import Core.Trusted.Proofs.Ref.NonEmpty2
import Mathlib.Tactic.IntervalCases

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
    ∃ init run, ¬ LeakFree init run ∧ MemorySafe init run ∧ ToctouFree init run ∧ NoDownFlow init run ∧
      CryptoHygienic init run ∧ Erasure (fun _ => false) init run ∧ Confinement init run ∧ LockDiscipline init run ∧
      AskProvenance init run ∧ ConstTime (some 7) init run ∧ RaceFree init run ∧
      BudgetsMet (fun _ => none) init run ∧ Required init run ∧ CrashConsistent trivialDecl init run ∧
      ClausesHold init run ∧ BoundsMet trivialDecl init run ∧ Faithful init run := by
  let allocStep : Step := .alloc 0 7 1 0 .data 0 0 (fun off => if off < 1 then some (0, 1) else none) false
  let endStep : Step := .endCtx 0
  let cap : Cap := { loc := 7, gen := 0, write := true }
  let cell : Cell :=
    { size := 1, owner := 0, gen := 0, label := 0, kind := .data, purpose := 0, state := .live,
      layout := fun off => if off < 1 then some (0, 1) else none, exec := false }
  let init : State := State.empty (fun _ => 0)
  refine ⟨init, [allocStep, endStep], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 := h 1 endStep rfl
    simp only [leakFreeAt] at h1
    have hcap : cap ∈ (init.after [allocStep]).held 0 := by
      change cap ∈ [cap]
      simp only [List.mem_cons]
      left
      trivial
    have hne := h1.1 cap hcap cell rfl (by rfl) rfl
    exact hne rfl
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
    · trivial
  · exact allSteps_double_of init allocStep endStep trivial trivial
  · exact allSteps_double_of init allocStep endStep trivial trivial
  · exact CryptoHygienic.mk_of_allSteps (allSteps_double_of init allocStep endStep trivial trivial) (fun i c key dest hi => by have hlt : i < 2 := (List.getElem?_eq_some_iff.mp hi).1; interval_cases i <;> simp only [allocStep, endStep, List.getElem?_cons_zero, List.getElem?_cons_succ] at hi <;> cases hi)
  · exact allSteps_double_of init allocStep endStep trivial trivial
  · exact allSteps_double_of init allocStep endStep trivial trivial
  · exact allSteps_double_of init allocStep endStep trivial trivial
  · exact allSteps_double_of init allocStep endStep trivial trivial
  · exact allSteps_double_of init allocStep endStep trivial trivial
  · exact raceFree_of_length (Nat.le_of_ble_eq_true rfl)
  · exact budgetsMet_none
  · refine ⟨?_, requiredOrdered_of_all rfl⟩
    exact allSteps_double_of init allocStep endStep trivial trivial
  · exact allSteps_double_of init allocStep endStep trivial trivial
  · exact allSteps_double_of init allocStep endStep trivial trivial
  · exact boundsMet_trivial
  · exact allSteps_double_of init allocStep endStep
      (by first | exact True.intro | exact faithfulAt_access_read rfl rfl rfl | exact faithfulAt_access_write rfl rfl rfl)
      (by first | exact True.intro | exact faithfulAt_access_read rfl rfl rfl | exact faithfulAt_access_write rfl rfl rfl)

end Gabbro.Core.Ref
