module

public import Core.Trusted.Proofs.Ref.NonEmpty2
import Mathlib.Tactic.IntervalCases

/-!
  Faithful events are refutable and independent: an access event that names another context than the one
  performing the step violates exactly that guarantee, while every other guarantee of `RunGuarantees`
  holds for the same run.
-/

@[expose] public section

namespace Gabbro.Core.Ref

theorem Faithful_refutable : ∃ init run, ¬ Faithful init run :=
  refFaithfulViolated

/-- Faithful events are independent: context 0 writes its own cell through its own handle but reports the
    event as one of context 1. Memory safety, race freedom and every other guarantee hold. -/
theorem Faithful_independent :
    ∃ init run, ¬ Faithful init run ∧ MemorySafe init run ∧ ToctouFree init run ∧ LeakFree init run ∧
      NoDownFlow init run ∧ CryptoHygienic init run ∧ Erasure (fun _ => false) init run ∧ Confinement init run ∧
      LockDiscipline init run ∧ AskProvenance init run ∧ ConstTime (some 7) init run ∧
      RaceFree init run ∧ BudgetsMet (fun _ => none) init run ∧ Required init run ∧
      CrashConsistent trivialDecl init run ∧ ClausesHold init run ∧ BoundsMet trivialDecl init run := by
  let cap : Cap := { loc := 1, gen := 0, write := true }
  let ev : Event := { ctx := 1, kind := .write, loc := 1, order := .na, value := 5, rf := none, width := 1, ty := 0 }
  let allocStep : Step := .alloc 0 1 1 0 .data 0 0 (fun off => if off < 1 then some (0, 1) else none) false
  let accessStep : Step := .access 0 cap ev none 0
  let init : State := State.empty (fun _ => 0)
  let dataCell : Cell :=
    { size := 1, owner := 0, gen := 0, label := 0, kind := .data, purpose := 0, state := .live,
      layout := fun off => if off < 1 then some (0, 1) else none, exec := false }
  refine ⟨init, [allocStep, accessStep], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · intro h
    have h2 := h 1 accessStep rfl
    have hc : (1 : Nat) = 0 := h2.1
    cases hc
  · apply allSteps_double_of
    · refine ⟨?_, ?_, ?_, fun h => (by cases h), by omega, by show (1 : Nat) + 1 ≤ 2 ^ 64; omega, ?_, fun _ _ hd => (by cases hd)⟩
      · intro b cell hmem hlive
        change none = some cell at hmem
        cases hmem
      · intro cell hmem
        change none = some cell at hmem
        cases hmem
      · intro off ty w hl
        simp only at hl
        by_cases hoff : off < 1
        · simp only [hoff, ite_true] at hl
          injection hl with hp
          cases hp
          omega
        · simp only [hoff, Nat.lt_irrefl, ite_false] at hl
          cases hl
      · intro off ty w hl
        simp only at hl
        by_cases hoff : off < 1
        · simp only [hoff, ite_true] at hl
          injection hl with hp
          cases hp
          omega
        · simp only [hoff, Nat.lt_irrefl, ite_false] at hl
          cases hl
    · constructor
      · constructor
        · change cap ∈ [cap]
          simp only [List.mem_cons]
          left
          trivial
        · exact ⟨dataCell, rfl, rfl, rfl⟩
      · refine ⟨?_, dataCell, rfl, by decide, by decide, ?_, ?_, ?_⟩
        · show (1 : Nat) < 2 ^ 64
          omega
        · intro _
          rfl
        · rfl
        · intro _
          rfl
  · exact allSteps_double_of init allocStep accessStep trivial (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact allSteps_double_of init allocStep accessStep trivial (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact allSteps_double_of init allocStep accessStep trivial (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · refine ⟨?_, ?_, ?_, ?_⟩
    · apply allSteps_double_of
      · trivial
      · intro cell hc
        change some dataCell = some cell at hc
        cases hc
        decide
    · intro i j _ _ dest _ _ ev _ _ hi
      have hlt : i < 2 := (List.getElem?_eq_some_iff.mp hi).1
      interval_cases i <;> simp only [allocStep, accessStep, List.getElem?_cons_zero, List.getElem?_cons_succ] at hi <;> cases hi
    · intro i j _ _ dest _ a b _ hi
      have hlt : i < 2 := (List.getElem?_eq_some_iff.mp hi).1
      interval_cases i <;> simp only [allocStep, accessStep, List.getElem?_cons_zero, List.getElem?_cons_succ] at hi <;> cases hi
    · intro i j _ _ dest _ via hi
      have hlt : i < 2 := (List.getElem?_eq_some_iff.mp hi).1
      interval_cases i <;> simp only [allocStep, accessStep, List.getElem?_cons_zero, List.getElem?_cons_succ] at hi <;> cases hi
  · exact allSteps_double_of init allocStep accessStep trivial (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact allSteps_double_of init allocStep accessStep trivial (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · apply allSteps_double_of <;> change True <;> trivial
  · exact allSteps_double_of init allocStep accessStep trivial (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact allSteps_double_of init allocStep accessStep trivial (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact raceFree_of_length (Nat.le_of_ble_eq_true rfl)
  · exact budgetsMet_none
  · refine ⟨?_, requiredOrdered_of_all rfl⟩
    exact allSteps_double_of init allocStep accessStep trivial (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact allSteps_double_of init allocStep accessStep trivial (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact allSteps_double_of init allocStep accessStep trivial (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact boundsMet_trivial

end Gabbro.Core.Ref
