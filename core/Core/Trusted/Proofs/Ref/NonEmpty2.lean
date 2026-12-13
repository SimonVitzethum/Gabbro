module

public import Core.Trusted.Properties2
public import Core.Trusted.Proofs.Ref.NonEmpty
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Ref

theorem refLockDisciplineViolated : ∃ init steps, ¬ LockDiscipline init steps := by
  let step : Step := .lockAcquire 0 1 0
  let init : State := { State.empty (fun _ => 0) with locks := fun _ => some (0, 5) }
  refine ⟨init, [step], ?_⟩
  apply notAllSteps_of_notAt
  intro h
  simp only [lockDisciplineAt] at h
  rcases h with ⟨hrank, _⟩
  have hbad := hrank 1 5 rfl
  cases hbad

theorem refAskProvenanceViolated : ∃ init steps, ¬ AskProvenance init steps := by
  let step : Step := .ask 0 3
  let init : State := { State.empty (fun _ => 0) with asked := [3] }
  refine ⟨init, [step], ?_⟩
  apply notAllSteps_of_notAt
  intro h
  exact h (List.mem_singleton_self 3)

theorem refConstTimeViolated : ∃ d init steps, ¬ ConstTime d init steps := by
  let step : Step := .ctEq 0 ⟨1, 0, false⟩ ⟨2, 0, false⟩ 9
  let init : State := State.empty (fun _ => 0)
  refine ⟨some 5, init, [step], ?_⟩
  apply notAllSteps_of_notAt
  intro h
  simp only [ctEqDurAt] at h
  cases h 5 rfl

theorem refRequiredViolated : ∃ init steps, ¬ Required init steps := by
  refine ⟨State.empty (fun _ => 0), [.require 0 5], ?_⟩
  exact fun h => notAllSteps_of_notAt _ _ (fun h' => by cases h') h.1

theorem refCrashConsistentViolated : ∃ decl init steps, ¬ CrashConsistent decl init steps := by
  refine ⟨{ trivialDecl with recover := fun _ => false }, State.empty (fun _ => 0), [.crash], ?_⟩
  apply notAllSteps_of_notAt
  intro h
  have h1 := h (State.empty (fun _ => 0)).durable (fun _ => Or.inl rfl)
  cases h1

/-- One non-empty run satisfies every original and every new guarantee together. -/
theorem refSatisfyingRunAll :
    ∃ decl dom dur steps, steps ≠ [] ∧ (∃ r ∈ steps, r.effect ≠ none) ∧
      (∃ r ∈ steps, r.isAccess = true ∨ r.allocExtent.isSome = true) ∧
      MemorySafe (State.empty dom dur) steps ∧ RaceFree (State.empty dom dur) steps ∧
      ToctouFree (State.empty dom dur) steps ∧
      LeakFree (State.empty dom dur) steps ∧ NoDownFlow (State.empty dom dur) steps ∧
      CryptoHygienic (State.empty dom dur) steps ∧ Erasure (fun _ => false) (State.empty dom dur) steps ∧
      Confinement (State.empty dom dur) steps ∧ LockDiscipline (State.empty dom dur) steps ∧
      AskProvenance (State.empty dom dur) steps ∧ ConstTime (some 7) (State.empty dom dur) steps ∧
      Required (State.empty dom dur) steps ∧
      CrashConsistent decl (State.empty dom dur) steps ∧
      ClausesHold (State.empty dom dur) steps ∧ BoundsMet decl (State.empty dom dur) steps ∧
      Faithful (State.empty dom dur) steps := by
  let cap : Cap := { loc := 1, gen := 0, write := true }
  let ev : Event := { ctx := 0, kind := .write, loc := 1, order := .na, value := 5, rf := none, width := 1, ty := 0 }
  let allocStep : Step := .alloc 0 1 1 0 .data 0 0 (fun off => if off < 1 then some (0, 1) else none) false
  let accessStep : Step := .access 0 cap ev none 0
  let init : State := State.empty (fun _ => 0)
  let steps : Run := [allocStep, accessStep]
  let dataCell : Cell :=
    { size := 1, owner := 0, gen := 0, label := 0, kind := .data, purpose := 0, state := .live,
      layout := fun off => if off < 1 then some (0, 1) else none, exec := false }
  refine ⟨trivialDecl, fun _ => 0, none, steps, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    change [allocStep, accessStep] = [] at h
    cases h
  · exact ⟨allocStep, List.mem_cons_self, Option.some_ne_none _⟩
  · exact ⟨allocStep, List.mem_cons_self, Or.inr rfl⟩
  · apply allSteps_double_of
    · refine ⟨?_, ?_, ?_, fun h => (by cases h), fun _ _ hd => (by cases hd)⟩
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
    · constructor
      · constructor
        · change cap ∈ [cap]
          simp only [List.mem_cons]
          left
          trivial
        · exact ⟨dataCell, rfl, rfl, rfl⟩
      · refine ⟨dataCell, rfl, Nat.le_refl 1, Nat.lt_succ_self 1, ?_, ?_, ?_⟩
        · intro hwrite
          rfl
        · rfl
        · intro hwrite
          rfl
  · exact raceFree_of_cells (Nat.le_of_ble_eq_true rfl)
  · exact allSteps_double_of init allocStep accessStep trivial (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact allSteps_double_of init allocStep accessStep trivial (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact allSteps_double_of init allocStep accessStep trivial (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · refine ⟨?_, ?_, ?_, ?_⟩
    · apply allSteps_double_of
      · trivial
      · intro cell hc
        change some dataCell = some cell at hc
        cases hc
        intro h
        cases h
    · intro i j _ _ dest _ _ ev _ _ hi
      have hlt : i < 2 := (List.getElem?_eq_some_iff.mp hi).1
      interval_cases i <;> simp only [steps, allocStep, accessStep, List.getElem?_cons_zero, List.getElem?_cons_succ] at hi <;> cases hi
    · intro i j _ _ dest _ a b _ hi
      have hlt : i < 2 := (List.getElem?_eq_some_iff.mp hi).1
      interval_cases i <;> simp only [steps, allocStep, accessStep, List.getElem?_cons_zero, List.getElem?_cons_succ] at hi <;> cases hi
    · intro i j _ _ dest _ via hi
      have hlt : i < 2 := (List.getElem?_eq_some_iff.mp hi).1
      interval_cases i <;> simp only [steps, allocStep, accessStep, List.getElem?_cons_zero, List.getElem?_cons_succ] at hi <;> cases hi
  · exact allSteps_double_of init allocStep accessStep trivial (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact allSteps_double_of init allocStep accessStep trivial (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · apply allSteps_double_of <;> change True <;> trivial
  · exact allSteps_double_of init allocStep accessStep trivial (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact allSteps_double_of init allocStep accessStep trivial (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · refine ⟨?_, requiredOrdered_of_all rfl⟩
    apply allSteps_double_of <;> change True <;> trivial
  · apply allSteps_double_of <;> change True <;> trivial
  · apply allSteps_double_of <;> change True <;> trivial
  · exact boundsMet_trivial
  · refine allSteps_double_of init allocStep accessStep trivial ⟨rfl, ?_, ?_⟩
    · intro i hi
      cases hi
    · intro _ hk
      cases hk

theorem refNonEmpty2 : RefNonEmptyStatement2 := by
  refine ⟨refLockDisciplineViolated, refAskProvenanceViolated, refConstTimeViolated,
    refRequiredViolated, refCrashConsistentViolated, refClausesHoldViolated, refBoundsMetViolated, ?_⟩
  exact refSatisfyingRunAll

end Gabbro.Core.Ref
