module

public import Core.Trusted.Proofs.Ref.NonEmpty2
import Mathlib.Tactic.IntervalCases

/-!
  TOCTOU freedom is refutable and independent: there is a run that violates exactly it while every
  other guarantee of `RunGuarantees` holds for the same run.
-/

@[expose] public section

namespace Gabbro.Core.Ref

theorem ToctouFree_refutable : ∃ init run, ¬ ToctouFree init run :=
  refToctouFreeViolated

/-- TOCTOU freedom is independent: an access on a usable live handle that rests on a replaced
    answer violates it, while every other guarantee holds for the same run. -/
theorem ToctouFree_independent :
    ∃ init run, ¬ ToctouFree init run ∧ MemorySafe init run ∧ LeakFree init run ∧ NoDownFlow (fun ch => ch) init run ∧
      CryptoHygienic init run ∧ Erasure (fun _ => false) init run ∧ Confinement init run ∧ LockDiscipline init run ∧
      AskProvenance init run ∧ ConstTime (some 7) init run ∧ RaceFree init run ∧
      BudgetsMet (fun _ => none) init run ∧ Required init run ∧ CrashConsistent trivialDecl init run true ∧
      ClausesHold init run ∧ BoundsMet trivialDecl init run ∧ Faithful init run := by
  let msgOld : Msg := { qid := 3, label := 0, payload := 10 }
  let msgNew : Msg := { qid := 3, label := 0, payload := 11 }
  let cap : Cap := { loc := 7, gen := 0, write := true }
  let cell : Cell :=
    { size := 1, owner := 0, gen := 0, label := 0, kind := .data, purpose := 0, state := .live,
      layout := fun off => if off < 1 then some (0, 1) else none, exec := false }
  let ev : Event := { ctx := 0, kind := .write, loc := 7, order := .na, value := 0, rf := none, width := 1, ty := 0 }
  let step : Step := .access 0 cap ev (some msgOld) 0
  let init : State :=
    { State.empty (fun _ => 0) with
      cells := fun l => if l = 7 then some cell else none,
      held := fun c => if c = 0 then [cap] else [],
      asked := [3],
      received := [(0, msgOld), (0, msgNew)],
      prompted := [(0, msgOld)] }
  refine ⟨init, [step], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply notAllSteps_of_notAt
    intro h
    simp only [toctouFreeAt, NewestAnswer] at h
    replace h := h.1
    change some msgNew = some msgOld at h
    have hne : msgNew ≠ msgOld := by
      intro heq
      have hp := congrArg Msg.payload heq
      change 11 = 10 at hp
      cases hp
    injection h with heq
    exact hne heq
  · apply allSteps_singleton_of
    constructor
    · constructor
      · change cap ∈ [cap]
        simp only [List.mem_cons]
        left
        trivial
      · exact ⟨cell, rfl, rfl, rfl⟩
    · refine ⟨?_, cell, rfl, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩
      · show (7 : Nat) < 2 ^ 64
        omega
      · intro hwrite
        rfl
      · rfl
      · intro hwrite
        rfl
      · exact Nat.le_refl 1
      · exact ⟨fun _ _ _ hm => (by cases hm), Bytes.ok_whole⟩
  · exact leakFree_of_all
      (allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | exact List.mem_singleton_self _ | trivial))
  · exact allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | exact List.mem_singleton_self _ | trivial)
  · refine ⟨?_, ?_, ?_, ?_⟩
    · apply allSteps_singleton_of
      intro x hx
      change some cell = some x at hx
      cases hx
      decide
    · intro i j _ _ dest _ _ ev _ _ hi
      have hlt : i < 1 := (List.getElem?_eq_some_iff.mp hi).1
      interval_cases i
      simp only [step] at hi
      cases hi
    · intro i j _ _ dest _ a b _ _ hi
      have hlt : i < 1 := (List.getElem?_eq_some_iff.mp hi).1
      interval_cases i
      simp only [step] at hi
      cases hi
    · intro i j _ _ dest _ via hi
      have hlt : i < 1 := (List.getElem?_eq_some_iff.mp hi).1
      interval_cases i
      simp only [step] at hi
      cases hi
  · exact allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | exact List.mem_singleton_self _ | trivial)
  · exact allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | exact List.mem_singleton_self _ | trivial)
  · exact allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | exact List.mem_singleton_self _ | trivial)
  · exact allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | exact List.mem_singleton_self _ | trivial)
  · exact allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | exact List.mem_singleton_self _ | trivial)
  · exact raceFree_of_length (Nat.le_of_ble_eq_true rfl)
  · exact budgetsMet_none
  · refine ⟨?_, requiredOrdered_of_all rfl⟩
    exact allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | exact List.mem_singleton_self _ | trivial)
  · exact allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | exact List.mem_singleton_self _ | trivial)
  · exact allSteps_singleton_of init step (by first | exact True.intro | exact noDownFlowAt_access rfl | exact List.mem_singleton_self _ | trivial)
  · exact boundsMet_trivial
  · exact allSteps_singleton_of init step
      (by
          first
          | exact True.intro
          | exact faithfulAt_access_read rfl rfl rfl rfl rfl
          | exact faithfulAt_access_write rfl rfl rfl rfl)

end Gabbro.Core.Ref
