module

public import Core.Trusted.Properties2
public import Core.Trusted.Proofs.Ref.NonEmpty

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
  let msg : Msg := { qid := 3, label := 0, payload := 9 }
  let step : Step := .recv 0 msg
  let init : State := State.empty (fun _ => 0)
  refine ⟨init, [step], ?_⟩
  apply notAllSteps_of_notAt
  intro h
  simp only [askProvenanceAt] at h
  change 3 ∈ ([] : List Nat) at h
  cases h

theorem refConstTimeViolated : ∃ d init steps, ¬ ConstTime d init steps := by
  let step : Step := .ctEq 0 ⟨1, 0, false, 0⟩ ⟨2, 0, false, 0⟩ 9
  let init : State := State.empty (fun _ => 0)
  refine ⟨5, init, [step], ?_⟩
  apply notAllSteps_of_notAt
  intro h
  simp only [ctEqDurAt] at h
  change 9 = 5 at h
  cases h

theorem refRightsOnlyShrinkViolated : ∃ init steps, ¬ RightsOnlyShrink init steps := by
  let cap : Cap := { loc := 1, gen := 0, write := true, rights := 0 }
  let step : Step := .protect 0 cap 5
  let init : State := { State.empty (fun _ => 0) with held := fun c => if c = 0 then [cap] else [] }
  refine ⟨init, [step], ?_⟩
  apply notAllSteps_of_notAt
  intro h
  simp only [rightsOnlyShrinkAt] at h
  rcases h with ⟨old, hold, hloc, hgen, hr⟩
  change old ∈ [cap] at hold
  have hold' : old = cap := List.eq_of_mem_singleton hold
  rw [hold'] at hr
  change Nat.land 5 0 = 5 at hr
  cases hr

theorem refRequiredViolated : ∃ init steps, ¬ Required init steps := by
  refine ⟨State.empty (fun _ => 0), [.require 0 5], ?_⟩
  apply notAllSteps_of_notAt
  intro h
  cases h

theorem refCrashConsistentViolated : ∃ decl init steps, ¬ CrashConsistent decl init steps := by
  refine ⟨{ trivialDecl with recover := fun _ => false }, State.empty (fun _ => 0), [.crash], ?_⟩
  apply notAllSteps_of_notAt
  intro h
  cases h

/-- One non-empty run satisfies every original and every new guarantee together. -/
theorem refSatisfyingRunAll :
    ∃ decl init steps, steps ≠ [] ∧ MemorySafe init steps ∧ RaceFree init steps ∧ ToctouFree init steps ∧
      LeakFree init steps ∧ NoDownFlow init steps ∧ CryptoHygienic init steps ∧ Erasure init steps ∧
      Confinement init steps ∧ LockDiscipline init steps ∧ AskProvenance init steps ∧ ConstTime 7 init steps ∧
      RightsOnlyShrink init steps ∧ Required init steps ∧ CrashConsistent decl init steps ∧
      ClausesHold init steps ∧ BoundsMet decl init steps ∧ Faithful init steps := by
  let cap : Cap := { loc := 1, gen := 0, write := true }
  let ev : Event := { ctx := 0, kind := .write, loc := 1, order := .na, value := 5, rf := none, width := 1, ty := 0 }
  let allocStep : Step := .alloc 0 1 1 0 .data 0 0 (fun off => if off < 1 then some (0, 1) else none) false
  let accessStep : Step := .access 0 cap ev none 0
  let init : State := State.empty (fun _ => 0)
  let steps : Run := [allocStep, accessStep]
  let dataCell : Cell :=
    { size := 1, owner := 0, gen := 0, label := 0, kind := .data, purpose := 0, state := .live,
      layout := fun off => if off < 1 then some (0, 1) else none, exec := false }
  refine ⟨trivialDecl, init, steps, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    change [allocStep, accessStep] = [] at h
    cases h
  · apply allSteps_double_of
    · refine ⟨?_, ?_, ?_⟩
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
      · refine ⟨dataCell, rfl, by decide, by decide, ?_, ?_, ?_⟩
        · intro hwrite
          rfl
        · rfl
        · intro hwrite
          rfl
  · have hes : (init.after steps).events = [ev] := by rfl
    intro i j hRace
    rcases hRace with ⟨a, b, ha, hb, hconf, hatom, hnot1, hnot2⟩
    rw [hes] at ha hb
    cases i with
    | zero =>
        cases j with
        | zero =>
            change some ev = some a at ha
            change some ev = some b at hb
            cases ha
            cases hb
            simp only [Conflict] at hconf
            rcases hconf with ⟨_, hctx, _⟩
            exact hctx rfl
        | succ j =>
            change none = some b at hb
            cases hb
    | succ i =>
        change none = some a at ha
        cases ha
  · exact allSteps_double_of init allocStep accessStep trivial (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact allSteps_double_of init allocStep accessStep trivial (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact allSteps_double_of init allocStep accessStep trivial (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · apply allSteps_double_of
    · trivial
    · intro cell hc
      change some dataCell = some cell at hc
      cases hc
      decide
  · exact allSteps_double_of init allocStep accessStep trivial (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact allSteps_double_of init allocStep accessStep trivial (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · apply allSteps_double_of <;> change True <;> trivial
  · exact allSteps_double_of init allocStep accessStep trivial (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · exact allSteps_double_of init allocStep accessStep trivial (by first | exact True.intro | exact noDownFlowAt_access rfl | trivial)
  · apply allSteps_double_of <;> change True <;> trivial
  · apply allSteps_double_of <;> change True <;> trivial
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
    refRightsOnlyShrinkViolated, refRequiredViolated, refCrashConsistentViolated,
    refClausesHoldViolated, refBoundsMetViolated, ?_⟩
  exact refSatisfyingRunAll

end Gabbro.Core.Ref
