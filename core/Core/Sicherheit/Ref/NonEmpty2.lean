module

public import Core.Sicherheit.Ref.Properties2
public import Core.Sicherheit.Ref.NonEmpty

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

theorem refDevicePhaseViolated : ∃ init steps, ¬ DevicePhase init steps := by
  let step : Step := .devicePhase 0 7 1
  let init : State := State.empty (fun _ => 0)
  refine ⟨init, [step], ?_⟩
  apply notAllSteps_of_notAt
  intro h
  simp only [devicePhaseAt] at h
  rcases h with ⟨cap, hcap, _⟩
  change cap ∈ ([] : List Cap) at hcap
  cases hcap

theorem refActiveOnlyViolated : ∃ init steps, ¬ ActiveOnly init steps := by
  let cap : Cap := { loc := 1, gen := 0, write := true }
  let ev : Event := { ctx := 0, kind := .read, loc := 1, order := .na, value := 0, rf := none }
  let step : Step := .access 0 cap ev none 0
  let init : State := { State.empty (fun _ => 0) with status := fun _ => .suspended }
  refine ⟨init, [step], ?_⟩
  apply notAllSteps_of_notAt
  intro h
  simp only [activeOnlyAt, Step.ctx] at h
  change Status.suspended = Status.running at h
  cases h

theorem refCrashConsistentViolated : ∃ init steps, ¬ CrashConsistent init steps := by
  let step : Step := .crash
  let init : State := { State.empty (fun _ => 0) with word := fun l => if l = 1 then 5 else 0 }
  refine ⟨init, [step], ?_⟩
  apply notAllSteps_of_notAt
  intro h
  simp only [crashConsistentAt] at h
  have hb := h 1
  change 5 = 0 at hb
  cases hb

theorem refConstTimeViolated : ∃ d init steps, ¬ ConstTime d init steps := by
  let step : Step := .ctEq 0 1 2 9
  let init : State := State.empty (fun _ => 0)
  refine ⟨5, init, [step], ?_⟩
  apply notAllSteps_of_notAt
  intro h
  simp only [ctEqDurAt] at h
  change 9 = 5 at h
  cases h

theorem refBarrierCompleteViolated : ∃ init steps, ¬ BarrierComplete init steps := by
  let step : Step := .barrier 0 4
  let init : State := { State.empty (fun _ => 0) with groupMembers := fun _ => [0, 1] }
  refine ⟨init, [step], ?_⟩
  apply notAllSteps_of_notAt
  intro h
  simp only [barrierCompleteAt] at h
  rcases h with ⟨_, hmem⟩
  have hmem1 : 1 ∈ ([0, 1] : List Nat) := List.Mem.tail 0 (List.Mem.head ([] : List Nat))
  have hne10 : (1 : Nat) ≠ 0 := by intro heq; cases heq
  have hb := hmem 1 hmem1 hne10
  change 1 ∈ ([] : List Nat) at hb
  cases hb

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

theorem refJumpDeclaredViolated : ∃ init steps, ¬ JumpDeclared init steps := by
  let step : Step := .jump 0 7
  let init : State := State.empty (fun _ => 0)
  refine ⟨init, [step], ?_⟩
  apply notAllSteps_of_notAt
  intro h
  simp only [jumpDeclaredAt] at h
  change 7 ∈ ([] : List Nat) at h
  cases h

theorem refErasureOrderViolated : ∃ init steps, ¬ ErasureOrder init steps := by
  let cap : Cap := { loc := 1, gen := 0, write := true }
  let cell : Cell :=
    { size := 1, owner := 0, gen := 0, label := 1, kind := .data, purpose := 0, state := .live }
  let step : Step := .takeBack 0 cap
  let init : State :=
    { State.empty (fun _ => 0) with
      cells := fun l => if l = 1 then some cell else none,
      word := fun l => if l = 1 then 5 else 0 }
  refine ⟨init, [step], ?_⟩
  apply notAllSteps_of_notAt
  intro h
  simp only [takeBackOrderAt] at h
  have hb := h cell rfl (by decide)
  change 5 = 0 at hb
  cases hb

/-- One non-empty run satisfies every original and every new guarantee together. -/
theorem refSatisfyingRunAll :
    ∃ init steps, steps ≠ [] ∧ MemorySafe init steps ∧ RaceFree init steps ∧ ToctouFree init steps ∧
      LeakFree init steps ∧ NoDownFlow init steps ∧ CryptoHygienic init steps ∧ Erasure init steps ∧
      Confinement init steps ∧ LockDiscipline init steps ∧ AskProvenance init steps ∧
      DevicePhase init steps ∧ ActiveOnly init steps ∧ CrashConsistent init steps ∧
      ConstTime 7 init steps ∧ BarrierComplete init steps ∧ RightsOnlyShrink init steps ∧
      JumpDeclared init steps ∧ ErasureOrder init steps := by
  let cap : Cap := { loc := 1, gen := 0, write := true }
  let ev : Event := { ctx := 0, kind := .write, loc := 1, order := .na, value := 5, rf := none }
  let allocStep : Step := .alloc 0 1 1 0 .data 0 0
  let accessStep : Step := .access 0 cap ev none 0
  let init : State := State.empty (fun _ => 0)
  let steps : Run := [allocStep, accessStep]
  let dataCell : Cell :=
    { size := 1, owner := 0, gen := 0, label := 0, kind := .data, purpose := 0, state := .live }
  refine ⟨init, steps, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    change [allocStep, accessStep] = [] at h
    cases h
  · apply allSteps_double_of
    · intro b cell hmem hlive
      change none = some cell at hmem
      cases hmem
    · constructor
      · constructor
        · change cap ∈ [cap]
          simp only [List.mem_cons]
          left
          trivial
        · exact ⟨dataCell, rfl, rfl, rfl⟩
      · refine ⟨dataCell, rfl, by decide, by decide, ?_⟩
        intro hwrite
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
  · exact allSteps_double_of init allocStep accessStep trivial trivial
  · exact allSteps_double_of init allocStep accessStep trivial trivial
  · exact allSteps_double_of init allocStep accessStep trivial trivial
  · apply allSteps_double_of
    · trivial
    · intro cell hc
      change some dataCell = some cell at hc
      cases hc
      decide
  · exact allSteps_double_of init allocStep accessStep trivial trivial
  · exact allSteps_double_of init allocStep accessStep trivial trivial
  · apply allSteps_double_of <;> change True <;> trivial
  · apply allSteps_double_of <;> change True <;> trivial
  · apply allSteps_double_of <;> change True <;> trivial
  · apply allSteps_double_of
    · rfl
    · rfl
  · apply allSteps_double_of <;> change True <;> trivial
  · apply allSteps_double_of <;> change True <;> trivial
  · apply allSteps_double_of <;> change True <;> trivial
  · apply allSteps_double_of <;> change True <;> trivial
  · apply allSteps_double_of <;> change True <;> trivial
  · apply allSteps_double_of <;> change True <;> trivial

theorem refNonEmpty2 : RefNonEmptyStatement2 := by
  refine ⟨refLockDisciplineViolated, refAskProvenanceViolated, refDevicePhaseViolated,
    refActiveOnlyViolated, refCrashConsistentViolated, refConstTimeViolated,
    refBarrierCompleteViolated, refRightsOnlyShrinkViolated, refJumpDeclaredViolated,
    refErasureOrderViolated, ?_⟩
  rcases refSatisfyingRunAll with ⟨init, steps, h⟩
  exact ⟨init, steps, h⟩

end Gabbro.Core.Ref
