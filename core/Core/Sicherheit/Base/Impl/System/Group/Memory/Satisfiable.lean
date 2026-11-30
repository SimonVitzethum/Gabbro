module

public import Core.Sicherheit.Base.Impl.System.Group.Memory.Aussagen

/-
  One non-empty run of the memory group over two contexts. Three real allocation rules fire: no
  allocation overlaps a live one, so every success guard holds; two contexts act; the run has three
  steps. The concrete cells use small fixed numbers and no witness evaluation of the compiler.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl.Memory

open Gabbro.Core.Ref

/-- A small live data cell of eight words. -/
def satCell (owner : Nat) : Ref.Cell :=
  { size := 8, owner := owner, gen := 0, label := 0, kind := .data, purpose := 0, state := .live }

/-- A writable handle to the first word of a region. -/
def satCap (loc : Nat) : Ref.Cap := { loc := loc, gen := 0, write := true }

/-- Two live contexts over empty shared state. -/
def satStart : BaseSystem :=
  { contexts := fun c => match c with | 0 => some c0 | 1 => some c0 | _ => none
    domain := fun c => c
    status := fun _ => .running
    shared := Shared.empty (fun c => c) }

/-- Three allocations in distinct regions, by contexts zero, one and zero. -/
def satAlloc0 : Ref.Step := .alloc 0 10 4 0 .data 0 1
def satAlloc1 : Ref.Step := .alloc 1 20 4 0 .data 0 1
def satAlloc2 : Ref.Step := .alloc 0 30 4 0 .data 0 1

def satS1 : BaseSystem := applyRefStep satStart satAlloc0
def satS2 : BaseSystem := applyRefStep satS1 satAlloc1
def satS3 : BaseSystem := applyRefStep satS2 satAlloc2

def satStep0 : Option BaseEvent := some (.ref satAlloc0)
def satStep1 : Option BaseEvent := some (.ref satAlloc1)
def satStep2 : Option BaseEvent := some (.ref satAlloc2)

theorem satEventsNil1 : satS1.shared.events = [] := by
  simp only [satS1, applyRefStep, satAlloc0, Ref.Step.apply, Ref.State.charge, Shared.empty, BaseSystem.toRef, satStart]

theorem satEventsNil2 : satS2.shared.events = [] := by
  simp only [satS2, satS1, applyRefStep, satAlloc0, satAlloc1, Ref.Step.apply, Ref.State.charge, Shared.empty,
    BaseSystem.toRef, satStart]

theorem stepRaceFree_of_events_nil (s : BaseSystem) (step : Ref.Step) (h : s.shared.events = []) :
    stepRaceFree s step := by
  unfold stepRaceFree
  rw [h]
  intro i j hr
  rcases hr with ⟨a, b, ha, hb, hc, hw, h1, h2⟩
  simp only [List.getElem?_nil] at ha
  cases ha

theorem satCtxAlive (s : BaseSystem) (step : Ref.Step) (hctx : s.contexts 0 = some c0)
    (hc : step.ctx = 0) : contextAlive s step := by
  unfold contextAlive
  rw [hc]
  exact ⟨c0, hctx⟩

theorem satGuardAlloc0 : memGuard allocShape regionProp satStart satAlloc0 := by
  unfold memGuard contextAlive regionProp stepMemorySafe stepRaceFree
  constructor
  · simp only [satAlloc0, Ref.Step.ctx, satStart]
    exact ⟨c0, rfl⟩
  constructor
  · simp only [allocShape, satAlloc0]
  constructor
  · intro b cell hb hl
    simp only [satAlloc0, satStart, Ref.Step.apply, BaseSystem.toRef, Shared.empty, Ref.State.empty] at hb
    cases hb
  · exact stepRaceFree_of_events_nil satStart satAlloc0 rfl

theorem satGuardAlloc1 : memGuard allocShape regionProp satS1 satAlloc1 := by
  unfold memGuard contextAlive regionProp stepMemorySafe stepRaceFree
  constructor
  · simp only [satS1, applyRefStep, satStart]
    exact ⟨c0, rfl⟩
  constructor
  · simp only [allocShape, satAlloc1]
  constructor
  · intro b cell hb hl
    rw [satS1, applyRefStep_toRef satStart satAlloc0] at hb
    simp only [satAlloc0, Ref.Step.apply, Ref.State.charge, Ref.upd, satStart, BaseSystem.toRef,
      Shared.empty, Ref.State.empty] at hb
    split at hb
    · subst b
      cases hb
      left
      exact (by decide : 10 + 4 ≤ 20)
    · cases hb
  · exact stepRaceFree_of_events_nil satS1 satAlloc1 satEventsNil1

theorem satGuardAlloc2 : memGuard allocShape regionProp satS2 satAlloc2 := by
  unfold memGuard contextAlive regionProp stepMemorySafe stepRaceFree
  constructor
  · simp only [satS2, satS1, applyRefStep, satStart]
    exact ⟨c0, rfl⟩
  constructor
  · simp only [allocShape, satAlloc2]
  constructor
  · intro b cell hb hl
    rw [satS2, applyRefStep_toRef satS1 satAlloc1, satS1, applyRefStep_toRef satStart satAlloc0] at hb
    simp only [satAlloc0, satAlloc1, Ref.Step.apply, Ref.State.charge, Ref.upd, satStart,
      BaseSystem.toRef, Shared.empty, Ref.State.empty] at hb
    split at hb
    · subst b
      cases hb
      left
      exact (by decide : 20 + 4 ≤ 30)
    · split at hb
      · subst b
        cases hb
        left
        exact (by decide : 10 + 4 ≤ 30)
      · cases hb
  · exact stepRaceFree_of_events_nil satS2 satAlloc2 satEventsNil2

theorem satSysStep0 : SysStep satStart satStep0 satS1 := by
  apply SysStep.memStep memGroupRules .allocRegion satStart satS1 satStep0
  simp only [GroupRules.rule, memGroupRules, memoryRules, memAllocRegionRule, memRule, satStep0]
  exact ⟨satAlloc0, Or.inl ⟨satGuardAlloc0, rfl, rfl⟩⟩

theorem satSysStep1 : SysStep satS1 satStep1 satS2 := by
  apply SysStep.memStep memGroupRules .allocRegion satS1 satS2 satStep1
  simp only [GroupRules.rule, memGroupRules, memoryRules, memAllocRegionRule, memRule, satStep1]
  exact ⟨satAlloc1, Or.inl ⟨satGuardAlloc1, rfl, rfl⟩⟩

theorem satSysStep2 : SysStep satS2 satStep2 satS3 := by
  apply SysStep.memStep memGroupRules .allocRegion satS2 satS3 satStep2
  simp only [GroupRules.rule, memGroupRules, memoryRules, memAllocRegionRule, memRule, satStep2]
  exact ⟨satAlloc2, Or.inl ⟨satGuardAlloc2, rfl, rfl⟩⟩

/-- A non-empty run of three real memory steps over two contexts. -/
def MemorySatisfiableAussage : Prop :=
  ∃ (s t u v : BaseSystem),
    s.contexts 0 = some c0 ∧ s.contexts 1 = some c0 ∧
    SysStep s satStep0 t ∧ SysStep t satStep1 u ∧ SysStep u satStep2 v ∧
    SysRun s [satStep0, satStep1, satStep2] v

theorem memory_satisfiable : MemorySatisfiableAussage := by
  refine ⟨satStart, satS1, satS2, satS3, ?_, ?_, satSysStep0, satSysStep1, satSysStep2, ?_⟩
  · simp only [satStart]
  · simp only [satStart]
  · exact SysRun.cons satSysStep0 (SysRun.cons satSysStep1 (SysRun.cons satSysStep2 (SysRun.nil _)))

/-- The pin root of the memory group: every obligation is reachable from here. -/
def MemoryGroupAussage : Prop :=
  MemRuleAussage allocShape regionProp allocErrorKind ∧
  MemRuleAussage freeShape regionProp releaseErrorKind ∧
  MemRuleAussage readShape accessProp accessErrorKind ∧
  MemRuleAussage writeShape accessProp accessErrorKind ∧
  MemRuleAussage rmwShape accessProp accessErrorKind ∧
  MemRuleAussage acquireShape accessProp accessErrorKind ∧
  MemRuleAussage releaseShape accessProp accessErrorKind ∧
  MemRuleAussage grantShape transferProp transferErrorKind ∧
  MemRuleAussage quarantineShape regionProp releaseErrorKind ∧
  MemRuleAussage takeBackShape takeBackProp releaseErrorKind ∧
  (∀ (s : BaseSystem) (step : Ref.Step), memGuard takeBackShape takeBackProp s step →
    Ref.takeBackOrderAt s.toRef step) ∧
  MemRuleAussage fenceShape fenceProp fenceErrorKind ∧
  (∀ (s : BaseSystem) (step : Ref.Step), memGuard fenceShape fenceProp s step →
    Ref.activeOnlyAt s.toRef step) ∧
  MemRuleAussage allocShape regionProp allocErrorKind ∧
  MemorySatisfiableAussage

theorem memoryGroup : MemoryGroupAussage := by
  refine ⟨memRuleAussage allocShape regionProp allocErrorKind,
    memRuleAussage freeShape regionProp releaseErrorKind,
    memRuleAussage readShape accessProp accessErrorKind,
    memRuleAussage writeShape accessProp accessErrorKind,
    memRuleAussage rmwShape accessProp accessErrorKind,
    memRuleAussage acquireShape accessProp accessErrorKind,
    memRuleAussage releaseShape accessProp accessErrorKind,
    memRuleAussage grantShape transferProp transferErrorKind,
    memRuleAussage quarantineShape regionProp releaseErrorKind,
    memRuleAussage takeBackShape takeBackProp releaseErrorKind, takeBack_order,
    memRuleAussage fenceShape fenceProp fenceErrorKind, fence_active,
    memRuleAussage allocShape regionProp allocErrorKind, memory_satisfiable⟩

end Gabbro.Core.Base.Impl.Memory
