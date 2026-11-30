module

public import Core.Sicherheit.Base.Impl.System.Refines
public import Core.Sicherheit.Base.Impl.System.Safety
public import Core.Sicherheit.Base.Impl.System.Group.Memory.Bundle
public import Core.Sicherheit.Base.Impl.System.Group.Memory.Satisfiable

/-
  Discharge of the memory group's two premise bundles. The refinement bundle uses the existing
  `memRule_refines` / `memSilentRule_refines` conversions field by field. The guarantee bundle needs
  the seven `Ref` properties in each success premise: the bare group premises carry only memory
  safety (and a recorded-race condition), so a stale outside answer or a key read as data is not
  excluded there. `dischargeProp` adds exactly those missing conjuncts; no rule shape, event
  conversion or state write is changed. The gap is reported to the lead.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ref

/-- The memory scaffold fills fourteen fields; every other field stays closed. -/
theorem memoryRefinesRules : GroupRulesRefinesAussage Memory.memGroupRules := by
  intro name
  cases name <;>
    simp only [Memory.memGroupRules, Memory.memoryRules, GroupRules.empty, GroupRules.rule, noRule]
  all_goals first
    | exact memSilentRule_refines
    | exact memRule_refines _ _ _
    | exact noRule_refines

/-- Filling the memory group preserves refinement of every other group's field. -/
theorem memoryRefinesRules_preserve (r : GroupRules) (hr : GroupRulesRefinesAussage r) :
    GroupRulesRefinesAussage (Memory.memoryRules r) := by
  intro name
  cases name <;> simp only [Memory.memoryRules, GroupRules.rule, noRule]
  all_goals first
    | exact memSilentRule_refines
    | exact memRule_refines _ _ _
    | exact hr name

/-- The success premise of a discharged memory rule: the group's own premise plus all seven
    `Ref` properties on the state before the step. -/
def dischargeProp (prop : BaseSystem → Ref.Step → Prop) (s : BaseSystem) (step : Ref.Step) : Prop :=
  prop s step ∧ Ref.memorySafeAt s.toRef step ∧ Ref.toctouFreeAt s.toRef step ∧
    Ref.leakFreeAt s.toRef step ∧ Ref.noDownFlowAt s.toRef step ∧
    Ref.cryptoHygienicAt s.toRef step ∧ Ref.erasureAt s.toRef step ∧
    Ref.confinementAt s.toRef step

/-- A memory step with the discharged premise. -/
def dischargeMemRule (shape : Ref.Step → Prop) (prop : BaseSystem → Ref.Step → Prop)
    (kind : BaseSystem → Ref.Step → ErrorKind) : GroupRule :=
  Memory.memRule shape (dischargeProp prop) kind

/-- The memory group with discharged access premises. The other fields are left as supplied. -/
def dischargeMemoryRules (r : GroupRules) : GroupRules :=
  { Memory.memoryRules r with
    allocRegion := dischargeMemRule Memory.allocShape Memory.regionProp Memory.allocErrorKind
    freeRegion := dischargeMemRule Memory.freeShape Memory.regionProp Memory.releaseErrorKind
    load := dischargeMemRule Memory.readShape Memory.accessProp Memory.accessErrorKind
    store := dischargeMemRule Memory.writeShape Memory.accessProp Memory.accessErrorKind
    swap := dischargeMemRule Memory.rmwShape Memory.accessProp Memory.accessErrorKind
    cas := dischargeMemRule Memory.rmwShape Memory.accessProp Memory.accessErrorKind
    fetchAdd := dischargeMemRule Memory.rmwShape Memory.accessProp Memory.accessErrorKind
    confirm := dischargeMemRule Memory.acquireShape Memory.accessProp Memory.accessErrorKind
    publish := dischargeMemRule Memory.releaseShape Memory.accessProp Memory.accessErrorKind
    grant := dischargeMemRule Memory.grantShape Memory.transferProp Memory.transferErrorKind
    lend := dischargeMemRule Memory.grantShape Memory.transferProp Memory.transferErrorKind
    takeBack := dischargeMemRule Memory.quarantineShape Memory.regionProp Memory.releaseErrorKind }

/-- The discharged memory group over the empty scaffold. -/
def dischargeMemGroupRules : GroupRules := dischargeMemoryRules GroupRules.empty

/-- A memory rule whose guard implies `P` carries `P` at the pre-state; errors carry none. -/
theorem memGuard_guarantee {P : Ref.State → Ref.Step → Prop} {shape : Ref.Step → Prop}
    {prop : BaseSystem → Ref.Step → Prop} {kind : BaseSystem → Ref.Step → ErrorKind}
    (hP : ∀ (s : BaseSystem) (step : Ref.Step), Memory.memGuard shape prop s step → P s.toRef step) :
    GroupRuleGuarantee P (Memory.memRule shape prop kind) := by
  intro s t e hr
  rcases hr with ⟨step, hr⟩
  rcases hr with ⟨hg, he, ht⟩ | ⟨hng, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
    exact hP s step hg
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A silent rule carries no property because it emits no event. -/
theorem silentRule_guarantee (P : Ref.State → Ref.Step → Prop) :
    GroupRuleGuarantee P Memory.silentRule := by
  intro s t e hr
  rcases hr with ⟨he, ht⟩
  rw [he]
  simp only [BaseEvent.toRefOpt]

/-- A closed rule never fires. -/
theorem noRule_guarantee (P : Ref.State → Ref.Step → Prop) : GroupRuleGuarantee P noRule := by
  intro s t e hr
  cases hr

/-- One discharged memory rule carries `P` when the projection from the discharged premise does. -/
theorem dischargeMemRule_guarantee {P : Ref.State → Ref.Step → Prop}
    {shape : Ref.Step → Prop} {prop : BaseSystem → Ref.Step → Prop}
    {kind : BaseSystem → Ref.Step → ErrorKind}
    (hproj : ∀ (s : BaseSystem) (step : Ref.Step), dischargeProp prop s step → P s.toRef step) :
    GroupRuleGuarantee P (dischargeMemRule shape prop kind) := by
  apply memGuard_guarantee
  intro s step h
  exact hproj s step h.2.2

/-- Every field of the discharged memory record carries `P` from the group premise alone. -/
theorem dischargeMemRules_guarantee_of {P : Ref.State → Ref.Step → Prop}
    (hproj : ∀ (p : BaseSystem → Ref.Step → Prop) (s : BaseSystem) (step : Ref.Step),
      dischargeProp p s step → P s.toRef step) :
    GroupRulesGuarantee P dischargeMemGroupRules := by
  intro name
  cases name <;>
    simp only [dischargeMemGroupRules, dischargeMemoryRules, Memory.memoryRules, GroupRules.empty,
      GroupRules.rule, noRule, dischargeMemRule, Memory.memLetRegionRule, Memory.memFenceRule]
  all_goals first
    | exact silentRule_guarantee P
    | exact dischargeMemRule_guarantee (hproj _)
    | exact noRule_guarantee P

/-- The discharged memory group refines field by field. -/
theorem dischargeMemRefinesRules : GroupRulesRefinesAussage dischargeMemGroupRules := by
  intro name
  cases name <;>
    simp only [dischargeMemGroupRules, dischargeMemoryRules, Memory.memoryRules, GroupRules.empty,
      GroupRules.rule, noRule, dischargeMemRule, Memory.memLetRegionRule, Memory.memFenceRule]
  all_goals first
    | exact memSilentRule_refines
    | exact memRule_refines _ _ _
    | exact noRule_refines

theorem memoryGuarantee_memorySafe : GroupRulesGuarantee Ref.memorySafeAt dischargeMemGroupRules := by
  apply dischargeMemRules_guarantee_of
  intro p s step h
  exact h.2.1

theorem memoryGuarantee_toctouFree : GroupRulesGuarantee Ref.toctouFreeAt dischargeMemGroupRules := by
  apply dischargeMemRules_guarantee_of
  intro p s step h
  exact h.2.2.1

theorem memoryGuarantee_leakFree : GroupRulesGuarantee Ref.leakFreeAt dischargeMemGroupRules := by
  apply dischargeMemRules_guarantee_of
  intro p s step h
  exact h.2.2.2.1

theorem memoryGuarantee_noDownFlow : GroupRulesGuarantee Ref.noDownFlowAt dischargeMemGroupRules := by
  apply dischargeMemRules_guarantee_of
  intro p s step h
  exact h.2.2.2.2.1

theorem memoryGuarantee_cryptoHygienic : GroupRulesGuarantee Ref.cryptoHygienicAt dischargeMemGroupRules := by
  apply dischargeMemRules_guarantee_of
  intro p s step h
  exact h.2.2.2.2.2.1

theorem memoryGuarantee_erasure : GroupRulesGuarantee Ref.erasureAt dischargeMemGroupRules := by
  apply dischargeMemRules_guarantee_of
  intro p s step h
  exact h.2.2.2.2.2.2.1

theorem memoryGuarantee_confinement : GroupRulesGuarantee Ref.confinementAt dischargeMemGroupRules := by
  apply dischargeMemRules_guarantee_of
  intro p s step h
  exact h.2.2.2.2.2.2.2

/-- A bare memory step that already satisfies every `Ref` property also fires its discharged rule. -/
theorem dischargeMemStep_of_bare {shape : Ref.Step → Prop} {prop : BaseSystem → Ref.Step → Prop}
    {kind : BaseSystem → Ref.Step → ErrorKind} {s t : BaseSystem} {e : Option BaseEvent}
    {step : Ref.Step} (h : Memory.memStepRule shape prop kind step s e t)
    (hextra : Ref.memorySafeAt s.toRef step ∧ Ref.toctouFreeAt s.toRef step ∧
      Ref.leakFreeAt s.toRef step ∧ Ref.noDownFlowAt s.toRef step ∧
      Ref.cryptoHygienicAt s.toRef step ∧ Ref.erasureAt s.toRef step ∧
      Ref.confinementAt s.toRef step) :
    Memory.memStepRule shape (dischargeProp prop) kind step s e t := by
  rcases h with ⟨hg, he, ht⟩ | ⟨hng, he, ht⟩
  · exact Or.inl ⟨⟨hg.2.2, hextra⟩, he, ht⟩
  · exact Or.inr ⟨hng, he, ht⟩

/-- An allocation step satisfies every `Ref` property except memory safety itself. -/
theorem allocExtra (s : BaseSystem) (step : Ref.Step) (h : Memory.allocShape step) :
    Ref.toctouFreeAt s.toRef step ∧ Ref.leakFreeAt s.toRef step ∧
    Ref.noDownFlowAt s.toRef step ∧ Ref.cryptoHygienicAt s.toRef step ∧
    Ref.erasureAt s.toRef step ∧ Ref.confinementAt s.toRef step := by
  cases step <;> simp only [Memory.allocShape, Ref.toctouFreeAt, Ref.leakFreeAt, Ref.noDownFlowAt,
    Ref.cryptoHygienicAt, Ref.erasureAt, Ref.confinementAt] at h ⊢

/-- Joint satisfiability: a non-empty run of three real memory steps with the full discharge bundles. -/
def MemoryDischargeErfuellbarAussage : Prop :=
  ∃ (rules : GroupRules) (s t u v : BaseSystem) (es : SysEvents) (e : Option BaseEvent),
    GroupRulesRefinesAussage rules ∧ GroupRulesGuarantee Ref.memorySafeAt rules ∧
    GroupRulesGuarantee Ref.toctouFreeAt rules ∧ GroupRulesGuarantee Ref.leakFreeAt rules ∧
    GroupRulesGuarantee Ref.noDownFlowAt rules ∧ GroupRulesGuarantee Ref.cryptoHygienicAt rules ∧
    GroupRulesGuarantee Ref.erasureAt rules ∧ GroupRulesGuarantee Ref.confinementAt rules ∧
    s.contexts 0 = some c0 ∧ s.contexts 1 = some c0 ∧
    SysStep s e t ∧ SysStep t e u ∧ SysStep u e v ∧ SysRun s [e, e, e] v ∧ es = [e, e, e]

theorem memoryDischarge_erfuellbar : MemoryDischargeErfuellbarAussage := by
  have hstep0 : SysStep dischargeMemGroupRules Memory.satStep0 Memory.satStart Memory.satS1 := by
    apply SysStep.memStep dischargeMemGroupRules .allocRegion
    simp only [GroupRules.rule, dischargeMemGroupRules, dischargeMemoryRules, Memory.memoryRules,
      dischargeMemRule, Memory.memAllocRegionRule, Memory.memRule, Memory.satStep0]
    refine ⟨Memory.satAlloc0, dischargeMemStep_of_bare ?_ ?_⟩
    · exact Memory.memStepRule_success Memory.allocShape Memory.regionProp Memory.allocErrorKind
        Memory.satStart Memory.satAlloc0 Memory.satGuardAlloc0
    · exact ⟨Memory.satGuardAlloc0.2.2.1, allocExtra Memory.satStart Memory.satAlloc0 (by simp only [Memory.allocShape])⟩
  have hstep1 : SysStep dischargeMemGroupRules Memory.satStep1 Memory.satS1 Memory.satS2 := by
    apply SysStep.memStep dischargeMemGroupRules .allocRegion
    simp only [GroupRules.rule, dischargeMemGroupRules, dischargeMemoryRules, Memory.memoryRules,
      dischargeMemRule, Memory.memAllocRegionRule, Memory.memRule, Memory.satStep1]
    refine ⟨Memory.satAlloc1, dischargeMemStep_of_bare ?_ ?_⟩
    · exact Memory.memStepRule_success Memory.allocShape Memory.regionProp Memory.allocErrorKind
        Memory.satS1 Memory.satAlloc1 Memory.satGuardAlloc1
    · exact ⟨Memory.satGuardAlloc1.2.2.1, allocExtra Memory.satS1 Memory.satAlloc1 (by simp only [Memory.allocShape])⟩
  have hstep2 : SysStep dischargeMemGroupRules Memory.satStep2 Memory.satS2 Memory.satS3 := by
    apply SysStep.memStep dischargeMemGroupRules .allocRegion
    simp only [GroupRules.rule, dischargeMemGroupRules, dischargeMemoryRules, Memory.memoryRules,
      dischargeMemRule, Memory.memAllocRegionRule, Memory.memRule, Memory.satStep2]
    refine ⟨Memory.satAlloc2, dischargeMemStep_of_bare ?_ ?_⟩
    · exact Memory.memStepRule_success Memory.allocShape Memory.regionProp Memory.allocErrorKind
        Memory.satS2 Memory.satAlloc2 Memory.satGuardAlloc2
    · exact ⟨Memory.satGuardAlloc2.2.2.1, allocExtra Memory.satS2 Memory.satAlloc2 (by simp only [Memory.allocShape])⟩
  refine ⟨dischargeMemGroupRules, Memory.satStart, Memory.satS1, Memory.satS2, Memory.satS3,
    [Memory.satStep0, Memory.satStep1, Memory.satStep2], Memory.satStep0,
    dischargeMemRefinesRules, memoryGuarantee_memorySafe, memoryGuarantee_toctouFree,
    memoryGuarantee_leakFree, memoryGuarantee_noDownFlow, memoryGuarantee_cryptoHygienic,
    memoryGuarantee_erasure, memoryGuarantee_confinement, ?_, ?_, hstep0, hstep1, hstep2, ?_, rfl⟩
  · simp only [Memory.satStart]
  · simp only [Memory.satStart]
  · exact SysRun.cons hstep0 (SysRun.cons hstep1 (SysRun.cons hstep2 (SysRun.nil _)))

/-- The pin root of the memory discharge. -/
def MemoryDischargeAussage : Prop :=
  MemoryDischargeErfuellbarAussage ∧ GroupRulesRefinesAussage Memory.memGroupRules ∧
    GroupRulesRefinesAussage dischargeMemGroupRules ∧
    GroupRulesGuarantee Ref.memorySafeAt dischargeMemGroupRules ∧
    GroupRulesGuarantee Ref.toctouFreeAt dischargeMemGroupRules ∧
    GroupRulesGuarantee Ref.leakFreeAt dischargeMemGroupRules ∧
    GroupRulesGuarantee Ref.noDownFlowAt dischargeMemGroupRules ∧
    GroupRulesGuarantee Ref.cryptoHygienicAt dischargeMemGroupRules ∧
    GroupRulesGuarantee Ref.erasureAt dischargeMemGroupRules ∧
    GroupRulesGuarantee Ref.confinementAt dischargeMemGroupRules

theorem memoryDischarge : MemoryDischargeAussage := by
  exact ⟨memoryDischarge_erfuellbar, memoryRefinesRules, dischargeMemRefinesRules,
    memoryGuarantee_memorySafe, memoryGuarantee_toctouFree, memoryGuarantee_leakFree,
    memoryGuarantee_noDownFlow, memoryGuarantee_cryptoHygienic, memoryGuarantee_erasure,
    memoryGuarantee_confinement⟩

end Gabbro.Core.Base.Impl
