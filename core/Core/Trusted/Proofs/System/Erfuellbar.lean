module

public import Core.Trusted.Proofs.System.RaceBudget
public import Core.Trusted.Proofs.System.Group.Aussagen

/-
  Joint satisfiability of the refinement premises without a witness that runs a compiler: a concrete
  rule record whose filled fields all refine, and a four-step system run over two contexts that uses
  four different group fields. The record and the run are the ones already proved for the external
  group; no new fixture is evaluated.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ref

/-- The premise bundle holds for the external group's concrete rule record. -/
theorem externalRefinesRules : GroupRulesRefinesAussage Group.externalGroupRules := by
  intro name
  cases name <;>
    simp only [Group.externalGroupRules, Group.externalRules, GroupRules.rule, noRule]
  all_goals first
    | exact stepRuleCase_refines Group.map_case
    | exact stepRuleCase_refines Group.unmap_case
    | exact stepRuleCase_refines Group.protect_case
    | exact stepRuleCase_refines Group.flush_case
    | exact stepRuleCase_refines Group.stateDecl_case
    | exact stepRuleCase_refines Group.jump_case
    | exact stepRuleCase_refines Group.jumpLong_case
    | exact stepRuleCase_refines Group.entryDecl_case
    | exact stepRuleCase_refines Group.waitInterrupt_case
    | exact stepRuleCase_refines Group.stopCore_case
    | exact noRule_refines

/-- A named group field fires in a step using the fixed rule record. -/
def GroupStepFires (rules : GroupRules) (name : BName) (s t : BaseSystem)
    (e : Option BaseEvent) : Prop :=
  ∃ h : SysStep s e t, SysStepUsesRules rules h ∧ rules.rule name s e t

/-- Joint satisfiability: the premise bundle and a non-empty run with four different group steps. -/
def ImplRefinesRefErfuellbarAussage : Prop :=
  ∃ (rules : GroupRules) (s s1 s2 sWait sStop : BaseSystem) (e1 eDecl eWait eStop : Option BaseEvent),
    GroupRulesRefinesAussage rules ∧
    s.contexts 0 ≠ none ∧ s.contexts 1 ≠ none ∧
    GroupStepFires rules BName.map s s1 e1 ∧
    GroupStepFires rules BName.stateDecl s1 s2 eDecl ∧
    GroupStepFires rules BName.waitInterrupt s2 sWait eWait ∧
    GroupStepFires rules BName.stopCore sWait sStop eStop ∧
    SysRun s [e1, eDecl, eWait, eStop] sStop ∧
    BName.map ≠ BName.stateDecl ∧ BName.map ≠ BName.waitInterrupt ∧
    BName.map ≠ BName.stopCore ∧ BName.stateDecl ≠ BName.waitInterrupt ∧
    BName.stateDecl ≠ BName.stopCore ∧ BName.waitInterrupt ≠ BName.stopCore

/-- The map step runs in a running context. -/
theorem groupSample_toRef_status0 : Group.groupSample.toRef.status 0 = .running := rfl

/-- The declare step runs in a running context. -/
theorem s1_toRef_status1 : Group.s1.toRef.status 1 = .running := rfl

/-- The scheduler gate holds for the map step. -/
theorem groupSample_gateMap : ActiveGate Group.groupSample Group.e1 := by
  intro r hr
  simp only [Group.e1, BaseEvent.toRefOpt, BaseEvent.toRef] at hr
  cases hr
  simp only [Ref.activeOnlyAt, Ref.Step.ctx, Group.mapStep, Group.sampleMap,
    groupSample_toRef_status0]

/-- The scheduler gate holds for the declare step. -/
theorem s1_gateDecl : ActiveGate Group.s1 Group.eDecl := by
  intro r hr
  simp only [Group.eDecl, BaseEvent.toRefOpt, BaseEvent.toRef] at hr
  cases hr
  simp only [Ref.activeOnlyAt, Ref.Step.ctx, Group.stateDeclStep, Group.sampleStateDecl,
    s1_toRef_status1]

/-- The scheduler gate holds for the wait step: a suspend is no effect. -/
theorem s2_gateWait : ActiveGate Group.s2 Group.eWait := by
  intro r hr
  simp only [Group.eWait, BaseEvent.toRefOpt, BaseEvent.toRef] at hr
  cases hr
  simp only [Ref.activeOnlyAt, Group.waitInterruptStep, Group.sampleWait]

/-- The scheduler gate holds for the stop step: stopping a core is no effect. -/
theorem sWait_gateStop : ActiveGate Group.sWait Group.eStop := by
  intro r hr
  simp only [Group.eStop, BaseEvent.toRefOpt, BaseEvent.toRef] at hr
  cases hr
  simp only [Ref.activeOnlyAt, Group.stopCoreStep, Group.sampleStop]

theorem impl_refines_ref_erfuellbar : ImplRefinesRefErfuellbarAussage := by
  refine ⟨Group.externalGroupRules, Group.groupSample, Group.s1, Group.s2, Group.sWait, Group.sStop,
    Group.e1, Group.eDecl, Group.eWait, Group.eStop, externalRefinesRules,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (if (0 : Nat) = 0 then some c0 else if 0 = 1 then some c0 else none) ≠ none
    rw [if_pos rfl]
    exact Option.some_ne_none c0
  · change (if (1 : Nat) = 0 then some c0 else if 1 = 1 then some c0 else none) ≠ none
    rw [if_neg (by omega), if_pos rfl]
    exact Option.some_ne_none c0
  · have hrule : Group.externalGroupRules.rule BName.map Group.groupSample Group.e1 Group.s1 := by
      change ∃ p : Group.MapReq, Group.ruleFrom (fun u => Group.mapOk u p) (some (Group.mapStep p))
        (fun u => Group.applyStep u (Group.mapStep p)) ErrorKind.accessWithoutHandle
        Group.groupSample Group.e1 Group.s1
      exact ⟨Group.sampleMap, Or.inl ⟨Group.groupSample_mapOk, rfl, rfl⟩⟩
    exact ⟨Group.mapGroupStep, SysStepUsesRules.extStep rfl BName.map Group.groupSample Group.s1
      Group.e1 hrule groupSample_gateMap, hrule⟩
  · have hrule : Group.externalGroupRules.rule BName.stateDecl Group.s1 Group.eDecl Group.s2 := by
      change ∃ p : Group.StateDeclReq, Group.ruleFrom (fun u => Group.stateDeclOk u p)
        (some (Group.stateDeclStep p)) (fun u => Group.applyStep u (Group.stateDeclStep p))
        ErrorKind.accessWithoutHandle Group.s1 Group.eDecl Group.s2
      exact ⟨Group.sampleStateDecl, Or.inl ⟨Group.applyStep_active Group.groupSample
        (Group.mapStep Group.sampleMap) 1 Group.groupSample_active1, rfl, rfl⟩⟩
    exact ⟨Group.stateDeclGroupStep, SysStepUsesRules.extStep rfl BName.stateDecl Group.s1 Group.s2
      Group.eDecl hrule s1_gateDecl, hrule⟩
  · have hrule : Group.externalGroupRules.rule BName.waitInterrupt Group.s2 Group.eWait Group.sWait := by
      change ∃ p : Group.WaitInterruptReq, Group.ruleFrom (fun u => Group.waitInterruptOk u p)
        (some (Group.waitInterruptStep p)) (fun u => Group.applyStep u (Group.waitInterruptStep p))
        ErrorKind.accessWithoutHandle Group.s2 Group.eWait Group.sWait
      exact ⟨Group.sampleWait, Or.inl
        ⟨Group.applyStep_active Group.groupSample (Group.stateDeclStep Group.sampleStateDecl) 1
            (Group.applyStep_active Group.groupSample (Group.mapStep Group.sampleMap) 1
              Group.groupSample_active1), rfl, rfl⟩⟩
    exact ⟨Group.waitInterruptGroupStep, SysStepUsesRules.extStep rfl BName.waitInterrupt Group.s2
      Group.sWait Group.eWait hrule s2_gateWait, hrule⟩
  · have hrule : Group.externalGroupRules.rule BName.stopCore Group.sWait Group.eStop Group.sStop := by
      change ∃ p : Group.StopCoreReq, Group.ruleFrom (fun u => Group.stopCoreOk u p)
        (some (Group.stopCoreStep p)) (fun u => Group.applyStep u (Group.stopCoreStep p))
        ErrorKind.accessWithoutHandle Group.sWait Group.eStop Group.sStop
      refine ⟨Group.sampleStop, Or.inl ⟨?_, rfl, rfl⟩⟩
      refine ⟨?_, ?_⟩
      · exact Group.applyStep_active Group.s2 (Group.waitInterruptStep Group.sampleWait) 0
          (Group.applyStep_active Group.groupSample (Group.stateDeclStep Group.sampleStateDecl) 0
            (Group.applyStep_active Group.groupSample (Group.mapStep Group.sampleMap) 0
              Group.groupSample_active0))
      · simp only [Group.sWait, Group.s2, Group.s1, Group.applyStep, BaseSystem.toRef,
          Ref.Step.apply, Group.sampleStop, Group.sampleStateDecl, Group.groupSample, Shared.empty,
          Ref.upd, if_pos]
    exact ⟨Group.stopCoreGroupStep, SysStepUsesRules.extStep rfl BName.stopCore Group.sWait
      Group.sStop Group.eStop hrule sWait_gateStop, hrule⟩
  · constructor
    · exact SysRun.cons Group.mapGroupStep (SysRun.cons Group.stateDeclGroupStep
        (SysRun.cons Group.waitInterruptGroupStep
          (SysRun.cons Group.stopCoreGroupStep (SysRun.nil Group.sStop))))
    · constructor
      · intro h
        cases h
      constructor
      · intro h
        cases h
      constructor
      · intro h
        cases h
      constructor
      · intro h
        cases h
      constructor
      · intro h
        cases h
      · intro h
        cases h

end Gabbro.Core.Base.Impl
