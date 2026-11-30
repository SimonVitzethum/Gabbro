module

public import Core.Sicherheit.Base.Impl.System.RaceBudget
public import Core.Sicherheit.Base.Impl.System.Group.Aussagen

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
    | exact silentRuleCase_refines Group.waitInterrupt_case
    | exact silentRuleCase_refines Group.stopCore_case
    | exact noRule_refines

/-- A named group field fires in a step using the fixed rule record. -/
def GroupStepFires (rules : GroupRules) (name : BName) (s t : BaseSystem)
    (e : Option BaseEvent) : Prop :=
  ∃ h : SysStep s e t, SysStepUsesRules rules h ∧ rules.rule name s e t

/-- Joint satisfiability: the premise bundle and a non-empty run with four different group steps. -/
def ImplRefinesRefErfuellbarAussage : Prop :=
  ∃ (rules : GroupRules) (s s1 s2 : BaseSystem) (e1 e2 eDecl : Option BaseEvent),
    GroupRulesRefinesAussage rules ∧
    s.contexts 0 ≠ none ∧ s.contexts 1 ≠ none ∧
    GroupStepFires rules BName.map s s1 e1 ∧
    GroupStepFires rules BName.waitInterrupt s1 s1 e2 ∧
    GroupStepFires rules BName.stopCore s1 s1 e2 ∧
    GroupStepFires rules BName.stateDecl s1 s2 eDecl ∧
    SysRun s [e1, e2, e2, eDecl] s2 ∧
    BName.map ≠ BName.stateDecl ∧ BName.map ≠ BName.waitInterrupt ∧
    BName.map ≠ BName.stopCore ∧ BName.stateDecl ≠ BName.waitInterrupt ∧
    BName.stateDecl ≠ BName.stopCore ∧ BName.waitInterrupt ≠ BName.stopCore

theorem impl_refines_ref_erfuellbar : ImplRefinesRefErfuellbarAussage := by
  refine ⟨Group.externalGroupRules, Group.groupSample, Group.s1, Group.s2,
    Group.e1, Group.e2, Group.eDecl, externalRefinesRules, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
      Group.e1 hrule, hrule⟩
  · have hrule : Group.externalGroupRules.rule BName.waitInterrupt Group.s1 Group.e2 Group.s1 := by
      change ∃ p : Group.WaitInterruptReq, Group.ruleFrom (fun u => Group.waitInterruptOk u p) none
        (fun u => u) ErrorKind.accessWithoutHandle Group.s1 Group.e2 Group.s1
      exact ⟨Group.sampleWait, Or.inl ⟨Group.applyStep_active Group.groupSample
        (Group.mapStep Group.sampleMap) 1 Group.groupSample_active1, rfl, rfl⟩⟩
    exact ⟨Group.waitInterruptGroupStep, SysStepUsesRules.extStep rfl BName.waitInterrupt Group.s1
      Group.s1 Group.e2 hrule, hrule⟩
  · have hrule : Group.externalGroupRules.rule BName.stopCore Group.s1 Group.e2 Group.s1 := by
      change ∃ p : Group.StopCoreReq, Group.ruleFrom (fun u => Group.stopCoreOk u p) none
        (fun u => u) ErrorKind.accessWithoutHandle Group.s1 Group.e2 Group.s1
      refine ⟨Group.sampleStop, Or.inl ⟨?_, rfl, rfl⟩⟩
      exact ⟨Group.applyStep_active Group.groupSample (Group.mapStep Group.sampleMap) 0
        Group.groupSample_active0, by
          simp only [Group.s1, Group.applyStep, Group.sampleStop, Group.groupSample, Shared.empty]⟩
    exact ⟨Group.stopCoreGroupStep, SysStepUsesRules.extStep rfl BName.stopCore Group.s1 Group.s1
      Group.e2 hrule, hrule⟩
  · have hrule : Group.externalGroupRules.rule BName.stateDecl Group.s1 Group.eDecl Group.s2 := by
      change ∃ p : Group.StateDeclReq, Group.ruleFrom (fun u => Group.stateDeclOk u p)
        (some (Group.stateDeclStep p)) (fun u => Group.applyStep u (Group.stateDeclStep p))
        ErrorKind.accessWithoutHandle Group.s1 Group.eDecl Group.s2
      exact ⟨Group.sampleStateDecl, Or.inl ⟨Group.applyStep_active Group.groupSample
        (Group.mapStep Group.sampleMap) 1 Group.groupSample_active1, rfl, rfl⟩⟩
    exact ⟨Group.stateDeclGroupStep, SysStepUsesRules.extStep rfl BName.stateDecl Group.s1 Group.s2
      Group.eDecl hrule, hrule⟩
  · constructor
    · exact SysRun.cons Group.mapGroupStep (SysRun.cons Group.waitInterruptGroupStep
        (SysRun.cons Group.stopCoreGroupStep
          (SysRun.cons Group.stateDeclGroupStep (SysRun.nil Group.s2))))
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
