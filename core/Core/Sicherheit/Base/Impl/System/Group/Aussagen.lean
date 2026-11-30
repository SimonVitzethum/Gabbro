module

public import Core.Sicherheit.Base.Impl.System.Group.AddressSpace
public import Core.Sicherheit.Base.Impl.System.Group.Execution
public import Core.Sicherheit.Base.Impl.System.Group.Control
public import Core.Sicherheit.Base.Impl.Satisfiable

/-
  The ten rules of external group part two, bundled over an arbitrary rule record, plus their
  joint statements. `externalRules` overwrites only this group's ten fields; every other group
  keeps whatever the caller supplied. The satisfiable run has four steps over two contexts: one
  real `Ref.alloc` step and three silent steps whose success premise is proved, not assumed.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl.Group

open Gabbro.Core.Ref

def externalRules (r : GroupRules) : GroupRules :=
  { r with
    map := mapRule
    unmap := unmapRule
    protect := protectRule
    flush := flushRule
    stateDecl := stateDeclRule
    jump := jumpRule
    jumpLong := jumpLongRule
    entryDecl := entryDeclRule
    waitInterrupt := waitInterruptRule
    stopCore := stopCoreRule }

/-- The concrete bundle used by the satisfiable run. -/
def externalGroupRules : GroupRules := externalRules GroupRules.empty

/-- A small system with a live data cell at 10 held by context 0 and a second live context. -/
def groupSampleCell : Ref.Cell :=
  { size := 4, owner := 0, gen := 0, label := 0, kind := .data, purpose := 0, state := .live }

def groupSampleCap : Ref.Cap := { loc := 10, gen := 0, write := true }

def groupSample : BaseSystem where
  contexts := fun c => if c = 0 then some c0 else if c = 1 then some c0 else none
  domain := fun c => c
  status := fun _ => .running
  shared := { (Shared.empty (fun c => c)) with
    cells := fun b => if b = 10 then some groupSampleCell else none
    held := fun c => if c = 0 then [groupSampleCap] else [] }

def sampleMap : MapReq := { c := 0, space := 0, base := 20, size := 4, label := 0, dur := 0 }
def sampleStateDecl : StateDeclReq := { c := 1, state := 7 }
def sampleWait : WaitInterruptReq := { c := 1, vector := 7 }
def sampleStop : StopCoreReq := { c := 0, core := 0 }

theorem groupSample_active0 : Active groupSample 0 := by
  refine ⟨?_, rfl⟩
  change (if (0 : Nat) = 0 then some c0 else if 0 = 1 then some c0 else none) ≠ none
  rw [if_pos rfl]
  exact Option.some_ne_none c0

theorem groupSample_active1 : Active groupSample 1 := by
  refine ⟨?_, rfl⟩
  change (if (1 : Nat) = 0 then some c0 else if 1 = 1 then some c0 else none) ≠ none
  rw [if_neg (by omega), if_pos rfl]
  exact Option.some_ne_none c0

theorem groupSample_usable0 : Ref.Usable groupSample.toRef 0 groupSampleCap := by
  refine ⟨?_, ?_⟩
  · simp only [BaseSystem.toRef, groupSample, if_pos, groupSampleCap, List.mem_singleton]
  · refine ⟨groupSampleCell, ?_, ?_, ?_⟩
    · simp only [BaseSystem.toRef, groupSample, groupSampleCap]
      rfl
    · simp only [BaseSystem.toRef, groupSample, if_pos, groupSampleCell, groupSampleCap]
    · simp only [groupSampleCell, groupSampleCap]

theorem groupSample_mapOk : mapOk groupSample sampleMap := by
  refine ⟨groupSample_active0, ?_⟩
  refine ⟨?free, ?second⟩
  · intro b cell hb hlive
    by_cases hb10 : b = 10
    · subst b
      simp only [groupSample] at hb
      change some groupSampleCell = some cell at hb
      injection hb with hc
      subst cell
      change 10 + 4 ≤ 20 ∨ 20 + 4 ≤ 10
      left
      decide
    · have hnone : groupSample.shared.cells b = none := by
        simp only [groupSample, if_neg hb10]
      rw [hnone] at hb
      cases hb
  · intro cell hb
    have hnone : groupSample.shared.cells sampleMap.base = none := by
      simp only [sampleMap, groupSample, if_neg (by omega : 20 ≠ 10)]
    rw [hnone] at hb
    cases hb

theorem groupSample_stopCoreOk : stopCoreOk groupSample sampleStop := by
  exact ⟨groupSample_active0, rfl⟩

/-- Joint satisfiability of the premises: every premise bundle of this group holds at once. -/
theorem externalGroupPremises_erfuellbar :
    mapOk groupSample sampleMap ∧
      Ref.Usable groupSample.toRef 0 groupSampleCap ∧
      Active groupSample 0 ∧ Active groupSample 1 ∧
      stopCoreOk groupSample sampleStop := by
  exact ⟨groupSample_mapOk, groupSample_usable0, groupSample_active0, groupSample_active1,
    groupSample_stopCoreOk⟩

def s1 : BaseSystem := applyStep groupSample (mapStep sampleMap)

def e1 : Option BaseEvent := some (.ref (mapStep sampleMap))
def e2 : Option BaseEvent := none
def eDecl : Option BaseEvent := some (.ref (.declare 1 7))
def eWait : Option BaseEvent := some (.ref (waitInterruptStep sampleWait))
def eStop : Option BaseEvent := some (.ref (stopCoreStep sampleStop))
def s2 : BaseSystem := applyStep s1 (stateDeclStep sampleStateDecl)
def sWait : BaseSystem := applyStep s2 (waitInterruptStep sampleWait)
def sStop : BaseSystem := applyStep sWait (stopCoreStep sampleStop)

theorem mapGroupStep : SysStep groupSample e1 s1 := by
  apply SysStep.extStep externalGroupRules BName.map groupSample s1 e1
  change ∃ p : MapReq, ruleFrom (fun u => mapOk u p) (some (mapStep p))
    (fun u => applyStep u (mapStep p)) ErrorKind.accessWithoutHandle groupSample e1 s1
  exact ⟨sampleMap, Or.inl ⟨groupSample_mapOk, rfl, rfl⟩⟩

theorem stateDeclGroupStep : SysStep s1 eDecl s2 := by
  apply SysStep.extStep externalGroupRules BName.stateDecl s1 s2 eDecl
  change ∃ p : StateDeclReq, ruleFrom (fun u => stateDeclOk u p) (some (stateDeclStep p))
    (fun u => applyStep u (stateDeclStep p)) ErrorKind.accessWithoutHandle s1 eDecl s2
  exact ⟨sampleStateDecl, Or.inl
    ⟨applyStep_active groupSample (mapStep sampleMap) 1 groupSample_active1, rfl, rfl⟩⟩

theorem waitInterruptGroupStep : SysStep s2 eWait sWait := by
  apply SysStep.extStep externalGroupRules BName.waitInterrupt s2 sWait eWait
  change ∃ p : WaitInterruptReq, ruleFrom (fun u => waitInterruptOk u p) (some (waitInterruptStep p))
    (fun u => applyStep u (waitInterruptStep p)) ErrorKind.accessWithoutHandle s2 eWait sWait
  exact ⟨sampleWait, Or.inl
    ⟨⟨applyStep_active groupSample (stateDeclStep sampleStateDecl) 1
        (applyStep_active groupSample (mapStep sampleMap) 1 groupSample_active1), rfl⟩, rfl, rfl⟩⟩

theorem stopCoreGroupStep : SysStep sWait eStop sStop := by
  apply SysStep.extStep externalGroupRules BName.stopCore sWait sStop eStop
  change ∃ p : StopCoreReq, ruleFrom (fun u => stopCoreOk u p) (some (stopCoreStep p))
    (fun u => applyStep u (stopCoreStep p)) ErrorKind.accessWithoutHandle sWait eStop sStop
  refine ⟨sampleStop, Or.inl ⟨?_, rfl, rfl⟩⟩
  refine ⟨⟨?_, rfl⟩, ?_⟩
  · exact applyStep_active s2 (waitInterruptStep sampleWait) 0
      (applyStep_active groupSample (stateDeclStep sampleStateDecl) 0
        (applyStep_active groupSample (mapStep sampleMap) 0 groupSample_active0))
  · simp only [sWait, s2, s1, applyStep, BaseSystem.toRef, Ref.Step.apply, sampleStop,
      sampleStateDecl, groupSample, Shared.empty, Ref.upd, if_pos]

def ExternalGroupSatisfiableAussage : Prop :=
  ∃ (s t : BaseSystem) (es : SysEvents),
    s.contexts 0 ≠ none ∧ s.contexts 1 ≠ none ∧ es.length ≥ 3 ∧ SysRun s es t

theorem externalGroup_satisfiable : ExternalGroupSatisfiableAussage := by
  refine ⟨groupSample, sStop, [e1, eDecl, eWait, eStop], ?_, ?_, ?_, ?_⟩
  · change (if (0 : Nat) = 0 then some c0 else if 0 = 1 then some c0 else none) ≠ none
    rw [if_pos rfl]
    exact Option.some_ne_none c0
  · change (if (1 : Nat) = 0 then some c0 else if 1 = 1 then some c0 else none) ≠ none
    rw [if_neg (by omega), if_pos rfl]
    exact Option.some_ne_none c0
  · simp only [List.length_cons, List.length_nil]
    omega
  · exact SysRun.cons mapGroupStep (SysRun.cons stateDeclGroupStep
      (SysRun.cons waitInterruptGroupStep (SysRun.cons stopCoreGroupStep (SysRun.nil sStop))))

def ExternalGroupToRefAussage : Prop :=
  mapCase ∧ unmapCase ∧ protectCase ∧ flushCase ∧ stateDeclCase ∧ jumpCase ∧
    jumpLongCase ∧ entryDeclCase ∧ waitInterruptCase ∧ stopCoreCase

theorem externalGroup_toRef : ExternalGroupToRefAussage := by
  exact ⟨map_case, unmap_case, protect_case, flush_case, stateDecl_case, jump_case,
    jumpLong_case, entryDecl_case, waitInterrupt_case, stopCore_case⟩

def ExternalGroupErrorIffAussage : Prop :=
  mapErrorIff ∧ unmapErrorIff ∧ protectErrorIff ∧ flushErrorIff ∧ stateDeclErrorIff ∧
    jumpErrorIff ∧ jumpLongErrorIff ∧ entryDeclErrorIff ∧ waitInterruptErrorIff ∧ stopCoreErrorIff

theorem externalGroup_errorIff : ExternalGroupErrorIffAussage := by
  exact ⟨map_errorIff, unmap_errorIff, protect_errorIff, flush_errorIff, stateDecl_errorIff,
    jump_errorIff, jumpLong_errorIff, entryDecl_errorIff, waitInterrupt_errorIff,
    stopCore_errorIff⟩

def ExternalGroupFrameAussage : Prop :=
  mapFrame ∧ unmapFrame ∧ protectFrame ∧ flushFrame ∧ stateDeclFrame ∧ jumpFrame ∧
    jumpLongFrame ∧ entryDeclFrame ∧ waitInterruptFrame ∧ stopCoreFrame

theorem externalGroup_frame : ExternalGroupFrameAussage := by
  exact ⟨map_frame, unmap_frame, protect_frame, flush_frame, stateDecl_frame, jump_frame,
    jumpLong_frame, entryDecl_frame, waitInterrupt_frame, stopCore_frame⟩

end Gabbro.Core.Base.Impl.Group
