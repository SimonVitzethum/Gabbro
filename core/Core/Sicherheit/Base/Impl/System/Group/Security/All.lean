module

public import Core.Sicherheit.Base.Impl.System.Group.Security.Common
public import Core.Sicherheit.Base.Impl.System.Group.Security.KeyCreate
public import Core.Sicherheit.Base.Impl.System.Group.Security.NonceCreate
public import Core.Sicherheit.Base.Impl.System.Group.Security.Wrap
public import Core.Sicherheit.Base.Impl.System.Group.Security.Measure
public import Core.Sicherheit.Base.Impl.System.Group.Security.Attest
public import Core.Sicherheit.Base.Impl.System.Group.Security.EraseHigh

/-
  The combined security rule set and one non-empty run. Every field is set only by its own rules
  function; the other fifty fields stay closed. The run uses all six rules over two contexts.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ref
open Gabbro.Core.Crypto

/-- All six security fields, each set only by its own rules function. -/
def securityRules : GroupRules :=
  eraseHighRules (attestRules (measureRules (wrapRules (nonceCreateRules (keyCreateRules GroupRules.empty)))))

def attestOp0 : AttestOp := ⟨1, ⟨2, 0, 0⟩, 0⟩

def sec0 : BaseSystem := groupStart
def sec1 : BaseSystem := allocApply sec0 keyCreateOp0
def sec2 : BaseSystem := allocApply sec1 nonceCreateOp0
def sec3 : BaseSystem := wrapApply sec2 wrapOp0
def sec4 : BaseSystem := accessApply sec3 measureOp0
def sec5 : BaseSystem := attestApply sec4 attestOp0
def sec6 : BaseSystem := accessApply sec5 eraseOp0

def secEv1 : Option BaseEvent := some (.ref (allocStep keyCreateOp0))
def secEv2 : Option BaseEvent := some (.ref (allocStep nonceCreateOp0))
def secEv3 : Option BaseEvent := some (.ref (wrapStep sec2 wrapOp0))
def secEv4 : Option BaseEvent := some (.ref (accessStep sec3 measureOp0))
def secEv5 : Option BaseEvent := some (.ref (attestStep sec4 attestOp0))
def secEv6 : Option BaseEvent := some (.ref (accessStep sec5 eraseOp0))

theorem sec2_wrapCan : wrapCan sec2 wrapOp0 := by
  unfold wrapCan wrapEnv
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · change (⟨100, 0, true, 0⟩ : Ref.Cap) ∈ (allocApply sec1 nonceCreateOp0).toRef.held 0
      rw [allocHeld_other sec1 nonceCreateOp0 0 (by decide : (0 : Nat) ≠ 1)]
      exact allocCap_held groupStart keyCreateOp0
    · refine ⟨allocCell groupStart keyCreateOp0, ?_, rfl, rfl⟩
      change (allocApply sec1 nonceCreateOp0).toRef.cells 100 = some (allocCell groupStart keyCreateOp0)
      rw [allocCells_other sec1 nonceCreateOp0 100 (by decide : (100 : Nat) ≠ 200)]
      exact allocCells_self groupStart keyCreateOp0
  · simp only [algorithmAdmissible, wrapEnv, wrapOp0, reduceCtorEq, and_self, true_and, and_true]
    constructor
    · decide
    · intro h
      exact h
  · constructor
    · simp only [keyUsable, keyCell, wrapEnv]
      dsimp [wrapOp0]
      have hcell100 : sec2.toRef.cells 100 = some (allocCell groupStart keyCreateOp0) := by
        change (allocApply sec1 nonceCreateOp0).toRef.cells 100 = some (allocCell groupStart keyCreateOp0)
        rw [allocCells_other sec1 nonceCreateOp0 100 (by decide : (100 : Nat) ≠ 200)]
        exact allocCells_self groupStart keyCreateOp0
      rw [hcell100]
      simp only [allocCell, keyCreateOp0, reduceCtorEq, and_self, true_and, and_true]
    · simp only [nonceFresh, wrapEnv]
      dsimp [wrapOp0]
      have hcell200 : sec2.toRef.cells 200 = some (allocCell sec1 nonceCreateOp0) := by
        change (allocApply sec1 nonceCreateOp0).toRef.cells 200 = some (allocCell sec1 nonceCreateOp0)
        exact allocCells_self sec1 nonceCreateOp0
      rw [hcell200]
      simp only [allocCell, nonceCreateOp0, sec2, sec1, sec0, groupStart, allocApply,
        BaseSystem.withShared, BaseSystem.withContext, allocShared, BaseSystem.toRef,
        BaseSystem.empty, Shared.empty, List.not_mem_nil, not_false_eq_true,
        reduceCtorEq, and_self, true_and, and_true]

theorem sec3_measureCan : accessCan sec3 measureOp0 := by
  unfold accessCan
  refine ⟨allocCell sec1 nonceCreateOp0, rfl, ?_, rfl, rfl, ?_, ?_, ?_⟩
  · change (⟨200, 0, true, 0⟩ : Ref.Cap) ∈ sec2.toRef.held 1
    exact allocCap_held sec1 nonceCreateOp0
  · intro h
    cases h
  · exact Nat.succ_pos _
  · exact Or.inl rfl

theorem sec5_eraseCan : accessCan sec5 eraseOp0 := by
  unfold accessCan
  refine ⟨allocCell sec1 nonceCreateOp0, rfl, ?_, rfl, rfl, ?_, ?_, ?_⟩
  · change (⟨200, 0, true, 0⟩ : Ref.Cap) ∈ sec2.toRef.held 1
    exact allocCap_held sec1 nonceCreateOp0
  · intro h
    cases h
  · exact Nat.succ_pos _
  · exact Or.inr rfl

theorem secStep1 : SysStep sec0 secEv1 sec1 := by
  refine SysStep.secStep securityRules .keyCreate sec0 sec1 secEv1 ?_
  change keyCreateRule sec0 secEv1 sec1
  refine ⟨keyCreateOp0, ?_, ?_⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, allocFresh_none 100 1, rfl⟩

theorem secStep2 : SysStep sec1 secEv2 sec2 := by
  refine SysStep.secStep securityRules .nonceCreate sec1 sec2 secEv2 ?_
  change nonceCreateRule sec1 secEv2 sec2
  refine ⟨nonceCreateOp0, ?_, ?_⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, allocCan_next groupStart keyCreateOp0 nonceCreateOp0
      (allocFresh_none 200 1) (Or.inl (by decide)), rfl⟩

theorem secStep3 : SysStep sec2 secEv3 sec3 := by
  refine SysStep.secStep securityRules .wrap sec2 sec3 secEv3 ?_
  change wrapRule sec2 secEv3 sec3
  refine ⟨wrapOp0, ?_⟩
  exact ⟨rfl, sec2_wrapCan, rfl⟩

theorem secStep4 : SysStep sec3 secEv4 sec4 := by
  refine SysStep.secStep securityRules .measure sec3 sec4 secEv4 ?_
  change measureRule sec3 secEv4 sec4
  refine ⟨measureOp0, rfl, ?_⟩
  exact ⟨rfl, sec3_measureCan, rfl⟩

theorem secStep5 : SysStep sec4 secEv5 sec5 := by
  refine SysStep.secStep securityRules .attest sec4 sec5 secEv5 ?_
  change attestRule sec4 secEv5 sec5
  refine ⟨attestOp0, ?_⟩
  exact ⟨rfl, by unfold attestCan; decide, rfl⟩

theorem secStep6 : SysStep sec5 secEv6 sec6 := by
  refine SysStep.secStep securityRules .eraseHigh sec5 sec6 secEv6 ?_
  change eraseHighRule sec5 secEv6 sec6
  refine ⟨eraseOp0, ?_, ?_⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, sec5_eraseCan, rfl⟩

/-- Six real security steps over two contexts form a non-empty run. -/
def SecurityGroupSatisfiableAussage : Prop :=
  ∃ (a b c d e f g : BaseSystem),
    a.contexts 0 = some c0 ∧ a.contexts 1 = some c0 ∧
    SysStep a secEv1 b ∧ SysStep b secEv2 c ∧ SysStep c secEv3 d ∧
    SysStep d secEv4 e ∧ SysStep e secEv5 f ∧ SysStep f secEv6 g ∧
    SysRun a [secEv1, secEv2, secEv3, secEv4, secEv5, secEv6] g

theorem securityGroup_satisfiable : SecurityGroupSatisfiableAussage := by
  refine ⟨sec0, sec1, sec2, sec3, sec4, sec5, sec6, rfl, rfl,
    secStep1, secStep2, secStep3, secStep4, secStep5, secStep6, ?_⟩
  exact SysRun.cons secStep1 (SysRun.cons secStep2 (SysRun.cons secStep3
    (SysRun.cons secStep4 (SysRun.cons secStep5 (SysRun.cons secStep6 (SysRun.nil sec6))))))

end Gabbro.Core.Base.Impl
