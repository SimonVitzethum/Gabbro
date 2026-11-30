module

public import Core.Trusted.Proofs.System.Group.Combined.AllRules
public import Core.Trusted.Proofs.System.Group.Combined.AllRulesRefines
public import Core.Trusted.Proofs.System.Group.Combined.GuaranteeB.AllRulesGuaranteeCtEqRules
public import Core.Trusted.Proofs.System.Simulates
public import Core.Trusted.Simulation
public import Core.Trusted.Properties2
public import Core.Trusted.Proofs.System.Discharge.Memory
public import Core.Trusted.Proofs.System.Group.Memory.Bundle
public import Core.Trusted.Proofs.System.Group.Memory.Rules

/-
  Combination: every field of `allRules` carries the fixed comparison duration, and a system run
  over the combined rules refines a constant-time reference run.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

/-- Every field of the combined record carries the fixed comparison duration. -/
theorem allRules_guarantee_ctEqDur :
    GroupRulesGuarantee (Ref.ctEqDurAt Group.ctEqFixedDur) allRules := by
  intro name
  cases name <;>
    simp only [allRules, Group.bExternalPart3Rules, Group.externalRules, externalRules,
      concurrencyRules, Memory.memoryRules, securityRules, GroupRules.rule, noRule,
      Memory.memLetRegionRule, Memory.memFenceRule, Memory.memAllocRegionRule, Memory.memFreeRegionRule,
      Memory.memLoadRule, Memory.memStoreRule, Memory.memSwapRule, Memory.memCasRule,
      Memory.memFetchAddRule, Memory.memConfirmRule, Memory.memPublishRule, Memory.memGrantRule,
      Memory.memLendRule, Memory.memTakeBackRule]
  all_goals first
    | exact noRule_guarantee _
    | exact silentRule_guarantee _
    | exact spawnRule_ctEq
    | exact joinRule_ctEq
    | exact lockAcquireRule_ctEq _
    | exact lockReleaseRule_ctEq
    | exact waitConditionRule_ctEq _
    | exact askRule_ctEq
    | exact consumeAnswerRule_ctEq
    | exact emitRule_ctEq
    | exact releaseRule_ctEq
    | exact deviceReadRule_ctEq
    | exact deviceWriteRule_ctEq
    | exact deviceFallibleReadRule_ctEq
    | exact deviceTransitionRule_ctEq
    | exact deviceConsumeRule_ctEq
    | exact deviceLendRule_ctEq
    | exact deviceTakeBackRule_ctEq
    | exact mapRule_ctEq
    | exact unmapRule_ctEq
    | exact protectRule_ctEq
    | exact flushRule_ctEq
    | exact stateDeclRule_ctEq
    | exact jumpRule_ctEq
    | exact jumpLongRule_ctEq
    | exact entryDeclRule_ctEq
    | exact waitInterruptRule_ctEq
    | exact stopCoreRule_ctEq
    | exact persistRule_ctEq
    | exact protectedReadRule_ctEq
    | exact redundantCompareRule_ctEq
    | exact laneRule_ctEq
    | exact barrierRule_ctEq
    | exact specialCellRule_ctEq
    | exact clockReadRule_ctEq
    | exact suspendSystemRule_ctEq
    | exact suspendCoreRule_ctEq
    | exact resumeArrivalRule_ctEq
    | exact keyCreateRule_ctEq
    | exact nonceCreateRule_ctEq
    | exact wrapRule_ctEq
    | exact measureRule_ctEq
    | exact attestRule_ctEq
    | exact eraseHighRule_ctEq
    | (apply memGuard_guarantee
       intro s step h
       rcases h with ⟨_, hshape, hprop⟩
       cases step <;>
         simp only [Ref.ctEqDurAt, Memory.allocShape, Memory.freeShape, Memory.readShape,
           Memory.writeShape, Memory.rmwShape, Memory.acquireShape, Memory.releaseShape,
           Memory.grantShape, Memory.quarantineShape, Memory.takeBackShape, Memory.fenceShape,
           Memory.regionProp, Memory.accessProp, Memory.transferProp, Memory.fenceProp,
           Memory.takeBackProp] at hshape hprop ⊢)

/-- A system run refines a reference run satisfying `ConstTime`. -/
def SystemRunConstTimeAussage (d : Nat) : Prop :=
  ∀ (rules : GroupRules), GroupRulesRefinesAussage rules →
    GroupRulesGuarantee (Ref.ctEqDurAt d) rules →
    ∀ {s u : BaseSystem} {es : SysEvents} {hrun : SysRun s es u},
      SysRunUsesRules rules hrun →
      ∃ steps : Ref.Run, u.toRef = Ref.State.after s.toRef steps ∧ Ref.ConstTime d s.toRef steps

theorem systemRun_constTime (d : Nat) : SystemRunConstTimeAussage d := by
  intro rules hrefs hg s u es hrun huses
  have hs := Ref.simulates_allSteps (rulesStep_simulates rules hrefs)
    (rulesStep_visible (P := Ref.ctEqDurAt d) hg hrefs) (sysRun_reaches rules huses)
  simpa only [Ref.ConstTime] using hs

/-- A run over the combined rules refines a constant-time reference run. -/
def SystemRunConstTimeAllRulesAussage : Prop :=
  ∀ {s u : BaseSystem} {es : SysEvents} {hrun : SysRun s es u},
    SysRunUsesRules allRules hrun →
    ∃ steps : Ref.Run, u.toRef = Ref.State.after s.toRef steps ∧
      Ref.ConstTime Group.ctEqFixedDur s.toRef steps

theorem systemRun_constTime_allRules : SystemRunConstTimeAllRulesAussage := by
  intro s u es hrun huses
  exact systemRun_constTime Group.ctEqFixedDur allRules allRules_refines
    allRules_guarantee_ctEqDur huses

