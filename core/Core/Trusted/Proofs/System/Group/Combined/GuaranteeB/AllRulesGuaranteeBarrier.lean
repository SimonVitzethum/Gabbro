module

public import Core.Trusted.Proofs.System.Group.Combined.AllRules
public import Core.Trusted.Proofs.System.Group.Combined.AllRulesRefines
public import Core.Trusted.Proofs.System.Group.Combined.GuaranteeB.AllRulesGuaranteeBarrierRules
public import Core.Trusted.Proofs.System.Simulates
public import Core.Trusted.Simulation
public import Core.Trusted.Properties2
public import Core.Trusted.Proofs.System.Discharge.Memory
public import Core.Trusted.Proofs.System.Group.Memory.Bundle
public import Core.Trusted.Proofs.System.Group.Memory.Rules

/-
  Combination: every field of `allRules` is barrier-complete, and a system run over the combined
  rules refines a barrier-complete reference run.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

/-- Every field of the combined record carries the guarantee. -/
theorem allRules_guarantee_barrierComplete :
    GroupRulesGuarantee (Ref.barrierCompleteAt) allRules := by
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
    | exact spawnRule_barrier
    | exact joinRule_barrier
    | exact lockAcquireRule_barrier _
    | exact lockReleaseRule_barrier
    | exact waitConditionRule_barrier _
    | exact askRule_barrier
    | exact consumeAnswerRule_barrier
    | exact emitRule_barrier
    | exact releaseRule_barrier
    | exact deviceReadRule_barrier
    | exact deviceWriteRule_barrier
    | exact deviceFallibleReadRule_barrier
    | exact deviceTransitionRule_barrier
    | exact deviceConsumeRule_barrier
    | exact deviceLendRule_barrier
    | exact deviceTakeBackRule_barrier
    | exact mapRule_barrier
    | exact unmapRule_barrier
    | exact protectRule_barrier
    | exact flushRule_barrier
    | exact stateDeclRule_barrier
    | exact jumpRule_barrier
    | exact jumpLongRule_barrier
    | exact entryDeclRule_barrier
    | exact waitInterruptRule_barrier
    | exact stopCoreRule_barrier
    | exact persistRule_barrier
    | exact protectedReadRule_barrier
    | exact redundantCompareRule_barrier
    | exact laneRule_barrier
    | exact barrierRule_barrier
    | exact specialCellRule_barrier
    | exact clockReadRule_barrier
    | exact suspendSystemRule_barrier
    | exact suspendCoreRule_barrier
    | exact resumeArrivalRule_barrier
    | exact keyCreateRule_barrier
    | exact nonceCreateRule_barrier
    | exact wrapRule_barrier
    | exact measureRule_barrier
    | exact attestRule_barrier
    | exact eraseHighRule_barrier
    | (apply memGuard_guarantee
       intro s step h
       rcases h with ⟨_, hshape, hprop⟩
       cases step <;>
         simp only [Ref.barrierCompleteAt, Memory.allocShape, Memory.freeShape, Memory.readShape,
           Memory.writeShape, Memory.rmwShape, Memory.acquireShape, Memory.releaseShape,
           Memory.grantShape, Memory.quarantineShape, Memory.takeBackShape, Memory.fenceShape,
           Memory.regionProp, Memory.accessProp, Memory.transferProp, Memory.fenceProp,
           Memory.takeBackProp] at hshape hprop ⊢)

/-- A system run refines a reference run satisfying `BarrierComplete`. -/
def SystemRunBarrierCompleteAussage : Prop :=
  ∀ (rules : GroupRules), GroupRulesRefinesAussage rules →
    GroupRulesGuarantee Ref.barrierCompleteAt rules →
    ∀ {s u : BaseSystem} {es : SysEvents} {hrun : SysRun s es u},
      SysRunUsesRules rules hrun →
      ∃ steps : Ref.Run, u.toRef = Ref.State.after s.toRef steps ∧
        Ref.BarrierComplete s.toRef steps

theorem systemRun_barrierComplete : SystemRunBarrierCompleteAussage := by
  intro rules hrefs hg s u es hrun huses
  have hs := Ref.simulates_allSteps (rulesStep_simulates rules hrefs)
    (rulesStep_visible (P := Ref.barrierCompleteAt) hg hrefs) (sysRun_reaches rules huses)
  simpa only [Ref.BarrierComplete] using hs

/-- A run over the combined rules refines a barrier-complete reference run. -/
def SystemRunBarrierCompleteAllRulesAussage : Prop :=
  ∀ {s u : BaseSystem} {es : SysEvents} {hrun : SysRun s es u},
    SysRunUsesRules allRules hrun →
    ∃ steps : Ref.Run, u.toRef = Ref.State.after s.toRef steps ∧
      Ref.BarrierComplete s.toRef steps

theorem systemRun_barrierComplete_allRules : SystemRunBarrierCompleteAllRulesAussage := by
  intro s u es hrun huses
  exact systemRun_barrierComplete allRules allRules_refines
    allRules_guarantee_barrierComplete huses

