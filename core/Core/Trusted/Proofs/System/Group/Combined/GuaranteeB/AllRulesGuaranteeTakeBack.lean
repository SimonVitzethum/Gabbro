module

public import Core.Trusted.Proofs.System.Group.Combined.AllRules
public import Core.Trusted.Proofs.System.Group.Combined.AllRulesRefines
public import Core.Trusted.Proofs.System.Group.Combined.GuaranteeB.AllRulesGuaranteeTakeBackRules
public import Core.Trusted.Proofs.System.Group.External.DeviceControl
public import Core.Trusted.Proofs.System.Simulates
public import Core.Trusted.Simulation
public import Core.Trusted.Properties2
public import Core.Trusted.Proofs.System.Discharge.Memory
public import Core.Trusted.Proofs.System.Group.Memory.Bundle
public import Core.Trusted.Proofs.System.Group.Memory.Rules

/-
  Combination: every field of `allRules` takes handles back only after erasure, and a system run
  over the combined rules refines an erasure-ordered reference run. The two non-trivial cases are
  the memory take-back and the device take-back, whose premises require the erased cell.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

/-- A memory take-back ends the life of an erased cell; an error carries nothing. -/
theorem memTakeBackRule_takeBackOrder :
    GroupRuleGuarantee Ref.takeBackOrderAt Memory.memTakeBackRule := by
  apply memGuard_guarantee
  intro s step h
  exact Memory.takeBack_order s step h

/-- A device take-back ends the life of an erased cell; an error carries nothing. -/
theorem deviceTakeBackRule_takeBackOrder :
    GroupRuleGuarantee Ref.takeBackOrderAt deviceTakeBackRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with ⟨d, cap, hok, he, ht⟩ | ⟨hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, deviceTakeBackStep, Ref.takeBackOrderAt]
    exact deviceTakeBack_order s c d cap hok
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- Every field of the combined record carries the guarantee. -/
theorem allRules_guarantee_takeBackOrder :
    GroupRulesGuarantee (Ref.takeBackOrderAt) allRules := by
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
    | exact memTakeBackRule_takeBackOrder
    | exact deviceTakeBackRule_takeBackOrder
    | exact spawnRule_takeBack
    | exact joinRule_takeBack
    | exact lockAcquireRule_takeBack _
    | exact lockReleaseRule_takeBack
    | exact waitConditionRule_takeBack _
    | exact askRule_takeBack
    | exact consumeAnswerRule_takeBack
    | exact emitRule_takeBack
    | exact releaseRule_takeBack
    | exact deviceReadRule_takeBack
    | exact deviceWriteRule_takeBack
    | exact deviceFallibleReadRule_takeBack
    | exact deviceTransitionRule_takeBack
    | exact deviceConsumeRule_takeBack
    | exact deviceLendRule_takeBack
    | exact mapRule_takeBack
    | exact unmapRule_takeBack
    | exact protectRule_takeBack
    | exact flushRule_takeBack
    | exact stateDeclRule_takeBack
    | exact jumpRule_takeBack
    | exact jumpLongRule_takeBack
    | exact entryDeclRule_takeBack
    | exact waitInterruptRule_takeBack
    | exact stopCoreRule_takeBack
    | exact persistRule_takeBack
    | exact protectedReadRule_takeBack
    | exact redundantCompareRule_takeBack
    | exact laneRule_takeBack
    | exact barrierRule_takeBack
    | exact specialCellRule_takeBack
    | exact clockReadRule_takeBack
    | exact suspendSystemRule_takeBack
    | exact suspendCoreRule_takeBack
    | exact resumeArrivalRule_takeBack
    | exact keyCreateRule_takeBack
    | exact nonceCreateRule_takeBack
    | exact wrapRule_takeBack
    | exact measureRule_takeBack
    | exact attestRule_takeBack
    | exact eraseHighRule_takeBack
    | (apply memGuard_guarantee
       intro s step h
       rcases h with ⟨_, hshape, hprop⟩
       cases step <;>
         simp only [Ref.takeBackOrderAt, Memory.allocShape, Memory.freeShape, Memory.readShape,
           Memory.writeShape, Memory.rmwShape, Memory.acquireShape, Memory.releaseShape,
           Memory.grantShape, Memory.quarantineShape, Memory.takeBackShape, Memory.fenceShape,
           Memory.regionProp, Memory.accessProp, Memory.transferProp, Memory.fenceProp,
           Memory.takeBackProp] at hshape hprop ⊢)

/-- A system run refines a reference run satisfying `ErasureOrder`. -/
def SystemRunErasureOrderAussage : Prop :=
  ∀ (rules : GroupRules), GroupRulesRefinesAussage rules →
    GroupRulesGuarantee Ref.takeBackOrderAt rules →
    ∀ {s u : BaseSystem} {es : SysEvents} {hrun : SysRun s es u},
      SysRunUsesRules rules hrun →
      ∃ steps : Ref.Run, u.toRef = Ref.State.after s.toRef steps ∧
        Ref.ErasureOrder s.toRef steps

theorem systemRun_erasureOrder : SystemRunErasureOrderAussage := by
  intro rules hrefs hg s u es hrun huses
  have hs := Ref.simulates_allSteps (rulesStep_simulates rules hrefs)
    (rulesStep_visible (P := Ref.takeBackOrderAt) hg hrefs) (sysRun_reaches rules huses)
  simpa only [Ref.ErasureOrder] using hs

/-- A run over the combined rules refines an erasure-ordered reference run. -/
def SystemRunErasureOrderAllRulesAussage : Prop :=
  ∀ {s u : BaseSystem} {es : SysEvents} {hrun : SysRun s es u},
    SysRunUsesRules allRules hrun →
    ∃ steps : Ref.Run, u.toRef = Ref.State.after s.toRef steps ∧
      Ref.ErasureOrder s.toRef steps

theorem systemRun_erasureOrder_allRules : SystemRunErasureOrderAllRulesAussage := by
  intro s u es hrun huses
  exact systemRun_erasureOrder allRules allRules_refines
    allRules_guarantee_takeBackOrder huses

