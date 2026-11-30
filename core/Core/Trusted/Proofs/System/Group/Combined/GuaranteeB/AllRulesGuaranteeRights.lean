module

public import Core.Trusted.Proofs.System.Group.Combined.AllRules
public import Core.Trusted.Proofs.System.Group.Combined.AllRulesRefines
public import Core.Trusted.Proofs.System.Group.Combined.GuaranteeB.AllRulesGuaranteeRightsRules
public import Core.Trusted.Proofs.System.Simulates
public import Core.Trusted.Simulation
public import Core.Trusted.Properties2
public import Core.Trusted.Proofs.System.Discharge.Memory
public import Core.Trusted.Proofs.System.Group.Memory.Bundle
public import Core.Trusted.Proofs.System.Group.Memory.Rules

/-
  Combination: every field of `allRules` only shrinks rights, and a system run over the combined
  rules refines a rights-shrinking reference run.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

/-- Every field of the combined record carries the guarantee. -/
theorem allRules_guarantee_rightsOnlyShrink :
    GroupRulesGuarantee (Ref.rightsOnlyShrinkAt) allRules := by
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
    | exact spawnRule_rights
    | exact joinRule_rights
    | exact lockAcquireRule_rights _
    | exact lockReleaseRule_rights
    | exact waitConditionRule_rights _
    | exact askRule_rights
    | exact consumeAnswerRule_rights
    | exact emitRule_rights
    | exact releaseRule_rights
    | exact deviceReadRule_rights
    | exact deviceWriteRule_rights
    | exact deviceFallibleReadRule_rights
    | exact deviceTransitionRule_rights
    | exact deviceConsumeRule_rights
    | exact deviceLendRule_rights
    | exact deviceTakeBackRule_rights
    | exact mapRule_rights
    | exact unmapRule_rights
    | exact protectRule_rights
    | exact flushRule_rights
    | exact stateDeclRule_rights
    | exact jumpRule_rights
    | exact jumpLongRule_rights
    | exact entryDeclRule_rights
    | exact waitInterruptRule_rights
    | exact stopCoreRule_rights
    | exact persistRule_rights
    | exact protectedReadRule_rights
    | exact redundantCompareRule_rights
    | exact laneRule_rights
    | exact barrierRule_rights
    | exact specialCellRule_rights
    | exact clockReadRule_rights
    | exact suspendSystemRule_rights
    | exact suspendCoreRule_rights
    | exact resumeArrivalRule_rights
    | exact keyCreateRule_rights
    | exact nonceCreateRule_rights
    | exact wrapRule_rights
    | exact measureRule_rights
    | exact attestRule_rights
    | exact eraseHighRule_rights
    | (apply memGuard_guarantee
       intro s step h
       rcases h with ⟨_, hshape, hprop⟩
       cases step <;>
         simp only [Ref.rightsOnlyShrinkAt, Memory.allocShape, Memory.freeShape, Memory.readShape,
           Memory.writeShape, Memory.rmwShape, Memory.acquireShape, Memory.releaseShape,
           Memory.grantShape, Memory.quarantineShape, Memory.takeBackShape, Memory.fenceShape,
           Memory.regionProp, Memory.accessProp, Memory.transferProp, Memory.fenceProp,
           Memory.takeBackProp] at hshape hprop ⊢)

/-- A system run refines a reference run satisfying `RightsOnlyShrink`. -/
def SystemRunRightsOnlyShrinkAussage : Prop :=
  ∀ (rules : GroupRules), GroupRulesRefinesAussage rules →
    GroupRulesGuarantee Ref.rightsOnlyShrinkAt rules →
    ∀ {s u : BaseSystem} {es : SysEvents} {hrun : SysRun s es u},
      SysRunUsesRules rules hrun →
      ∃ steps : Ref.Run, u.toRef = Ref.State.after s.toRef steps ∧
        Ref.RightsOnlyShrink s.toRef steps

theorem systemRun_rightsOnlyShrink : SystemRunRightsOnlyShrinkAussage := by
  intro rules hrefs hg s u es hrun huses
  have hs := Ref.simulates_allSteps (rulesStep_simulates rules hrefs)
    (rulesStep_visible (P := Ref.rightsOnlyShrinkAt) hg hrefs) (sysRun_reaches rules huses)
  simpa only [Ref.RightsOnlyShrink] using hs

/-- A run over the combined rules refines a rights-shrinking reference run. -/
def SystemRunRightsOnlyShrinkAllRulesAussage : Prop :=
  ∀ {s u : BaseSystem} {es : SysEvents} {hrun : SysRun s es u},
    SysRunUsesRules allRules hrun →
    ∃ steps : Ref.Run, u.toRef = Ref.State.after s.toRef steps ∧
      Ref.RightsOnlyShrink s.toRef steps

theorem systemRun_rightsOnlyShrink_allRules : SystemRunRightsOnlyShrinkAllRulesAussage := by
  intro s u es hrun huses
  exact systemRun_rightsOnlyShrink allRules allRules_refines
    allRules_guarantee_rightsOnlyShrink huses

