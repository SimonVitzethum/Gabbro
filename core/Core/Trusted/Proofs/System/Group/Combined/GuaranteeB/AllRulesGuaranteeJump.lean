module

public import Core.Trusted.Proofs.System.Group.Combined.AllRules
public import Core.Trusted.Proofs.System.Group.Combined.AllRulesRefines
public import Core.Trusted.Proofs.System.Group.Combined.GuaranteeB.AllRulesGuaranteeJumpRules
public import Core.Trusted.Proofs.System.Simulates
public import Core.Trusted.Simulation
public import Core.Trusted.Properties2
public import Core.Trusted.Proofs.System.Discharge.Memory
public import Core.Trusted.Proofs.System.Group.Memory.Bundle
public import Core.Trusted.Proofs.System.Group.Memory.Rules

/-
  Combination: every field of `allRules` jumps only to declared states, and a system run over the
  combined rules refines a jump-declared reference run.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

/-- Every field of the combined record carries the guarantee. -/
theorem allRules_guarantee_jumpDeclared :
    GroupRulesGuarantee (Ref.jumpDeclaredAt) allRules := by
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
    | exact spawnRule_jump
    | exact joinRule_jump
    | exact lockAcquireRule_jump _
    | exact lockReleaseRule_jump
    | exact waitConditionRule_jump _
    | exact askRule_jump
    | exact consumeAnswerRule_jump
    | exact emitRule_jump
    | exact releaseRule_jump
    | exact deviceReadRule_jump
    | exact deviceWriteRule_jump
    | exact deviceFallibleReadRule_jump
    | exact deviceTransitionRule_jump
    | exact deviceConsumeRule_jump
    | exact deviceLendRule_jump
    | exact deviceTakeBackRule_jump
    | exact mapRule_jump
    | exact unmapRule_jump
    | exact protectRule_jump
    | exact flushRule_jump
    | exact stateDeclRule_jump
    | exact jumpRule_jump
    | exact jumpLongRule_jump
    | exact entryDeclRule_jump
    | exact waitInterruptRule_jump
    | exact stopCoreRule_jump
    | exact persistRule_jump
    | exact protectedReadRule_jump
    | exact redundantCompareRule_jump
    | exact laneRule_jump
    | exact barrierRule_jump
    | exact specialCellRule_jump
    | exact clockReadRule_jump
    | exact suspendSystemRule_jump
    | exact suspendCoreRule_jump
    | exact resumeArrivalRule_jump
    | exact keyCreateRule_jump
    | exact nonceCreateRule_jump
    | exact wrapRule_jump
    | exact measureRule_jump
    | exact attestRule_jump
    | exact eraseHighRule_jump
    | (apply memGuard_guarantee
       intro s step h
       rcases h with ⟨_, hshape, hprop⟩
       cases step <;>
         simp only [Ref.jumpDeclaredAt, Memory.allocShape, Memory.freeShape, Memory.readShape,
           Memory.writeShape, Memory.rmwShape, Memory.acquireShape, Memory.releaseShape,
           Memory.grantShape, Memory.quarantineShape, Memory.takeBackShape, Memory.fenceShape,
           Memory.regionProp, Memory.accessProp, Memory.transferProp, Memory.fenceProp,
           Memory.takeBackProp] at hshape hprop ⊢)

/-- A system run refines a reference run satisfying `JumpDeclared`. -/
def SystemRunJumpDeclaredAussage : Prop :=
  ∀ (rules : GroupRules), GroupRulesRefinesAussage rules →
    GroupRulesGuarantee Ref.jumpDeclaredAt rules →
    ∀ {s u : BaseSystem} {es : SysEvents} {hrun : SysRun s es u},
      SysRunUsesRules rules hrun →
      ∃ steps : Ref.Run, u.toRef = Ref.State.after s.toRef steps ∧
        Ref.JumpDeclared s.toRef steps

theorem systemRun_jumpDeclared : SystemRunJumpDeclaredAussage := by
  intro rules hrefs hg s u es hrun huses
  have hs := Ref.simulates_allSteps (rulesStep_simulates rules hrefs)
    (rulesStep_visible (P := Ref.jumpDeclaredAt) hg hrefs) (sysRun_reaches rules huses)
  simpa only [Ref.JumpDeclared] using hs

/-- A run over the combined rules refines a jump-declared reference run. -/
def SystemRunJumpDeclaredAllRulesAussage : Prop :=
  ∀ {s u : BaseSystem} {es : SysEvents} {hrun : SysRun s es u},
    SysRunUsesRules allRules hrun →
    ∃ steps : Ref.Run, u.toRef = Ref.State.after s.toRef steps ∧
      Ref.JumpDeclared s.toRef steps

theorem systemRun_jumpDeclared_allRules : SystemRunJumpDeclaredAllRulesAussage := by
  intro s u es hrun huses
  exact systemRun_jumpDeclared allRules allRules_refines
    allRules_guarantee_jumpDeclared huses

