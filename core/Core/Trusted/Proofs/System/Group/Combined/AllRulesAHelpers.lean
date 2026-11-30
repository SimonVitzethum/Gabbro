module

public import Core.Trusted.Proofs.System.Group.Combined.AllRulesGuaranteeAux
public import Core.Trusted.Proofs.System.Group.BExternalPart3
public import Core.Trusted.Proofs.System.Group.Security.All

/-
  Shared helpers for the five per-step guarantees of agent scope A (lock discipline, answer
  provenance, device phase, active-only, crash consistency). The six layer combinators below are
  generic in the property: each takes the field carriers for its own layer and delegates every
  other field to the tail record, exactly like the `refStepGood` combinators of
  `AllRulesGuarantee`. The two projection helpers turn a rule firing with a known emitted event
  into the property, and lift per-context rules to `inAnyContext` and `StepRuleCase` bundles to
  `GroupRuleGuarantee`.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ref
open Gabbro.Core.Base.Impl.Group

/-- Project a rule firing with a known emitted reference step onto the property. -/
theorem guarantee_of_matchA {P : Ref.State → Ref.Step → Prop} {s : BaseSystem}
    {e : Option BaseEvent} {step : Ref.Step}
    (he : BaseEvent.toRefOpt e = some step)
    (hg : match BaseEvent.toRefOpt e with
      | some st => P s.toRef st
      | none => True) : P s.toRef step := by
  simp only [he] at hg
  exact hg

/-- A rule acting in any context carries `P` when every context instance does. -/
theorem anyContext_guaranteeA {P : Ref.State → Ref.Step → Prop} {f : Ref.Ctx → GroupRule}
    (h : ∀ c, GroupRuleGuarantee P (f c)) : GroupRuleGuarantee P (inAnyContext f) := by
  intro s t e hr
  rcases hr with ⟨c, hc⟩
  exact h c s t e hc

/-- A `StepRuleCase` rule carries `P` when its success predicate implies `P` of the emitted step. -/
theorem stepRuleCase_guaranteeA {P : Ref.State → Ref.Step → Prop} {α : Type}
    {P0 : BaseSystem → α → Prop} {step : α → Ref.Step} {rule : GroupRule}
    (hc : Group.StepRuleCase P0 step rule)
    (hP : ∀ (s : BaseSystem) (p : α), P0 s p → P s.toRef (step p)) :
    GroupRuleGuarantee P rule := by
  intro s t e hr
  rcases hc s t e hr with ⟨p, hP0, htref, he, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
    exact hP s p hP0
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A one-step-relation rule carries `P` when every emitted step does. -/
theorem relRule_guaranteeA {P : Ref.State → Ref.Step → Prop} {α : Type} {spec : α → Prop}
    {mkStep : BaseSystem → α → Ref.Step} {mkApply : BaseSystem → α → BaseSystem}
    {can : BaseSystem → α → Prop} {err : BaseSystem → α → ErrorKind}
    {Rel : BaseSystem → α → Option BaseEvent → BaseSystem → Prop} {rule : GroupRule}
    (hrule : ∀ s e t, rule s e t ↔ ∃ o, spec o ∧ Rel s o e t)
    (hsucc : ∀ s o st t, Rel s o (some (.ref st)) t →
      st = mkStep s o ∧ can s o ∧ t = mkApply s o)
    (hnone : ∀ s o t, Rel s o none t → False)
    (hgood : ∀ s o, spec o → can s o → P s.toRef (mkStep s o)) :
    GroupRuleGuarantee P rule := by
  intro s t e hr
  rcases (hrule s e t).mp hr with ⟨o, hspec, hrel⟩
  cases e with
  | none => exact (hnone s o t hrel).elim
  | some ev =>
      cases ev with
      | error k => simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
      | ref st =>
          rcases hsucc s o st t hrel with ⟨hst, hcan, ht⟩
          simp only [BaseEvent.toRefOpt, BaseEvent.toRef, hst]
          exact hgood s o hspec hcan

/-- The security layer carries `P` when each of its six fields does. -/
theorem securityRulesGoodA {P : Ref.State → Ref.Step → Prop}
    (hkey : GroupRuleGuarantee P keyCreateRule)
    (hnonce : GroupRuleGuarantee P nonceCreateRule)
    (hwrap : GroupRuleGuarantee P wrapRule)
    (hmeasure : GroupRuleGuarantee P measureRule)
    (hattest : GroupRuleGuarantee P attestRule)
    (herase : GroupRuleGuarantee P eraseHighRule) :
    GroupRulesGuarantee P securityRules := by
  intro name s t e hr
  cases he : BaseEvent.toRefOpt e with
  | none => simp only [he]
  | some step =>
      simp only [he]
      cases name <;>
        simp only [securityRules, keyCreateRules, nonceCreateRules, wrapRules, measureRules,
          attestRules, eraseHighRules, GroupRules.rule, noRule] at hr ⊢
      all_goals first
        | exact guarantee_of_matchA (t := t) he (hkey s t e hr)
        | exact guarantee_of_matchA (t := t) he (hnonce s t e hr)
        | exact guarantee_of_matchA (t := t) he (hwrap s t e hr)
        | exact guarantee_of_matchA (t := t) he (hmeasure s t e hr)
        | exact guarantee_of_matchA (t := t) he (hattest s t e hr)
        | exact guarantee_of_matchA (t := t) he (herase s t e hr)
        | exfalso; exact hr

/-- The memory layer carries `P` when its own record and the tail record do. -/
theorem memoryRulesGoodA {P : Ref.State → Ref.Step → Prop} {r : GroupRules}
    (hmem : GroupRulesGuarantee P Memory.memGroupRules)
    (hr : GroupRulesGuarantee P r) :
    GroupRulesGuarantee P (Memory.memoryRules r) := by
  intro name s t e hstep
  let nm := name
  cases he : BaseEvent.toRefOpt e with
  | none => simp only [he]
  | some step =>
      simp only [he]
      cases name <;>
        simp only [Memory.memoryRules, GroupRules.rule, noRule] at hstep ⊢
      all_goals first
        | exact guarantee_of_matchA (t := t) he (hmem BName.letRegion s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hmem BName.allocRegion s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hmem BName.freeRegion s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hmem BName.load s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hmem BName.store s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hmem BName.swap s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hmem BName.cas s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hmem BName.fetchAdd s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hmem BName.fence s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hmem BName.confirm s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hmem BName.publish s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hmem BName.grant s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hmem BName.lend s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hmem BName.takeBack s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hr nm s t e hstep)
        | exfalso; exact hstep

/-- The concurrency layer carries `P` when its five fields and the tail record do. -/
theorem concurrencyRulesGoodA {P : Ref.State → Ref.Step → Prop} {r : GroupRules}
    (hacq : GroupRuleGuarantee P (lockAcquireRule concRank))
    (hrel : GroupRuleGuarantee P lockReleaseRule)
    (hwait : GroupRuleGuarantee P (waitConditionRule concRank))
    (hspawn : GroupRuleGuarantee P spawnRule)
    (hjoin : GroupRuleGuarantee P joinRule)
    (hr : GroupRulesGuarantee P r) :
    GroupRulesGuarantee P (concurrencyRules concRank r) := by
  intro name s t e hstep
  let nm := name
  cases he : BaseEvent.toRefOpt e with
  | none => simp only [he]
  | some step =>
      simp only [he]
      cases name <;>
        simp only [concurrencyRules, GroupRules.rule, noRule] at hstep ⊢
      all_goals first
        | exact guarantee_of_matchA (t := t) he (hacq s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hrel s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hwait s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hspawn s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hjoin s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hr nm s t e hstep)
        | exfalso; exact hstep

/-- The external layer carries `P` when its eleven fields and the tail record do. -/
theorem externalRulesGoodA {P : Ref.State → Ref.Step → Prop} {r : GroupRules}
    (hask : GroupRuleGuarantee P askRule)
    (hconsume : GroupRuleGuarantee P consumeAnswerRule)
    (hemit : GroupRuleGuarantee P emitRule)
    (hrelease : GroupRuleGuarantee P releaseRule)
    (hread : GroupRuleGuarantee P deviceReadRule)
    (hwrite : GroupRuleGuarantee P deviceWriteRule)
    (hfallible : GroupRuleGuarantee P deviceFallibleReadRule)
    (htrans : GroupRuleGuarantee P deviceTransitionRule)
    (hconsumeDev : GroupRuleGuarantee P deviceConsumeRule)
    (hlend : GroupRuleGuarantee P deviceLendRule)
    (htakeBack : GroupRuleGuarantee P deviceTakeBackRule)
    (hr : GroupRulesGuarantee P r) :
    GroupRulesGuarantee P (externalRules r) := by
  intro name s t e hstep
  let nm := name
  cases he : BaseEvent.toRefOpt e with
  | none => simp only [he]
  | some step =>
      simp only [he]
      cases name <;>
        simp only [externalRules, GroupRules.rule, noRule] at hstep ⊢
      all_goals first
        | exact guarantee_of_matchA (t := t) he (hask s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hconsume s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hemit s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hrelease s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hread s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hwrite s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hfallible s t e hstep)
        | exact guarantee_of_matchA (t := t) he (htrans s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hconsumeDev s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hlend s t e hstep)
        | exact guarantee_of_matchA (t := t) he (htakeBack s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hr nm s t e hstep)
        | exfalso; exact hstep

/-- The part-two layer carries `P` when its ten fields and the tail record do. -/
theorem groupExternalRulesGoodA {P : Ref.State → Ref.Step → Prop} {r : GroupRules}
    (hmap : GroupRuleGuarantee P Group.mapRule)
    (hunmap : GroupRuleGuarantee P Group.unmapRule)
    (hprotect : GroupRuleGuarantee P Group.protectRule)
    (hflush : GroupRuleGuarantee P Group.flushRule)
    (hstateDecl : GroupRuleGuarantee P Group.stateDeclRule)
    (hjump : GroupRuleGuarantee P Group.jumpRule)
    (hjumpLong : GroupRuleGuarantee P Group.jumpLongRule)
    (hentryDecl : GroupRuleGuarantee P Group.entryDeclRule)
    (hwaitInterrupt : GroupRuleGuarantee P Group.waitInterruptRule)
    (hstopCore : GroupRuleGuarantee P Group.stopCoreRule)
    (hr : GroupRulesGuarantee P r) :
    GroupRulesGuarantee P (Group.externalRules r) := by
  intro name s t e hstep
  let nm := name
  cases he : BaseEvent.toRefOpt e with
  | none => simp only [he]
  | some step =>
      simp only [he]
      cases name <;>
        simp only [Group.externalRules, GroupRules.rule, noRule] at hstep ⊢
      all_goals first
        | exact guarantee_of_matchA (t := t) he (hmap s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hunmap s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hprotect s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hflush s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hstateDecl s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hjump s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hjumpLong s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hentryDecl s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hwaitInterrupt s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hstopCore s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hr nm s t e hstep)
        | exfalso; exact hstep

/-- The part-two layer carries `P` when its bundle over the empty scaffold and the tail do. -/
theorem groupExternalRulesBundleA {P : Ref.State → Ref.Step → Prop} {r : GroupRules}
    (hpart : GroupRulesGuarantee P Group.externalGroupRules)
    (hr : GroupRulesGuarantee P r) :
    GroupRulesGuarantee P (Group.externalRules r) := by
  intro name s t e hstep
  let nm := name
  cases he : BaseEvent.toRefOpt e with
  | none => simp only [he]
  | some step =>
      simp only [he]
      cases name <;>
        simp only [Group.externalRules, GroupRules.rule, noRule] at hstep ⊢
      all_goals first
        | exact guarantee_of_matchA (t := t) he (hpart BName.map s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hpart BName.unmap s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hpart BName.protect s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hpart BName.flush s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hpart BName.stateDecl s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hpart BName.jump s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hpart BName.jumpLong s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hpart BName.entryDecl s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hpart BName.waitInterrupt s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hpart BName.stopCore s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hr nm s t e hstep)
        | exfalso; exact hstep

/-- The part-three layer carries `P` when its ten fields and the tail record do. -/
theorem bExternalPart3RulesGoodA {P : Ref.State → Ref.Step → Prop} {r : GroupRules}
    (hpersist : GroupRuleGuarantee P Group.persistRule)
    (hprotectedRead : GroupRuleGuarantee P Group.protectedReadRule)
    (hredundantCompare : GroupRuleGuarantee P Group.redundantCompareRule)
    (hlane : GroupRuleGuarantee P Group.laneRule)
    (hbarrier : GroupRuleGuarantee P Group.barrierRule)
    (hspecialCell : GroupRuleGuarantee P Group.specialCellRule)
    (hclockRead : GroupRuleGuarantee P Group.clockReadRule)
    (hsuspendSystem : GroupRuleGuarantee P Group.suspendSystemRule)
    (hsuspendCore : GroupRuleGuarantee P Group.suspendCoreRule)
    (hresumeArrival : GroupRuleGuarantee P Group.resumeArrivalRule)
    (hr : GroupRulesGuarantee P r) :
    GroupRulesGuarantee P (Group.bExternalPart3Rules r) := by
  intro name s t e hstep
  let nm := name
  cases he : BaseEvent.toRefOpt e with
  | none => simp only [he]
  | some step =>
      simp only [he]
      cases name <;>
        simp only [Group.bExternalPart3Rules, GroupRules.rule, noRule] at hstep ⊢
      all_goals first
        | exact guarantee_of_matchA (t := t) he (hpersist s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hprotectedRead s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hredundantCompare s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hlane s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hbarrier s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hspecialCell s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hclockRead s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hsuspendSystem s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hsuspendCore s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hresumeArrival s t e hstep)
        | exact guarantee_of_matchA (t := t) he (hr nm s t e hstep)
        | exfalso; exact hstep

end Gabbro.Core.Base.Impl
