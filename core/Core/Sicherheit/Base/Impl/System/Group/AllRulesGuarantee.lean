module

public import Core.Sicherheit.Base.Impl.System.Group.AllRulesGuaranteeAux
public import Core.Sicherheit.Base.Impl.System.Group.BExternalPart3

/-
  The four part-two and part-three groups each prove `RefGuarantees` for the reference step of a
  successful firing. Together with the memory, core/concurrency, lock, question and device carriers
  this gives every field of `allRules` the six properties that the group Aussagen establish.
  Cryptographic hygiene is excluded exactly for the four device-access fields, where a committed
  counterexample shows the unqualified claim false.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ref
open Gabbro.Core.Base.Impl.Group

/-- A part-three rule whose success Aussage records `RefGuarantees`. -/
theorem persistGood : GroupRuleGuarantee refStepGood Group.persistRule := by
  intro s t e hr
  rcases Group.persist s e t hr with ⟨p, hok, he, htref, hcrash, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
    exact refGood_of_guarantees s.toRef (Group.persistStep p) hg
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

theorem suspendSystemGood : GroupRuleGuarantee refStepGood Group.suspendSystemRule := by
  intro s t e hr
  rcases Group.suspendSystem s e t hr with ⟨c, hctx, he, htref, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
    exact refGood_of_guarantees s.toRef (Group.suspendCoreStep c) hg
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

theorem suspendCoreGood : GroupRuleGuarantee refStepGood Group.suspendCoreRule := by
  intro s t e hr
  rcases Group.suspendCore s e t hr with ⟨c, hok, he, htref, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
    exact refGood_of_guarantees s.toRef (Group.suspendCoreStep c) hg
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

theorem resumeArrivalGood : GroupRuleGuarantee refStepGood Group.resumeArrivalRule := by
  intro s t e hr
  rcases Group.resumeArrival s e t hr with ⟨c, hok, he, htref, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
    exact refGood_of_guarantees s.toRef (Group.resumeArrivalStep c s) hg
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

theorem laneGood : GroupRuleGuarantee refStepGood Group.laneRule := by
  intro s t e hr
  rcases Group.lane s e t hr with ⟨c, lane, hok, he, htref, hact, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
    exact refGood_of_guarantees s.toRef (Group.laneStep c lane) hg
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

theorem barrierGood : GroupRuleGuarantee refStepGood Group.barrierRule := by
  intro s t e hr
  rcases Group.barrier s e t hr with ⟨c, group, hok, he, htref, hcomplete, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
    exact refGood_of_guarantees s.toRef (Group.barrierStep c group) hg
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

theorem specialCellGood : GroupRuleGuarantee refStepGood Group.specialCellRule := by
  intro s t e hr
  rcases Group.specialCell s e t hr with ⟨c, cell, hok, he, htref, hact, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
    exact refGood_of_guarantees s.toRef (Group.specialCellStep c cell) hg
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

theorem redundantCompareGood : GroupRuleGuarantee refStepGood Group.redundantCompareRule := by
  intro s t e hr
  rcases Group.redundantCompare s e t hr with
    ⟨c, a, b, hok, he, htref, hdur, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
    exact refGood_of_guarantees s.toRef (Group.redundantCompareStep c a b) hg
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A clock observation is good at every state. -/
theorem clockReadGood : GroupRuleGuarantee refStepGood Group.clockReadRule := by
  intro s t e hr
  rcases hr with ⟨c, observed, hok, he, ht⟩ | ⟨c, hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, refStepGood, Ref.memorySafeAt,
      Ref.toctouFreeAt, Ref.leakFreeAt, Ref.noDownFlowAt, Ref.cryptoHygienicAt,
      Ref.erasureAt, Ref.confinementAt, and_self]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A protected read proves its memory, answer, leak, confinement and crypto duties in its own
    precondition; the two remaining properties hold of the emitted access. -/
theorem protectedReadGood : GroupRuleGuarantee refStepGood Group.protectedReadRule := by
  intro s t e hr
  rcases hr with ⟨c, via, loc, authBy, hok, he, ht⟩ | ⟨c, via, loc, authBy, hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, refStepGood, Ref.memorySafeAt,
      Ref.noDownFlowAt, Ref.erasureAt]
    rcases hok with ⟨husable, hcell, hnewest, hkey⟩
    rcases hcell with ⟨cell, hcells, hle, hlt⟩
    refine ⟨?_, ?_, ?_, trivial, ?_, ?_, trivial⟩
    · refine ⟨husable, cell, ?_, ?_, ?_, ?_⟩
      · simpa only [BaseSystem.toRef] using hcells
      · simpa only [Group.protectedReadEv] using hle
      · simpa only [Group.protectedReadEv] using hlt
      · intro h
        cases h
    · cases hauth : authBy with
      | none => simp only [Group.protectedReadStep, Ref.toctouFreeAt]
      | some a => simpa only [Group.protectedReadStep, Ref.toctouFreeAt] using hnewest a hauth
    · simp only [Group.protectedReadStep, Ref.leakFreeAt]
    · exact hkey
    · simp only [Group.protectedReadStep, Ref.confinementAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]


theorem refGood_of_match {s t : BaseSystem} {e : Option BaseEvent} {step : Ref.Step}
    (he : BaseEvent.toRefOpt e = some step)
    (hg : match BaseEvent.toRefOpt e with
      | some st => refStepGood s.toRef st
      | none => True) : refStepGood s.toRef step := by
  simp only [he] at hg
  exact hg

theorem goodNoCrypto_of_match {s t : BaseSystem} {e : Option BaseEvent} {step : Ref.Step}
    (he : BaseEvent.toRefOpt e = some step)
    (hg : match BaseEvent.toRefOpt e with
      | some st => goodNoCrypto s.toRef st
      | none => True) : goodNoCrypto s.toRef step := by
  simp only [he] at hg
  exact hg

/-- The security record carries the full bundle for its five concurrency-backed fields and for
    erasure; every other field stays closed. -/
theorem eraseHighGood : GroupRuleGuarantee refStepGood eraseHighRule := by
  apply guaranteesSplit_good (α := AccessOp) (step := fun op => eraseStep op)
    (Q := fun s t op => eraseHighSpec op ∧ accessCan s op ∧
      t.toRef = Ref.Step.apply s.toRef (eraseStep op))
  intro s e t hr
  rcases eraseHighToRef s e t hr with
    ⟨op, hspec, hcan, he, htref, hg⟩ | ⟨k, he, ht⟩
  · exact Or.inl ⟨op, he, hg, hspec, hcan, htref⟩
  · exact Or.inr ⟨k, he, ht⟩

theorem securityRulesGood : GroupRulesGuarantee goodNoCrypto securityRules := by
  intro name s t e hr
  cases he : BaseEvent.toRefOpt e with
  | none => simp only [he]
  | some step =>
      simp only [he]
      cases name <;>
        simp only [securityRules, keyCreateRules, nonceCreateRules, wrapRules, measureRules,
          attestRules, eraseHighRules, GroupRules.rule, noRule] at hr ⊢
      all_goals first
        | exact refGood_to_noCrypto (refGood_of_match (t := t) he (coreConcGuaranteeGood BName.keyCreate s t e hr))
        | exact refGood_to_noCrypto (refGood_of_match (t := t) he (coreConcGuaranteeGood BName.nonceCreate s t e hr))
        | exact refGood_to_noCrypto (refGood_of_match (t := t) he (coreConcGuaranteeGood BName.wrap s t e hr))
        | exact refGood_to_noCrypto (refGood_of_match (t := t) he (coreConcGuaranteeGood BName.measure s t e hr))
        | exact refGood_to_noCrypto (refGood_of_match (t := t) he (coreConcGuaranteeGood BName.attest s t e hr))
        | exact refGood_to_noCrypto (refGood_of_match (t := t) he (eraseHighGood s t e hr))
        | exfalso; exact hr

theorem memoryRulesGood {r : GroupRules} (hr : GroupRulesGuarantee goodNoCrypto r) :
    GroupRulesGuarantee goodNoCrypto (Memory.memoryRules r) := by
  intro name s t e hstep
  let nm := name
  cases he : BaseEvent.toRefOpt e with
  | none => simp only [he]
  | some step =>
      simp only [he] at hr ⊢
      cases name <;>
        simp only [Memory.memoryRules, GroupRules.rule, noRule] at hstep ⊢
      all_goals first
        | exact refGood_to_noCrypto (refGood_of_match (t := t) he (memoryGood BName.letRegion s t e hstep))
        | exact refGood_to_noCrypto (refGood_of_match (t := t) he (memoryGood BName.allocRegion s t e hstep))
        | exact refGood_to_noCrypto (refGood_of_match (t := t) he (memoryGood BName.freeRegion s t e hstep))
        | exact refGood_to_noCrypto (refGood_of_match (t := t) he (memoryGood BName.load s t e hstep))
        | exact refGood_to_noCrypto (refGood_of_match (t := t) he (memoryGood BName.store s t e hstep))
        | exact refGood_to_noCrypto (refGood_of_match (t := t) he (memoryGood BName.swap s t e hstep))
        | exact refGood_to_noCrypto (refGood_of_match (t := t) he (memoryGood BName.cas s t e hstep))
        | exact refGood_to_noCrypto (refGood_of_match (t := t) he (memoryGood BName.fetchAdd s t e hstep))
        | exact refGood_to_noCrypto (refGood_of_match (t := t) he (memoryGood BName.fence s t e hstep))
        | exact refGood_to_noCrypto (refGood_of_match (t := t) he (memoryGood BName.confirm s t e hstep))
        | exact refGood_to_noCrypto (refGood_of_match (t := t) he (memoryGood BName.publish s t e hstep))
        | exact refGood_to_noCrypto (refGood_of_match (t := t) he (memoryGood BName.grant s t e hstep))
        | exact refGood_to_noCrypto (refGood_of_match (t := t) he (memoryGood BName.lend s t e hstep))
        | exact refGood_to_noCrypto (refGood_of_match (t := t) he (memoryGood BName.takeBack s t e hstep))
        | exact goodNoCrypto_of_match (t := t) he (hr nm s t e hstep)
        | exfalso; exact hstep

theorem concurrencyRulesGood {r : GroupRules} (hr : GroupRulesGuarantee goodNoCrypto r) :
    GroupRulesGuarantee goodNoCrypto (concurrencyRules concRank r) := by
  intro name s t e hstep
  let nm := name
  cases he : BaseEvent.toRefOpt e with
  | none => simp only [he]
  | some step =>
      simp only [he] at hr ⊢
      cases name <;>
        simp only [concurrencyRules, GroupRules.rule, noRule] at hstep ⊢
      all_goals first
        | exact refGood_to_noCrypto (refGood_of_match (t := t) he (lockAcquireGood concRank s t e hstep))
        | exact refGood_to_noCrypto (refGood_of_match (t := t) he (lockReleaseGood s t e hstep))
        | exact refGood_to_noCrypto (refGood_of_match (t := t) he (waitConditionGood concRank s t e hstep))
        | exact refGood_to_noCrypto (refGood_of_match (t := t) he (coreConcGuaranteeGood BName.spawn s t e hstep))
        | exact refGood_to_noCrypto (refGood_of_match (t := t) he (coreConcGuaranteeGood BName.join s t e hstep))
        | exact goodNoCrypto_of_match (t := t) he (hr nm s t e hstep)
        | exfalso; exact hstep

theorem externalRulesGood {r : GroupRules} (hr : GroupRulesGuarantee goodNoCrypto r) :
    GroupRulesGuarantee goodNoCrypto (externalRules r) := by
  intro name s t e hstep
  let nm := name
  cases he : BaseEvent.toRefOpt e with
  | none => simp only [he]
  | some step =>
      simp only [he] at hr ⊢
      cases name <;>
        simp only [externalRules, GroupRules.rule, noRule] at hstep ⊢
      all_goals first
        | exact refGood_to_noCrypto (refGood_of_match (t := t) he (askGood s t e hstep))
        | exact refGood_to_noCrypto (refGood_of_match (t := t) he (consumeAnswerGood s t e hstep))
        | exact refGood_to_noCrypto (refGood_of_match (t := t) he (emitGood s t e hstep))
        | exact refGood_to_noCrypto (refGood_of_match (t := t) he (releaseGood s t e hstep))
        | exact goodNoCrypto_of_match (t := t) he (deviceReadGoodNoCrypto s t e hstep)
        | exact goodNoCrypto_of_match (t := t) he (deviceWriteGoodNoCrypto s t e hstep)
        | exact goodNoCrypto_of_match (t := t) he (deviceFallibleReadGoodNoCrypto s t e hstep)
        | exact refGood_to_noCrypto (refGood_of_match (t := t) he (deviceTransitionGood s t e hstep))
        | exact goodNoCrypto_of_match (t := t) he (deviceConsumeGoodNoCrypto s t e hstep)
        | exact refGood_to_noCrypto (refGood_of_match (t := t) he (deviceLendGood s t e hstep))
        | exact refGood_to_noCrypto (refGood_of_match (t := t) he (deviceTakeBackGood s t e hstep))
        | exact goodNoCrypto_of_match (t := t) he (hr nm s t e hstep)
        | exfalso; exact hstep

theorem groupExternalRulesGood {r : GroupRules} (hr : GroupRulesGuarantee goodNoCrypto r) :
    GroupRulesGuarantee goodNoCrypto (Group.externalRules r) := by
  intro name s t e hstep
  let nm := name
  cases he : BaseEvent.toRefOpt e with
  | none => simp only [he]
  | some step =>
      simp only [he] at hr ⊢
      cases name <;>
        simp only [Group.externalRules, GroupRules.rule, noRule] at hstep ⊢
      all_goals first
        | exact refGood_to_noCrypto (refGood_of_match (t := t) he (partTwoGood BName.map s t e hstep))
        | exact refGood_to_noCrypto (refGood_of_match (t := t) he (partTwoGood BName.unmap s t e hstep))
        | exact refGood_to_noCrypto (refGood_of_match (t := t) he (partTwoGood BName.protect s t e hstep))
        | exact refGood_to_noCrypto (refGood_of_match (t := t) he (partTwoGood BName.flush s t e hstep))
        | exact refGood_to_noCrypto (refGood_of_match (t := t) he (partTwoGood BName.stateDecl s t e hstep))
        | exact refGood_to_noCrypto (refGood_of_match (t := t) he (partTwoGood BName.jump s t e hstep))
        | exact refGood_to_noCrypto (refGood_of_match (t := t) he (partTwoGood BName.jumpLong s t e hstep))
        | exact refGood_to_noCrypto (refGood_of_match (t := t) he (partTwoGood BName.entryDecl s t e hstep))
        | exact refGood_to_noCrypto (refGood_of_match (t := t) he (partTwoGood BName.waitInterrupt s t e hstep))
        | exact refGood_to_noCrypto (refGood_of_match (t := t) he (partTwoGood BName.stopCore s t e hstep))
        | exact goodNoCrypto_of_match (t := t) he (hr nm s t e hstep)
        | exfalso; exact hstep

theorem bExternalPart3RulesGood {r : GroupRules} (hr : GroupRulesGuarantee goodNoCrypto r) :
    GroupRulesGuarantee goodNoCrypto (Group.bExternalPart3Rules r) := by
  intro name s t e hstep
  let nm := name
  cases he : BaseEvent.toRefOpt e with
  | none => simp only [he]
  | some step =>
      simp only [he] at hr ⊢
      cases name <;>
        simp only [Group.bExternalPart3Rules, GroupRules.rule, noRule] at hstep ⊢
      all_goals first
        | exact refGood_to_noCrypto (refGood_of_match (t := t) he (persistGood s t e hstep))
        | exact refGood_to_noCrypto (refGood_of_match (t := t) he (protectedReadGood s t e hstep))
        | exact refGood_to_noCrypto (refGood_of_match (t := t) he (redundantCompareGood s t e hstep))
        | exact refGood_to_noCrypto (refGood_of_match (t := t) he (laneGood s t e hstep))
        | exact refGood_to_noCrypto (refGood_of_match (t := t) he (barrierGood s t e hstep))
        | exact refGood_to_noCrypto (refGood_of_match (t := t) he (specialCellGood s t e hstep))
        | exact refGood_to_noCrypto (refGood_of_match (t := t) he (clockReadGood s t e hstep))
        | exact refGood_to_noCrypto (refGood_of_match (t := t) he (suspendSystemGood s t e hstep))
        | exact refGood_to_noCrypto (refGood_of_match (t := t) he (suspendCoreGood s t e hstep))
        | exact refGood_to_noCrypto (refGood_of_match (t := t) he (resumeArrivalGood s t e hstep))
        | exact goodNoCrypto_of_match (t := t) he (hr nm s t e hstep)
        | exfalso; exact hstep

/-- Every field of the combined record carries the six properties proved by the groups. -/
theorem allRules_goodNoCrypto : GroupRulesGuarantee goodNoCrypto allRules := by
  exact bExternalPart3RulesGood (groupExternalRulesGood (externalRulesGood
    (concurrencyRulesGood (memoryRulesGood securityRulesGood))))

/-- Projection of the six-property carrier onto one property. -/
theorem guarantee_of_noCrypto {P : Ref.State → Ref.Step → Prop}
    (hproj : ∀ st step, goodNoCrypto st step → P st step) :
    GroupRulesGuarantee P allRules := by
  intro name s t e hr
  cases he : BaseEvent.toRefOpt e with
  | none => simp only [he]
  | some step =>
      have h := allRules_goodNoCrypto name s t e hr
      simp only [he] at h
      exact hproj s.toRef step h

theorem allRules_guarantee_memorySafe : GroupRulesGuarantee Ref.memorySafeAt allRules :=
  guarantee_of_noCrypto (fun _ _ h => h.1)

theorem allRules_guarantee_toctouFree : GroupRulesGuarantee Ref.toctouFreeAt allRules :=
  guarantee_of_noCrypto (fun _ _ h => h.2.1)

theorem allRules_guarantee_leakFree : GroupRulesGuarantee Ref.leakFreeAt allRules :=
  guarantee_of_noCrypto (fun _ _ h => h.2.2.1)

theorem allRules_guarantee_noDownFlow : GroupRulesGuarantee Ref.noDownFlowAt allRules :=
  guarantee_of_noCrypto (fun _ _ h => h.2.2.2.1)

theorem allRules_guarantee_confinement : GroupRulesGuarantee Ref.confinementAt allRules :=
  guarantee_of_noCrypto (fun _ _ h => h.2.2.2.2.1)

theorem allRules_guarantee_erasure : GroupRulesGuarantee Ref.erasureAt allRules :=
  guarantee_of_noCrypto (fun _ _ h => h.2.2.2.2.2)

end Gabbro.Core.Base.Impl
