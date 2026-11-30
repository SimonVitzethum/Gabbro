module

public import Core.Trusted.Proofs.System.Group.Combined.AllRulesAHelpers

/-
  Per-rule carriers of answer provenance for the combined rules. The receive branch of
  `askRuleAt` and the consume rule require the question id on record in `asked`; every other
  rule emits a step of a different constructor (or no step at all).
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ref
open Gabbro.Core.Base.Impl.Group

/-- Every field of the memory record carries answer provenance: no memory step is a receive. -/
theorem memoryGuarantee_askProvenance :
    GroupRulesGuarantee Ref.askProvenanceAt Memory.memGroupRules := by
  intro name
  cases name <;>
    simp only [Memory.memGroupRules, Memory.memoryRules, GroupRules.empty, GroupRules.rule, noRule,
      Memory.memLetRegionRule, Memory.memFenceRule, Memory.memAllocRegionRule, Memory.memFreeRegionRule,
      Memory.memLoadRule, Memory.memStoreRule, Memory.memSwapRule, Memory.memCasRule,
      Memory.memFetchAddRule, Memory.memConfirmRule, Memory.memPublishRule, Memory.memGrantRule,
      Memory.memLendRule, Memory.memTakeBackRule]
  all_goals first
    | exact silentRule_guarantee _
    | exact noRule_guarantee _
    | skip
  all_goals
    apply memGuard_guarantee
    intro s step h
    rcases h with ⟨_, hshape, _⟩
    cases step <;>
      simp only [Ref.askProvenanceAt, Memory.allocShape, Memory.freeShape, Memory.readShape,
        Memory.writeShape, Memory.rmwShape, Memory.acquireShape, Memory.releaseShape,
        Memory.grantShape, Memory.quarantineShape, Memory.takeBackShape, Memory.fenceShape] at hshape ⊢

/-- An acquire emits a lock step, which carries answer provenance vacuously. -/
theorem lockAcquireGuarantee_askProvenance :
    GroupRuleGuarantee Ref.askProvenanceAt (lockAcquireRule concRank) := by
  intro s t e hr
  rcases lockAcquire concRank s e t hr with ⟨c, l, hok, he, htref, hdis, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, lockAcquireStep, Ref.askProvenanceAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A release emits a lock step, which carries answer provenance vacuously. -/
theorem lockReleaseGuarantee_askProvenance :
    GroupRuleGuarantee Ref.askProvenanceAt lockReleaseRule := by
  intro s t e hr
  rcases lockRelease s e t hr with ⟨c, l, hok, he, htref, hdis, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, lockReleaseStep, Ref.askProvenanceAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A wait emits no event and carries every property vacuously. -/
theorem waitGuarantee_askProvenance :
    GroupRuleGuarantee Ref.askProvenanceAt (waitConditionRule concRank) := by
  intro s t e hr
  rcases hr with ⟨c, l, hs | he⟩
  · rcases hs with ⟨_, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt]
  · rcases he with ⟨_, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A spawn emits a spawn step, which is no receive step. -/
theorem spawnGuarantee_askProvenance :
    GroupRuleGuarantee Ref.askProvenanceAt spawnRule := by
  intro s t e hr
  rcases hr with ⟨c, c', cfg', hs | he⟩
  · rcases hs with ⟨_, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.askProvenanceAt]
  · rcases he with ⟨_, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A join emits a join step, which is no receive step. -/
theorem joinGuarantee_askProvenance :
    GroupRuleGuarantee Ref.askProvenanceAt joinRule := by
  intro s t e hr
  rcases hr with ⟨c, c', hs | he⟩
  · rcases hs with ⟨_, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.askProvenanceAt]
  · rcases he with ⟨_, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- The concurrency layer carries answer provenance. -/
theorem concRulesAskProvenance {r : GroupRules}
    (hr : GroupRulesGuarantee Ref.askProvenanceAt r) :
    GroupRulesGuarantee Ref.askProvenanceAt (concurrencyRules concRank r) :=
  concurrencyRulesGoodA lockAcquireGuarantee_askProvenance lockReleaseGuarantee_askProvenance
    waitGuarantee_askProvenance spawnGuarantee_askProvenance joinGuarantee_askProvenance hr

/-- A key creation emits an allocation, which is no receive step. -/
theorem keyCreateGuarantee_askProvenance :
    GroupRuleGuarantee Ref.askProvenanceAt keyCreateRule :=
  relRule_guaranteeA (spec := keyCreateSpec) (Rel := allocRel) (err := fun _ _ => allocError)
    (fun s e t => Iff.rfl)
    (fun s o st t h => by simpa only [allocRel] using h)
    (fun s o t h => by simpa only [allocRel] using h)
    (fun s o _ _ => by simp only [allocStep, Ref.askProvenanceAt])

/-- A nonce creation emits an allocation, which is no receive step. -/
theorem nonceCreateGuarantee_askProvenance :
    GroupRuleGuarantee Ref.askProvenanceAt nonceCreateRule :=
  relRule_guaranteeA (spec := nonceCreateSpec) (Rel := allocRel) (err := fun _ _ => allocError)
    (fun s e t => Iff.rfl)
    (fun s o st t h => by simpa only [allocRel] using h)
    (fun s o t h => by simpa only [allocRel] using h)
    (fun s o _ _ => by simp only [allocStep, Ref.askProvenanceAt])

/-- A wrap emits a crypto or wrap step, neither a receive step. -/
theorem wrapGuarantee_askProvenance :
    GroupRuleGuarantee Ref.askProvenanceAt wrapRule :=
  relRule_guaranteeA (spec := fun _ : WrapOp => True) (Rel := wrapRel) (err := wrapError)
    (fun s e t => by
      constructor
      · rintro ⟨op, h⟩
        exact ⟨op, trivial, h⟩
      · rintro ⟨op, _, h⟩
        exact ⟨op, h⟩)
    (fun s o st t h => by simpa only [wrapRel] using h)
    (fun s o t h => by simpa only [wrapRel] using h)
    (fun s o _ _ => by cases hm : o.mode <;> simp only [wrapStep, hm, Ref.askProvenanceAt])

/-- A measurement emits an access, which is no receive step. -/
theorem measureGuarantee_askProvenance :
    GroupRuleGuarantee Ref.askProvenanceAt measureRule :=
  relRule_guaranteeA (spec := measureSpec) (Rel := accessRel) (err := fun _ _ => accessError)
    (fun s e t => Iff.rfl)
    (fun s o st t h => by simpa only [accessRel] using h)
    (fun s o t h => by simpa only [accessRel] using h)
    (fun s o _ _ => by simp only [accessStep, Ref.askProvenanceAt])

/-- An attestation emits a send, which is no receive step. -/
theorem attestGuarantee_askProvenance :
    GroupRuleGuarantee Ref.askProvenanceAt attestRule :=
  relRule_guaranteeA (spec := fun _ : AttestOp => True) (Rel := attestRel)
    (err := fun _ _ => attestError)
    (fun s e t => by
      constructor
      · rintro ⟨op, h⟩
        exact ⟨op, trivial, h⟩
      · rintro ⟨op, _, h⟩
        exact ⟨op, h⟩)
    (fun s o st t h => by simpa only [attestRel] using h)
    (fun s o t h => by simpa only [attestRel] using h)
    (fun s o _ _ => by simp only [attestStep, Ref.askProvenanceAt])

/-- An erasure emits an erase step, which is no receive step. -/
theorem eraseHighGuarantee_askProvenance :
    GroupRuleGuarantee Ref.askProvenanceAt eraseHighRule := by
  intro s t e hr
  rcases eraseHighToRef s e t hr with ⟨op, hspec, hcan, he, htref, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, eraseStep, Ref.askProvenanceAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- The security layer carries answer provenance. -/
theorem secRulesAskProvenance : GroupRulesGuarantee Ref.askProvenanceAt securityRules :=
  securityRulesGoodA keyCreateGuarantee_askProvenance nonceCreateGuarantee_askProvenance
    wrapGuarantee_askProvenance measureGuarantee_askProvenance attestGuarantee_askProvenance
    eraseHighGuarantee_askProvenance

/-- The memory layer carries answer provenance over any disciplined tail. -/
theorem memRulesAskProvenance {r : GroupRules}
    (hr : GroupRulesGuarantee Ref.askProvenanceAt r) :
    GroupRulesGuarantee Ref.askProvenanceAt (Memory.memoryRules r) :=
  memoryRulesGoodA memoryGuarantee_askProvenance hr

/-- An answer arrival carries provenance by its recorded question id; registration emits an ask. -/
theorem askAtGuarantee_askProvenance (c : Ref.Ctx) :
    GroupRuleGuarantee Ref.askProvenanceAt (askRuleAt c) := by
  intro s t e hr
  rcases hr with ⟨hpre, hA | hB⟩ | ⟨hnot, he, ht⟩
  · rcases hA with ⟨q, m, _, _, _, _, _, hasked, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.askProvenanceAt]
    simpa only [BaseSystem.toRef] using hasked
  · rcases hB with ⟨q, _, _, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.askProvenanceAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A consumed answer emits a receive step with provenance by its recorded question id. -/
theorem consumeAnswerAtGuarantee_askProvenance (c : Ref.Ctx) :
    GroupRuleGuarantee Ref.askProvenanceAt (consumeAnswerRuleAt c) := by
  intro s t e hr
  rcases hr with ⟨m, hok, he, ht⟩ | ⟨_, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, consumeStep, Ref.askProvenanceAt]
    simpa only [BaseSystem.toRef] using hok.2
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- An emit sends, which is no receive step. -/
theorem emitAtGuarantee_askProvenance (c : Ref.Ctx) :
    GroupRuleGuarantee Ref.askProvenanceAt (emitRuleAt c) := by
  intro s t e hr
  rcases hr with ⟨m, channel, authBy, hpre, hlabel, he, ht⟩ | ⟨hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.askProvenanceAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A release sends, which is no receive step. -/
theorem releaseAtGuarantee_askProvenance (c : Ref.Ctx) :
    GroupRuleGuarantee Ref.askProvenanceAt (releaseRuleAt c) := by
  intro s t e hr
  rcases hr with ⟨m, channel, hpre, he, ht⟩ | ⟨hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.askProvenanceAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A device read emits an access, which is no receive step. -/
theorem deviceReadAtGuarantee_askProvenance (c : Ref.Ctx) :
    GroupRuleGuarantee Ref.askProvenanceAt (deviceReadRuleAt c) := by
  intro s t e hr
  rcases hr with ⟨dev, cap, hok, hloc, husable, he, ht⟩ | ⟨hracy, he, ht⟩ | ⟨hntrace, hnocap, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.askProvenanceAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A device write emits an access, which is no receive step. -/
theorem deviceWriteAtGuarantee_askProvenance (c : Ref.Ctx) :
    GroupRuleGuarantee Ref.askProvenanceAt (deviceWriteRuleAt c) := by
  intro s t e hr
  rcases hr with ⟨dev, value, cap, hok, hloc, hwrite, husable, he, ht⟩ | ⟨hracy, he, ht⟩ | ⟨hntrace, hnocap, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.askProvenanceAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A fallible device read emits an access or nothing, neither a receive step. -/
theorem deviceFallibleReadAtGuarantee_askProvenance (c : Ref.Ctx) :
    GroupRuleGuarantee Ref.askProvenanceAt (deviceFallibleReadRuleAt c) := by
  intro s t e hr
  rcases hr with ⟨dev, cap, hok, hloc, husable, he, ht⟩ | ⟨dev, hok, he, ht⟩ | ⟨hracy, he, ht⟩ | ⟨hntrace, hnocap, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.askProvenanceAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A phase transition emits a device-phase step, which is no receive step. -/
theorem deviceTransitionAtGuarantee_askProvenance (c : Ref.Ctx) :
    GroupRuleGuarantee Ref.askProvenanceAt (deviceTransitionRuleAt c) := by
  intro s t e hr
  rcases hr with ⟨dev, next, hok, he, ht⟩ | ⟨_, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, deviceTransitionStep, Ref.askProvenanceAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A consumed device answer emits an access, which is no receive step. -/
theorem deviceConsumeAtGuarantee_askProvenance (c : Ref.Ctx) :
    GroupRuleGuarantee Ref.askProvenanceAt (deviceConsumeRuleAt c) := by
  intro s t e hr
  rcases hr with ⟨dev, m, cap, hok, hloc, husable, he, ht⟩ | ⟨hhandle, hnotok, he, ht⟩ | ⟨hnohandle, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.askProvenanceAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A device lend emits a grant, which is no receive step. -/
theorem deviceLendAtGuarantee_askProvenance (c : Ref.Ctx) :
    GroupRuleGuarantee Ref.askProvenanceAt (deviceLendRuleAt c) := by
  intro s t e hr
  rcases hr with ⟨d, cap, hok, he, ht⟩ | ⟨_, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.askProvenanceAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A device take-back emits a take-back step, which is no receive step. -/
theorem deviceTakeBackAtGuarantee_askProvenance (c : Ref.Ctx) :
    GroupRuleGuarantee Ref.askProvenanceAt (deviceTakeBackRuleAt c) := by
  intro s t e hr
  rcases hr with ⟨d, cap, hok, he, ht⟩ | ⟨_, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, deviceTakeBackStep, Ref.askProvenanceAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- The external layer carries answer provenance over any disciplined tail. -/
theorem extRulesAskProvenance {r : GroupRules}
    (hr : GroupRulesGuarantee Ref.askProvenanceAt r) :
    GroupRulesGuarantee Ref.askProvenanceAt (externalRules r) :=
  externalRulesGoodA (anyContext_guaranteeA askAtGuarantee_askProvenance)
    (anyContext_guaranteeA consumeAnswerAtGuarantee_askProvenance)
    (anyContext_guaranteeA emitAtGuarantee_askProvenance)
    (anyContext_guaranteeA releaseAtGuarantee_askProvenance)
    (anyContext_guaranteeA deviceReadAtGuarantee_askProvenance)
    (anyContext_guaranteeA deviceWriteAtGuarantee_askProvenance)
    (anyContext_guaranteeA deviceFallibleReadAtGuarantee_askProvenance)
    (anyContext_guaranteeA deviceTransitionAtGuarantee_askProvenance)
    (anyContext_guaranteeA deviceConsumeAtGuarantee_askProvenance)
    (anyContext_guaranteeA deviceLendAtGuarantee_askProvenance)
    (anyContext_guaranteeA deviceTakeBackAtGuarantee_askProvenance) hr

/-- Every part-two rule emits a step of a non-receive constructor. -/
theorem partTwoBundleAskProvenance :
    GroupRulesGuarantee Ref.askProvenanceAt Group.externalGroupRules := by
  intro name
  cases name <;>
    simp only [Group.externalGroupRules, Group.externalRules, GroupRules.rule, noRule]
  all_goals first
    | exact stepRuleCase_guaranteeA Group.map_case
        (fun s p _ => by simp only [Group.mapStep, Ref.askProvenanceAt])
    | exact stepRuleCase_guaranteeA Group.unmap_case
        (fun s p _ => by simp only [Group.unmapStep, Ref.askProvenanceAt])
    | exact stepRuleCase_guaranteeA Group.protect_case
        (fun s p _ => by simp only [Group.protectStep, Ref.askProvenanceAt])
    | exact stepRuleCase_guaranteeA Group.flush_case
        (fun s p _ => by simp only [Group.flushStep, Ref.askProvenanceAt])
    | exact stepRuleCase_guaranteeA Group.stateDecl_case
        (fun s p _ => by simp only [Group.stateDeclStep, Ref.askProvenanceAt])
    | exact stepRuleCase_guaranteeA Group.jump_case
        (fun s p _ => by simp only [Group.jumpStep, Ref.askProvenanceAt])
    | exact stepRuleCase_guaranteeA Group.jumpLong_case
        (fun s p _ => by simp only [Group.jumpLongStep, Ref.askProvenanceAt])
    | exact stepRuleCase_guaranteeA Group.entryDecl_case
        (fun s p _ => by simp only [Group.entryDeclStep, Ref.askProvenanceAt])
    | exact stepRuleCase_guaranteeA Group.waitInterrupt_case
        (fun s p _ => by simp only [Group.waitInterruptStep, Ref.askProvenanceAt])
    | exact stepRuleCase_guaranteeA Group.stopCore_case
        (fun s p _ => by simp only [Group.stopCoreStep, Ref.askProvenanceAt])
    | exact noRule_guarantee Ref.askProvenanceAt

/-- The part-two layer carries answer provenance over any disciplined tail. -/
theorem groupExtRulesAskProvenance {r : GroupRules}
    (hr : GroupRulesGuarantee Ref.askProvenanceAt r) :
    GroupRulesGuarantee Ref.askProvenanceAt (Group.externalRules r) :=
  groupExternalRulesBundleA partTwoBundleAskProvenance hr

/-- A durability step persists or crashes, neither a receive step. -/
theorem persistGuarantee_askProvenance :
    GroupRuleGuarantee Ref.askProvenanceAt Group.persistRule := by
  intro s t e hr
  rcases Group.persist s e t hr with ⟨p, hok, he, htref, hcrash, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
    rcases p with ⟨c, via, step⟩
    cases step <;> simp only [Group.persistStep, Ref.askProvenanceAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A protected read emits an access, which is no receive step. -/
theorem protectedReadGuarantee_askProvenance :
    GroupRuleGuarantee Ref.askProvenanceAt Group.protectedReadRule := by
  intro s t e hr
  rcases hr with ⟨c, via, loc, authBy, hok, he, ht⟩ | ⟨c, via, loc, authBy, hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.protectedReadStep,
      Ref.askProvenanceAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A redundant comparison emits a constant-time step, which is no receive step. -/
theorem redundantCompareGuarantee_askProvenance :
    GroupRuleGuarantee Ref.askProvenanceAt Group.redundantCompareRule := by
  intro s t e hr
  rcases Group.redundantCompare s e t hr with ⟨c, a, b, hok, he, htref, hdur, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.redundantCompareStep,
      Ref.askProvenanceAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A lane step emits a fence, which is no receive step. -/
theorem laneGuarantee_askProvenance :
    GroupRuleGuarantee Ref.askProvenanceAt Group.laneRule := by
  intro s t e hr
  rcases Group.lane s e t hr with ⟨c, lane, hok, he, htref, hact, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.laneStep, Ref.askProvenanceAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A barrier step emits a barrier arrival, which is no receive step. -/
theorem barrierGuarantee_askProvenance :
    GroupRuleGuarantee Ref.askProvenanceAt Group.barrierRule := by
  intro s t e hr
  rcases Group.barrier s e t hr with ⟨c, group, hok, he, htref, hcomplete, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.barrierStep, Ref.askProvenanceAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A special-cell use emits a fence, which is no receive step. -/
theorem specialCellGuarantee_askProvenance :
    GroupRuleGuarantee Ref.askProvenanceAt Group.specialCellRule := by
  intro s t e hr
  rcases Group.specialCell s e t hr with ⟨c, cell, hok, he, htref, hact, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.specialCellStep, Ref.askProvenanceAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A clock observation emits a clock read, which is no receive step. -/
theorem clockReadGuarantee_askProvenance :
    GroupRuleGuarantee Ref.askProvenanceAt Group.clockReadRule := by
  intro s t e hr
  rcases hr with ⟨c, observed, hok, he, ht⟩ | ⟨c, hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.askProvenanceAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A system suspend emits a suspend step, which is no receive step. -/
theorem suspendSystemGuarantee_askProvenance :
    GroupRuleGuarantee Ref.askProvenanceAt Group.suspendSystemRule := by
  intro s t e hr
  rcases Group.suspendSystem s e t hr with ⟨c, hctx, he, htref, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.suspendCoreStep, Ref.askProvenanceAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A core suspend emits a suspend step, which is no receive step. -/
theorem suspendCoreGuarantee_askProvenance :
    GroupRuleGuarantee Ref.askProvenanceAt Group.suspendCoreRule := by
  intro s t e hr
  rcases Group.suspendCore s e t hr with ⟨c, hok, he, htref, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.suspendCoreStep, Ref.askProvenanceAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A resume arrival emits a resume step, which is no receive step. -/
theorem resumeArrivalGuarantee_askProvenance :
    GroupRuleGuarantee Ref.askProvenanceAt Group.resumeArrivalRule := by
  intro s t e hr
  rcases Group.resumeArrival s e t hr with ⟨c, hok, he, htref, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.resumeArrivalStep, Ref.askProvenanceAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- The part-three layer carries answer provenance over any disciplined tail. -/
theorem part3RulesAskProvenance {r : GroupRules}
    (hr : GroupRulesGuarantee Ref.askProvenanceAt r) :
    GroupRulesGuarantee Ref.askProvenanceAt (Group.bExternalPart3Rules r) :=
  bExternalPart3RulesGoodA persistGuarantee_askProvenance protectedReadGuarantee_askProvenance
    redundantCompareGuarantee_askProvenance laneGuarantee_askProvenance
    barrierGuarantee_askProvenance specialCellGuarantee_askProvenance
    clockReadGuarantee_askProvenance suspendSystemGuarantee_askProvenance
    suspendCoreGuarantee_askProvenance resumeArrivalGuarantee_askProvenance hr

end Gabbro.Core.Base.Impl
