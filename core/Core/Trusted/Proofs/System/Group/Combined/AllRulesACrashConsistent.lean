module

public import Core.Trusted.Proofs.System.Group.Combined.AllRulesAHelpers

/-
  Crash consistency over the combined rules. Only the durability rule emits a crash step, and its
  crash premise is exactly `Ref.crashConsistentAt`; every other rule emits a step of a different
  constructor (or no step at all), on which the property is `True` by definition.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ref
open Gabbro.Core.Base.Impl.Group

/-- Every field of the memory record carries crash consistency. -/
theorem memoryGuarantee_crashConsistent :
    GroupRulesGuarantee Ref.crashConsistentAt Memory.memGroupRules := by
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
      simp only [Ref.crashConsistentAt, Memory.allocShape, Memory.freeShape, Memory.readShape,
        Memory.writeShape, Memory.rmwShape, Memory.acquireShape, Memory.releaseShape,
        Memory.grantShape, Memory.quarantineShape, Memory.takeBackShape, Memory.fenceShape] at hshape ⊢

/-- An acquire emits a lock step, which carries crash consistency vacuously. -/
theorem lockAcquireGuarantee_crashConsistent :
    GroupRuleGuarantee Ref.crashConsistentAt (lockAcquireRule concRank) := by
  intro s t e hr
  rcases lockAcquire concRank s e t hr with ⟨c, l, hok, he, htref, hdis, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, lockAcquireStep, Ref.crashConsistentAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A release emits a lock step, which carries crash consistency vacuously. -/
theorem lockReleaseGuarantee_crashConsistent :
    GroupRuleGuarantee Ref.crashConsistentAt lockReleaseRule := by
  intro s t e hr
  rcases lockRelease s e t hr with ⟨c, l, hok, he, htref, hdis, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, lockReleaseStep, Ref.crashConsistentAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A wait emits no event and carries every property vacuously. -/
theorem waitGuarantee_crashConsistent :
    GroupRuleGuarantee Ref.crashConsistentAt (waitConditionRule concRank) := by
  intro s t e hr
  rcases hr with ⟨c, l, hs | he⟩
  · rcases hs with ⟨_, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt]
  · rcases he with ⟨_, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A spawn emits a spawn step, which is no crash step. -/
theorem spawnGuarantee_crashConsistent :
    GroupRuleGuarantee Ref.crashConsistentAt spawnRule := by
  intro s t e hr
  rcases hr with ⟨c, c', cfg', hs | he⟩
  · rcases hs with ⟨_, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.crashConsistentAt]
  · rcases he with ⟨_, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A join emits a join step, which is no crash step. -/
theorem joinGuarantee_crashConsistent :
    GroupRuleGuarantee Ref.crashConsistentAt joinRule := by
  intro s t e hr
  rcases hr with ⟨c, c', hs | he⟩
  · rcases hs with ⟨_, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.crashConsistentAt]
  · rcases he with ⟨_, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- The concurrency layer carries crash consistency. -/
theorem concRulesCrashConsistent {r : GroupRules}
    (hr : GroupRulesGuarantee Ref.crashConsistentAt r) :
    GroupRulesGuarantee Ref.crashConsistentAt (concurrencyRules concRank r) :=
  concurrencyRulesGoodA lockAcquireGuarantee_crashConsistent lockReleaseGuarantee_crashConsistent
    waitGuarantee_crashConsistent spawnGuarantee_crashConsistent joinGuarantee_crashConsistent hr

/-- A key creation emits an allocation, which is no crash step. -/
theorem keyCreateGuarantee_crashConsistent :
    GroupRuleGuarantee Ref.crashConsistentAt keyCreateRule :=
  relRule_guaranteeA (spec := keyCreateSpec) (Rel := allocRel) (err := fun _ _ => allocError)
    (fun s e t => Iff.rfl)
    (fun s o st t h => by simpa only [allocRel] using h)
    (fun s o t h => by simpa only [allocRel] using h)
    (fun s o _ _ => by simp only [allocStep, Ref.crashConsistentAt])

/-- A nonce creation emits an allocation, which is no crash step. -/
theorem nonceCreateGuarantee_crashConsistent :
    GroupRuleGuarantee Ref.crashConsistentAt nonceCreateRule :=
  relRule_guaranteeA (spec := nonceCreateSpec) (Rel := allocRel) (err := fun _ _ => allocError)
    (fun s e t => Iff.rfl)
    (fun s o st t h => by simpa only [allocRel] using h)
    (fun s o t h => by simpa only [allocRel] using h)
    (fun s o _ _ => by simp only [allocStep, Ref.crashConsistentAt])

/-- A wrap emits a crypto or wrap step, neither a crash step. -/
theorem wrapGuarantee_crashConsistent :
    GroupRuleGuarantee Ref.crashConsistentAt wrapRule :=
  relRule_guaranteeA (spec := fun _ : WrapOp => True) (Rel := wrapRel) (err := wrapError)
    (fun s e t => by
      constructor
      · rintro ⟨op, h⟩
        exact ⟨op, trivial, h⟩
      · rintro ⟨op, _, h⟩
        exact ⟨op, h⟩)
    (fun s o st t h => by simpa only [wrapRel] using h)
    (fun s o t h => by simpa only [wrapRel] using h)
    (fun s o _ _ => by cases hm : o.mode <;> simp only [wrapStep, hm, Ref.crashConsistentAt])

/-- A measurement emits an access, which is no crash step. -/
theorem measureGuarantee_crashConsistent :
    GroupRuleGuarantee Ref.crashConsistentAt measureRule :=
  relRule_guaranteeA (spec := measureSpec) (Rel := accessRel) (err := fun _ _ => accessError)
    (fun s e t => Iff.rfl)
    (fun s o st t h => by simpa only [accessRel] using h)
    (fun s o t h => by simpa only [accessRel] using h)
    (fun s o _ _ => by simp only [accessStep, Ref.crashConsistentAt])

/-- An attestation emits a send, which is no crash step. -/
theorem attestGuarantee_crashConsistent :
    GroupRuleGuarantee Ref.crashConsistentAt attestRule :=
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
    (fun s o _ _ => by simp only [attestStep, Ref.crashConsistentAt])

/-- An erasure emits an erase step, which is no crash step. -/
theorem eraseHighGuarantee_crashConsistent :
    GroupRuleGuarantee Ref.crashConsistentAt eraseHighRule := by
  intro s t e hr
  rcases eraseHighToRef s e t hr with ⟨op, hspec, hcan, he, htref, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, eraseStep, Ref.crashConsistentAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- The security layer carries crash consistency. -/
theorem secRulesCrashConsistent : GroupRulesGuarantee Ref.crashConsistentAt securityRules :=
  securityRulesGoodA keyCreateGuarantee_crashConsistent nonceCreateGuarantee_crashConsistent
    wrapGuarantee_crashConsistent measureGuarantee_crashConsistent attestGuarantee_crashConsistent
    eraseHighGuarantee_crashConsistent

/-- The memory layer carries crash consistency over any consistent tail. -/
theorem memRulesCrashConsistent {r : GroupRules}
    (hr : GroupRulesGuarantee Ref.crashConsistentAt r) :
    GroupRulesGuarantee Ref.crashConsistentAt (Memory.memoryRules r) :=
  memoryRulesGoodA memoryGuarantee_crashConsistent hr

/-- An answer arrival or question registration emits a receive or ask step. -/
theorem askAtGuarantee_crashConsistent (c : Ref.Ctx) :
    GroupRuleGuarantee Ref.crashConsistentAt (askRuleAt c) := by
  intro s t e hr
  rcases hr with ⟨hpre, hA | hB⟩ | ⟨hnot, he, ht⟩
  · rcases hA with ⟨q, m, _, _, _, _, _, _, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.crashConsistentAt]
  · rcases hB with ⟨q, _, _, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.crashConsistentAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A consumed answer emits a receive step, which is no crash step. -/
theorem consumeAnswerAtGuarantee_crashConsistent (c : Ref.Ctx) :
    GroupRuleGuarantee Ref.crashConsistentAt (consumeAnswerRuleAt c) := by
  intro s t e hr
  rcases hr with ⟨m, hok, he, ht⟩ | ⟨_, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, consumeStep, Ref.crashConsistentAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- An emit sends, which is no crash step. -/
theorem emitAtGuarantee_crashConsistent (c : Ref.Ctx) :
    GroupRuleGuarantee Ref.crashConsistentAt (emitRuleAt c) := by
  intro s t e hr
  rcases hr with ⟨m, channel, authBy, hpre, hlabel, he, ht⟩ | ⟨hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.crashConsistentAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A release sends, which is no crash step. -/
theorem releaseAtGuarantee_crashConsistent (c : Ref.Ctx) :
    GroupRuleGuarantee Ref.crashConsistentAt (releaseRuleAt c) := by
  intro s t e hr
  rcases hr with ⟨m, channel, hpre, he, ht⟩ | ⟨hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.crashConsistentAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A device read emits an access, which is no crash step. -/
theorem deviceReadAtGuarantee_crashConsistent (c : Ref.Ctx) :
    GroupRuleGuarantee Ref.crashConsistentAt (deviceReadRuleAt c) := by
  intro s t e hr
  rcases hr with ⟨dev, cap, hok, hloc, husable, he, ht⟩ | ⟨hracy, he, ht⟩ | ⟨hntrace, hnocap, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.crashConsistentAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A device write emits an access, which is no crash step. -/
theorem deviceWriteAtGuarantee_crashConsistent (c : Ref.Ctx) :
    GroupRuleGuarantee Ref.crashConsistentAt (deviceWriteRuleAt c) := by
  intro s t e hr
  rcases hr with ⟨dev, value, cap, hok, hloc, hwrite, husable, he, ht⟩ | ⟨hracy, he, ht⟩ | ⟨hntrace, hnocap, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.crashConsistentAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A fallible device read emits an access or nothing, neither a crash step. -/
theorem deviceFallibleReadAtGuarantee_crashConsistent (c : Ref.Ctx) :
    GroupRuleGuarantee Ref.crashConsistentAt (deviceFallibleReadRuleAt c) := by
  intro s t e hr
  rcases hr with ⟨dev, cap, hok, hloc, husable, he, ht⟩ | ⟨dev, hok, he, ht⟩ | ⟨hracy, he, ht⟩ | ⟨hntrace, hnocap, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.crashConsistentAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A phase transition emits a device-phase step, which is no crash step. -/
theorem deviceTransitionAtGuarantee_crashConsistent (c : Ref.Ctx) :
    GroupRuleGuarantee Ref.crashConsistentAt (deviceTransitionRuleAt c) := by
  intro s t e hr
  rcases hr with ⟨dev, next, hok, he, ht⟩ | ⟨_, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, deviceTransitionStep, Ref.crashConsistentAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A consumed device answer emits an access, which is no crash step. -/
theorem deviceConsumeAtGuarantee_crashConsistent (c : Ref.Ctx) :
    GroupRuleGuarantee Ref.crashConsistentAt (deviceConsumeRuleAt c) := by
  intro s t e hr
  rcases hr with ⟨dev, m, cap, hok, hloc, husable, he, ht⟩ | ⟨hhandle, hnotok, he, ht⟩ | ⟨hnohandle, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.crashConsistentAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A device lend emits a grant, which is no crash step. -/
theorem deviceLendAtGuarantee_crashConsistent (c : Ref.Ctx) :
    GroupRuleGuarantee Ref.crashConsistentAt (deviceLendRuleAt c) := by
  intro s t e hr
  rcases hr with ⟨d, cap, hok, he, ht⟩ | ⟨_, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.crashConsistentAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A device take-back emits a take-back step, which is no crash step. -/
theorem deviceTakeBackAtGuarantee_crashConsistent (c : Ref.Ctx) :
    GroupRuleGuarantee Ref.crashConsistentAt (deviceTakeBackRuleAt c) := by
  intro s t e hr
  rcases hr with ⟨d, cap, hok, he, ht⟩ | ⟨_, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, deviceTakeBackStep, Ref.crashConsistentAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- The external layer carries crash consistency over any consistent tail. -/
theorem extRulesCrashConsistent {r : GroupRules}
    (hr : GroupRulesGuarantee Ref.crashConsistentAt r) :
    GroupRulesGuarantee Ref.crashConsistentAt (externalRules r) :=
  externalRulesGoodA (anyContext_guaranteeA askAtGuarantee_crashConsistent)
    (anyContext_guaranteeA consumeAnswerAtGuarantee_crashConsistent)
    (anyContext_guaranteeA emitAtGuarantee_crashConsistent)
    (anyContext_guaranteeA releaseAtGuarantee_crashConsistent)
    (anyContext_guaranteeA deviceReadAtGuarantee_crashConsistent)
    (anyContext_guaranteeA deviceWriteAtGuarantee_crashConsistent)
    (anyContext_guaranteeA deviceFallibleReadAtGuarantee_crashConsistent)
    (anyContext_guaranteeA deviceTransitionAtGuarantee_crashConsistent)
    (anyContext_guaranteeA deviceConsumeAtGuarantee_crashConsistent)
    (anyContext_guaranteeA deviceLendAtGuarantee_crashConsistent)
    (anyContext_guaranteeA deviceTakeBackAtGuarantee_crashConsistent) hr

/-- Every part-two rule emits a step of a non-crash constructor. -/
theorem partTwoBundleCrashConsistent :
    GroupRulesGuarantee Ref.crashConsistentAt Group.externalGroupRules := by
  intro name
  cases name <;>
    simp only [Group.externalGroupRules, Group.externalRules, GroupRules.rule, noRule]
  all_goals first
    | exact stepRuleCase_guaranteeA Group.map_case
        (fun s p _ => by simp only [Group.mapStep, Ref.crashConsistentAt])
    | exact stepRuleCase_guaranteeA Group.unmap_case
        (fun s p _ => by simp only [Group.unmapStep, Ref.crashConsistentAt])
    | exact stepRuleCase_guaranteeA Group.protect_case
        (fun s p _ => by simp only [Group.protectStep, Ref.crashConsistentAt])
    | exact stepRuleCase_guaranteeA Group.flush_case
        (fun s p _ => by simp only [Group.flushStep, Ref.crashConsistentAt])
    | exact stepRuleCase_guaranteeA Group.stateDecl_case
        (fun s p _ => by simp only [Group.stateDeclStep, Ref.crashConsistentAt])
    | exact stepRuleCase_guaranteeA Group.jump_case
        (fun s p _ => by simp only [Group.jumpStep, Ref.crashConsistentAt])
    | exact stepRuleCase_guaranteeA Group.jumpLong_case
        (fun s p _ => by simp only [Group.jumpLongStep, Ref.crashConsistentAt])
    | exact stepRuleCase_guaranteeA Group.entryDecl_case
        (fun s p _ => by simp only [Group.entryDeclStep, Ref.crashConsistentAt])
    | exact stepRuleCase_guaranteeA Group.waitInterrupt_case
        (fun s p _ => by simp only [Group.waitInterruptStep, Ref.crashConsistentAt])
    | exact stepRuleCase_guaranteeA Group.stopCore_case
        (fun s p _ => by simp only [Group.stopCoreStep, Ref.crashConsistentAt])
    | exact noRule_guarantee Ref.crashConsistentAt

/-- The part-two layer carries crash consistency over any consistent tail. -/
theorem groupExtRulesCrashConsistent {r : GroupRules}
    (hr : GroupRulesGuarantee Ref.crashConsistentAt r) :
    GroupRulesGuarantee Ref.crashConsistentAt (Group.externalRules r) :=
  groupExternalRulesBundleA partTwoBundleCrashConsistent hr

/-- A crash carries crash consistency by its own premise; a persist is no crash step. -/
theorem persistGuarantee_crashConsistent :
    GroupRuleGuarantee Ref.crashConsistentAt Group.persistRule := by
  intro s t e hr
  rcases Group.persist s e t hr with ⟨p, hok, he, htref, hcrash, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
    rcases p with ⟨c, via, step⟩
    cases step with
    | crash => exact hcrash rfl
    | write => simp only [Group.persistStep, Ref.crashConsistentAt]
    | flush => simp only [Group.persistStep, Ref.crashConsistentAt]
    | durable => simp only [Group.persistStep, Ref.crashConsistentAt]
    | discard => simp only [Group.persistStep, Ref.crashConsistentAt]
    | fence => simp only [Group.persistStep, Ref.crashConsistentAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A protected read emits an access, which is no crash step. -/
theorem protectedReadGuarantee_crashConsistent :
    GroupRuleGuarantee Ref.crashConsistentAt Group.protectedReadRule := by
  intro s t e hr
  rcases hr with ⟨c, via, loc, authBy, hok, he, ht⟩ | ⟨c, via, loc, authBy, hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.protectedReadStep,
      Ref.crashConsistentAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A redundant comparison emits a constant-time step, which is no crash step. -/
theorem redundantCompareGuarantee_crashConsistent :
    GroupRuleGuarantee Ref.crashConsistentAt Group.redundantCompareRule := by
  intro s t e hr
  rcases Group.redundantCompare s e t hr with ⟨c, a, b, hok, he, htref, hdur, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.redundantCompareStep,
      Ref.crashConsistentAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A lane step emits a fence, which is no crash step. -/
theorem laneGuarantee_crashConsistent :
    GroupRuleGuarantee Ref.crashConsistentAt Group.laneRule := by
  intro s t e hr
  rcases Group.lane s e t hr with ⟨c, lane, hok, he, htref, hact, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.laneStep, Ref.crashConsistentAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A barrier step emits a barrier arrival, which is no crash step. -/
theorem barrierGuarantee_crashConsistent :
    GroupRuleGuarantee Ref.crashConsistentAt Group.barrierRule := by
  intro s t e hr
  rcases Group.barrier s e t hr with ⟨c, group, hok, he, htref, hcomplete, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.barrierStep, Ref.crashConsistentAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A special-cell use emits a fence, which is no crash step. -/
theorem specialCellGuarantee_crashConsistent :
    GroupRuleGuarantee Ref.crashConsistentAt Group.specialCellRule := by
  intro s t e hr
  rcases Group.specialCell s e t hr with ⟨c, cell, hok, he, htref, hact, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.specialCellStep, Ref.crashConsistentAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A clock observation emits a clock read, which is no crash step. -/
theorem clockReadGuarantee_crashConsistent :
    GroupRuleGuarantee Ref.crashConsistentAt Group.clockReadRule := by
  intro s t e hr
  rcases hr with ⟨c, observed, hok, he, ht⟩ | ⟨c, hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.crashConsistentAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A system suspend emits a suspend step, which is no crash step. -/
theorem suspendSystemGuarantee_crashConsistent :
    GroupRuleGuarantee Ref.crashConsistentAt Group.suspendSystemRule := by
  intro s t e hr
  rcases Group.suspendSystem s e t hr with ⟨c, hctx, he, htref, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.suspendCoreStep, Ref.crashConsistentAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A core suspend emits a suspend step, which is no crash step. -/
theorem suspendCoreGuarantee_crashConsistent :
    GroupRuleGuarantee Ref.crashConsistentAt Group.suspendCoreRule := by
  intro s t e hr
  rcases Group.suspendCore s e t hr with ⟨c, hok, he, htref, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.suspendCoreStep, Ref.crashConsistentAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A resume arrival emits a resume step, which is no crash step. -/
theorem resumeArrivalGuarantee_crashConsistent :
    GroupRuleGuarantee Ref.crashConsistentAt Group.resumeArrivalRule := by
  intro s t e hr
  rcases Group.resumeArrival s e t hr with ⟨c, hok, he, htref, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.resumeArrivalStep, Ref.crashConsistentAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- The part-three layer carries crash consistency over any consistent tail. -/
theorem part3RulesCrashConsistent {r : GroupRules}
    (hr : GroupRulesGuarantee Ref.crashConsistentAt r) :
    GroupRulesGuarantee Ref.crashConsistentAt (Group.bExternalPart3Rules r) :=
  bExternalPart3RulesGoodA persistGuarantee_crashConsistent protectedReadGuarantee_crashConsistent
    redundantCompareGuarantee_crashConsistent laneGuarantee_crashConsistent
    barrierGuarantee_crashConsistent specialCellGuarantee_crashConsistent
    clockReadGuarantee_crashConsistent suspendSystemGuarantee_crashConsistent
    suspendCoreGuarantee_crashConsistent resumeArrivalGuarantee_crashConsistent hr

/-- Every field of the combined record carries crash consistency. -/
theorem allRules_guarantee_crashConsistent :
    GroupRulesGuarantee Ref.crashConsistentAt allRules :=
  part3RulesCrashConsistent (groupExtRulesCrashConsistent (extRulesCrashConsistent
    (concRulesCrashConsistent (memRulesCrashConsistent secRulesCrashConsistent))))

end Gabbro.Core.Base.Impl
