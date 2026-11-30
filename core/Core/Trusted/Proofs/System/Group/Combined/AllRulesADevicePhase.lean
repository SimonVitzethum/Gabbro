module

public import Core.Trusted.Proofs.System.Group.Combined.AllRulesAHelpers

/-
  Device-phase discipline over the combined rules. Only the device-transition rule emits a
  device-phase step, and its success premise is exactly `Ref.devicePhaseAt`; every other rule
  emits a step of a different constructor (or no step at all), on which the property is `True`
  by definition.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ref
open Gabbro.Core.Base.Impl.Group

/-- Every field of the memory record carries device-phase discipline. -/
theorem memoryGuarantee_devicePhase :
    GroupRulesGuarantee Ref.devicePhaseAt Memory.memGroupRules := by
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
      simp only [Ref.devicePhaseAt, Memory.allocShape, Memory.freeShape, Memory.readShape,
        Memory.writeShape, Memory.rmwShape, Memory.acquireShape, Memory.releaseShape,
        Memory.grantShape, Memory.quarantineShape, Memory.takeBackShape, Memory.fenceShape] at hshape ⊢

/-- An acquire emits a lock step, which carries device-phase discipline vacuously. -/
theorem lockAcquireGuarantee_devicePhase :
    GroupRuleGuarantee Ref.devicePhaseAt (lockAcquireRule concRank) := by
  intro s t e hr
  rcases lockAcquire concRank s e t hr with ⟨c, l, hok, he, htref, hdis, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, lockAcquireStep, Ref.devicePhaseAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A release emits a lock step, which carries device-phase discipline vacuously. -/
theorem lockReleaseGuarantee_devicePhase :
    GroupRuleGuarantee Ref.devicePhaseAt lockReleaseRule := by
  intro s t e hr
  rcases lockRelease s e t hr with ⟨c, l, hok, he, htref, hdis, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, lockReleaseStep, Ref.devicePhaseAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A wait emits no event and carries every property vacuously. -/
theorem waitGuarantee_devicePhase :
    GroupRuleGuarantee Ref.devicePhaseAt (waitConditionRule concRank) := by
  intro s t e hr
  rcases hr with ⟨c, l, hs | he⟩
  · rcases hs with ⟨_, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt]
  · rcases he with ⟨_, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A spawn emits a spawn step, which is no device-phase step. -/
theorem spawnGuarantee_devicePhase :
    GroupRuleGuarantee Ref.devicePhaseAt spawnRule := by
  intro s t e hr
  rcases hr with ⟨c, c', cfg', hs | he⟩
  · rcases hs with ⟨_, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.devicePhaseAt]
  · rcases he with ⟨_, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A join emits a join step, which is no device-phase step. -/
theorem joinGuarantee_devicePhase :
    GroupRuleGuarantee Ref.devicePhaseAt joinRule := by
  intro s t e hr
  rcases hr with ⟨c, c', hs | he⟩
  · rcases hs with ⟨_, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.devicePhaseAt]
  · rcases he with ⟨_, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- The concurrency layer carries device-phase discipline. -/
theorem concRulesDevicePhase {r : GroupRules}
    (hr : GroupRulesGuarantee Ref.devicePhaseAt r) :
    GroupRulesGuarantee Ref.devicePhaseAt (concurrencyRules concRank r) :=
  concurrencyRulesGoodA lockAcquireGuarantee_devicePhase lockReleaseGuarantee_devicePhase
    waitGuarantee_devicePhase spawnGuarantee_devicePhase joinGuarantee_devicePhase hr

/-- A key creation emits an allocation, which is no device-phase step. -/
theorem keyCreateGuarantee_devicePhase :
    GroupRuleGuarantee Ref.devicePhaseAt keyCreateRule :=
  relRule_guaranteeA (spec := keyCreateSpec) (Rel := allocRel) (err := fun _ _ => allocError)
    (fun s e t => Iff.rfl)
    (fun s o st t h => by simpa only [allocRel] using h)
    (fun s o t h => by simpa only [allocRel] using h)
    (fun s o _ _ => by simp only [allocStep, Ref.devicePhaseAt])

/-- A nonce creation emits an allocation, which is no device-phase step. -/
theorem nonceCreateGuarantee_devicePhase :
    GroupRuleGuarantee Ref.devicePhaseAt nonceCreateRule :=
  relRule_guaranteeA (spec := nonceCreateSpec) (Rel := allocRel) (err := fun _ _ => allocError)
    (fun s e t => Iff.rfl)
    (fun s o st t h => by simpa only [allocRel] using h)
    (fun s o t h => by simpa only [allocRel] using h)
    (fun s o _ _ => by simp only [allocStep, Ref.devicePhaseAt])

/-- A wrap emits a crypto or wrap step, neither a device-phase step. -/
theorem wrapGuarantee_devicePhase :
    GroupRuleGuarantee Ref.devicePhaseAt wrapRule :=
  relRule_guaranteeA (spec := fun _ : WrapOp => True) (Rel := wrapRel) (err := wrapError)
    (fun s e t => by
      constructor
      · rintro ⟨op, h⟩
        exact ⟨op, trivial, h⟩
      · rintro ⟨op, _, h⟩
        exact ⟨op, h⟩)
    (fun s o st t h => by simpa only [wrapRel] using h)
    (fun s o t h => by simpa only [wrapRel] using h)
    (fun s o _ _ => by cases hm : o.mode <;> simp only [wrapStep, hm, Ref.devicePhaseAt])

/-- A measurement emits an access, which is no device-phase step. -/
theorem measureGuarantee_devicePhase :
    GroupRuleGuarantee Ref.devicePhaseAt measureRule :=
  relRule_guaranteeA (spec := measureSpec) (Rel := accessRel) (err := fun _ _ => accessError)
    (fun s e t => Iff.rfl)
    (fun s o st t h => by simpa only [accessRel] using h)
    (fun s o t h => by simpa only [accessRel] using h)
    (fun s o _ _ => by simp only [accessStep, Ref.devicePhaseAt])

/-- An attestation emits a send, which is no device-phase step. -/
theorem attestGuarantee_devicePhase :
    GroupRuleGuarantee Ref.devicePhaseAt attestRule :=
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
    (fun s o _ _ => by simp only [attestStep, Ref.devicePhaseAt])

/-- An erasure emits an erase step, which is no device-phase step. -/
theorem eraseHighGuarantee_devicePhase :
    GroupRuleGuarantee Ref.devicePhaseAt eraseHighRule := by
  intro s t e hr
  rcases eraseHighToRef s e t hr with ⟨op, hspec, hcan, he, htref, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, eraseStep, Ref.devicePhaseAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- The security layer carries device-phase discipline. -/
theorem secRulesDevicePhase : GroupRulesGuarantee Ref.devicePhaseAt securityRules :=
  securityRulesGoodA keyCreateGuarantee_devicePhase nonceCreateGuarantee_devicePhase
    wrapGuarantee_devicePhase measureGuarantee_devicePhase attestGuarantee_devicePhase
    eraseHighGuarantee_devicePhase

/-- The memory layer carries device-phase discipline over any disciplined tail. -/
theorem memRulesDevicePhase {r : GroupRules}
    (hr : GroupRulesGuarantee Ref.devicePhaseAt r) :
    GroupRulesGuarantee Ref.devicePhaseAt (Memory.memoryRules r) :=
  memoryRulesGoodA memoryGuarantee_devicePhase hr

/-- An answer arrival or question registration emits a receive or ask step. -/
theorem askAtGuarantee_devicePhase (c : Ref.Ctx) :
    GroupRuleGuarantee Ref.devicePhaseAt (askRuleAt c) := by
  intro s t e hr
  rcases hr with ⟨hpre, hA | hB⟩ | ⟨hnot, he, ht⟩
  · rcases hA with ⟨q, m, _, _, _, _, _, _, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.devicePhaseAt]
  · rcases hB with ⟨q, _, _, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.devicePhaseAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A consumed answer emits a receive step, which is no device-phase step. -/
theorem consumeAnswerAtGuarantee_devicePhase (c : Ref.Ctx) :
    GroupRuleGuarantee Ref.devicePhaseAt (consumeAnswerRuleAt c) := by
  intro s t e hr
  rcases hr with ⟨m, hok, he, ht⟩ | ⟨_, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, consumeStep, Ref.devicePhaseAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- An emit sends, which is no device-phase step. -/
theorem emitAtGuarantee_devicePhase (c : Ref.Ctx) :
    GroupRuleGuarantee Ref.devicePhaseAt (emitRuleAt c) := by
  intro s t e hr
  rcases hr with ⟨m, channel, authBy, hpre, hlabel, he, ht⟩ | ⟨hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.devicePhaseAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A release sends, which is no device-phase step. -/
theorem releaseAtGuarantee_devicePhase (c : Ref.Ctx) :
    GroupRuleGuarantee Ref.devicePhaseAt (releaseRuleAt c) := by
  intro s t e hr
  rcases hr with ⟨m, channel, hpre, he, ht⟩ | ⟨hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.devicePhaseAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A device read emits an access, which is no device-phase step. -/
theorem deviceReadAtGuarantee_devicePhase (c : Ref.Ctx) :
    GroupRuleGuarantee Ref.devicePhaseAt (deviceReadRuleAt c) := by
  intro s t e hr
  rcases hr with ⟨dev, cap, hok, hloc, husable, he, ht⟩ | ⟨hracy, he, ht⟩ | ⟨hntrace, hnocap, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.devicePhaseAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A device write emits an access, which is no device-phase step. -/
theorem deviceWriteAtGuarantee_devicePhase (c : Ref.Ctx) :
    GroupRuleGuarantee Ref.devicePhaseAt (deviceWriteRuleAt c) := by
  intro s t e hr
  rcases hr with ⟨dev, value, cap, hok, hloc, hwrite, husable, he, ht⟩ | ⟨hracy, he, ht⟩ | ⟨hntrace, hnocap, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.devicePhaseAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A fallible device read emits an access or nothing, neither a device-phase step. -/
theorem deviceFallibleReadAtGuarantee_devicePhase (c : Ref.Ctx) :
    GroupRuleGuarantee Ref.devicePhaseAt (deviceFallibleReadRuleAt c) := by
  intro s t e hr
  rcases hr with ⟨dev, cap, hok, hloc, husable, he, ht⟩ | ⟨dev, hok, he, ht⟩ | ⟨hracy, he, ht⟩ | ⟨hntrace, hnocap, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.devicePhaseAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A phase transition carries device-phase discipline by its own premise. -/
theorem deviceTransitionAtGuarantee_devicePhase (c : Ref.Ctx) :
    GroupRuleGuarantee Ref.devicePhaseAt (deviceTransitionRuleAt c) := by
  intro s t e hr
  rcases hr with ⟨dev, next, hok, he, ht⟩ | ⟨_, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
    exact deviceTransition_phase s c dev next hok
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A consumed device answer emits an access, which is no device-phase step. -/
theorem deviceConsumeAtGuarantee_devicePhase (c : Ref.Ctx) :
    GroupRuleGuarantee Ref.devicePhaseAt (deviceConsumeRuleAt c) := by
  intro s t e hr
  rcases hr with ⟨dev, m, cap, hok, hloc, husable, he, ht⟩ | ⟨hhandle, hnotok, he, ht⟩ | ⟨hnohandle, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.devicePhaseAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A device lend emits a grant, which is no device-phase step. -/
theorem deviceLendAtGuarantee_devicePhase (c : Ref.Ctx) :
    GroupRuleGuarantee Ref.devicePhaseAt (deviceLendRuleAt c) := by
  intro s t e hr
  rcases hr with ⟨d, cap, hok, he, ht⟩ | ⟨_, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.devicePhaseAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A device take-back emits a take-back step, which is no device-phase step. -/
theorem deviceTakeBackAtGuarantee_devicePhase (c : Ref.Ctx) :
    GroupRuleGuarantee Ref.devicePhaseAt (deviceTakeBackRuleAt c) := by
  intro s t e hr
  rcases hr with ⟨d, cap, hok, he, ht⟩ | ⟨_, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, deviceTakeBackStep, Ref.devicePhaseAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- The external layer carries device-phase discipline over any disciplined tail. -/
theorem extRulesDevicePhase {r : GroupRules}
    (hr : GroupRulesGuarantee Ref.devicePhaseAt r) :
    GroupRulesGuarantee Ref.devicePhaseAt (externalRules r) :=
  externalRulesGoodA (anyContext_guaranteeA askAtGuarantee_devicePhase)
    (anyContext_guaranteeA consumeAnswerAtGuarantee_devicePhase)
    (anyContext_guaranteeA emitAtGuarantee_devicePhase)
    (anyContext_guaranteeA releaseAtGuarantee_devicePhase)
    (anyContext_guaranteeA deviceReadAtGuarantee_devicePhase)
    (anyContext_guaranteeA deviceWriteAtGuarantee_devicePhase)
    (anyContext_guaranteeA deviceFallibleReadAtGuarantee_devicePhase)
    (anyContext_guaranteeA deviceTransitionAtGuarantee_devicePhase)
    (anyContext_guaranteeA deviceConsumeAtGuarantee_devicePhase)
    (anyContext_guaranteeA deviceLendAtGuarantee_devicePhase)
    (anyContext_guaranteeA deviceTakeBackAtGuarantee_devicePhase) hr

/-- Every part-two rule emits a step of a non-device-phase constructor. -/
theorem partTwoBundleDevicePhase :
    GroupRulesGuarantee Ref.devicePhaseAt Group.externalGroupRules := by
  intro name
  cases name <;>
    simp only [Group.externalGroupRules, Group.externalRules, GroupRules.rule, noRule]
  all_goals first
    | exact stepRuleCase_guaranteeA Group.map_case
        (fun s p _ => by simp only [Group.mapStep, Ref.devicePhaseAt])
    | exact stepRuleCase_guaranteeA Group.unmap_case
        (fun s p _ => by simp only [Group.unmapStep, Ref.devicePhaseAt])
    | exact stepRuleCase_guaranteeA Group.protect_case
        (fun s p _ => by simp only [Group.protectStep, Ref.devicePhaseAt])
    | exact stepRuleCase_guaranteeA Group.flush_case
        (fun s p _ => by simp only [Group.flushStep, Ref.devicePhaseAt])
    | exact stepRuleCase_guaranteeA Group.stateDecl_case
        (fun s p _ => by simp only [Group.stateDeclStep, Ref.devicePhaseAt])
    | exact stepRuleCase_guaranteeA Group.jump_case
        (fun s p _ => by simp only [Group.jumpStep, Ref.devicePhaseAt])
    | exact stepRuleCase_guaranteeA Group.jumpLong_case
        (fun s p _ => by simp only [Group.jumpLongStep, Ref.devicePhaseAt])
    | exact stepRuleCase_guaranteeA Group.entryDecl_case
        (fun s p _ => by simp only [Group.entryDeclStep, Ref.devicePhaseAt])
    | exact stepRuleCase_guaranteeA Group.waitInterrupt_case
        (fun s p _ => by simp only [Group.waitInterruptStep, Ref.devicePhaseAt])
    | exact stepRuleCase_guaranteeA Group.stopCore_case
        (fun s p _ => by simp only [Group.stopCoreStep, Ref.devicePhaseAt])
    | exact noRule_guarantee Ref.devicePhaseAt

/-- The part-two layer carries device-phase discipline over any disciplined tail. -/
theorem groupExtRulesDevicePhase {r : GroupRules}
    (hr : GroupRulesGuarantee Ref.devicePhaseAt r) :
    GroupRulesGuarantee Ref.devicePhaseAt (Group.externalRules r) :=
  groupExternalRulesBundleA partTwoBundleDevicePhase hr

/-- A durability step persists or crashes, neither a device-phase step. -/
theorem persistGuarantee_devicePhase :
    GroupRuleGuarantee Ref.devicePhaseAt Group.persistRule := by
  intro s t e hr
  rcases Group.persist s e t hr with ⟨p, hok, he, htref, hcrash, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
    rcases p with ⟨c, via, step⟩
    cases step <;> simp only [Group.persistStep, Ref.devicePhaseAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A protected read emits an access, which is no device-phase step. -/
theorem protectedReadGuarantee_devicePhase :
    GroupRuleGuarantee Ref.devicePhaseAt Group.protectedReadRule := by
  intro s t e hr
  rcases hr with ⟨c, via, loc, authBy, hok, he, ht⟩ | ⟨c, via, loc, authBy, hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.protectedReadStep,
      Ref.devicePhaseAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A redundant comparison emits a constant-time step, which is no device-phase step. -/
theorem redundantCompareGuarantee_devicePhase :
    GroupRuleGuarantee Ref.devicePhaseAt Group.redundantCompareRule := by
  intro s t e hr
  rcases Group.redundantCompare s e t hr with ⟨c, a, b, hok, he, htref, hdur, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.redundantCompareStep,
      Ref.devicePhaseAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A lane step emits a fence, which is no device-phase step. -/
theorem laneGuarantee_devicePhase :
    GroupRuleGuarantee Ref.devicePhaseAt Group.laneRule := by
  intro s t e hr
  rcases Group.lane s e t hr with ⟨c, lane, hok, he, htref, hact, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.laneStep, Ref.devicePhaseAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A barrier step emits a barrier arrival, which is no device-phase step. -/
theorem barrierGuarantee_devicePhase :
    GroupRuleGuarantee Ref.devicePhaseAt Group.barrierRule := by
  intro s t e hr
  rcases Group.barrier s e t hr with ⟨c, group, hok, he, htref, hcomplete, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.barrierStep, Ref.devicePhaseAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A special-cell use emits a fence, which is no device-phase step. -/
theorem specialCellGuarantee_devicePhase :
    GroupRuleGuarantee Ref.devicePhaseAt Group.specialCellRule := by
  intro s t e hr
  rcases Group.specialCell s e t hr with ⟨c, cell, hok, he, htref, hact, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.specialCellStep, Ref.devicePhaseAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A clock observation emits a clock read, which is no device-phase step. -/
theorem clockReadGuarantee_devicePhase :
    GroupRuleGuarantee Ref.devicePhaseAt Group.clockReadRule := by
  intro s t e hr
  rcases hr with ⟨c, observed, hok, he, ht⟩ | ⟨c, hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.devicePhaseAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A system suspend emits a suspend step, which is no device-phase step. -/
theorem suspendSystemGuarantee_devicePhase :
    GroupRuleGuarantee Ref.devicePhaseAt Group.suspendSystemRule := by
  intro s t e hr
  rcases Group.suspendSystem s e t hr with ⟨c, hctx, he, htref, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.suspendCoreStep, Ref.devicePhaseAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A core suspend emits a suspend step, which is no device-phase step. -/
theorem suspendCoreGuarantee_devicePhase :
    GroupRuleGuarantee Ref.devicePhaseAt Group.suspendCoreRule := by
  intro s t e hr
  rcases Group.suspendCore s e t hr with ⟨c, hok, he, htref, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.suspendCoreStep, Ref.devicePhaseAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A resume arrival emits a resume step, which is no device-phase step. -/
theorem resumeArrivalGuarantee_devicePhase :
    GroupRuleGuarantee Ref.devicePhaseAt Group.resumeArrivalRule := by
  intro s t e hr
  rcases Group.resumeArrival s e t hr with ⟨c, hok, he, htref, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.resumeArrivalStep, Ref.devicePhaseAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- The part-three layer carries device-phase discipline over any disciplined tail. -/
theorem part3RulesDevicePhase {r : GroupRules}
    (hr : GroupRulesGuarantee Ref.devicePhaseAt r) :
    GroupRulesGuarantee Ref.devicePhaseAt (Group.bExternalPart3Rules r) :=
  bExternalPart3RulesGoodA persistGuarantee_devicePhase protectedReadGuarantee_devicePhase
    redundantCompareGuarantee_devicePhase laneGuarantee_devicePhase
    barrierGuarantee_devicePhase specialCellGuarantee_devicePhase
    clockReadGuarantee_devicePhase suspendSystemGuarantee_devicePhase
    suspendCoreGuarantee_devicePhase resumeArrivalGuarantee_devicePhase hr

/-- Every field of the combined record carries device-phase discipline. -/
theorem allRules_guarantee_devicePhase :
    GroupRulesGuarantee Ref.devicePhaseAt allRules :=
  part3RulesDevicePhase (groupExtRulesDevicePhase (extRulesDevicePhase
    (concRulesDevicePhase (memRulesDevicePhase secRulesDevicePhase))))

end Gabbro.Core.Base.Impl
