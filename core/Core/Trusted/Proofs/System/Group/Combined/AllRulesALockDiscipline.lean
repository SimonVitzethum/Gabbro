module

public import Core.Trusted.Proofs.System.Group.Combined.AllRulesAHelpers

/-
  Lock discipline over the combined rules. Only the two lock rules emit lock steps, and their
  success premises are exactly `Ref.lockDisciplineAt`; every other rule emits a step of a different
  constructor (or no step at all), on which the property is `True` by definition. The layer
  assembly mirrors `AllRulesGuarantee`, and the run consequence mirrors `AllRulesSystemRun`.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ref
open Gabbro.Core.Base.Impl.Group

/-- Every field of the memory record carries lock discipline: no memory step is a lock step. -/
theorem memoryGuarantee_lockDiscipline :
    GroupRulesGuarantee Ref.lockDisciplineAt Memory.memGroupRules := by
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
      simp only [Ref.lockDisciplineAt, Memory.allocShape, Memory.freeShape, Memory.readShape,
        Memory.writeShape, Memory.rmwShape, Memory.acquireShape, Memory.releaseShape,
        Memory.grantShape, Memory.quarantineShape, Memory.takeBackShape, Memory.fenceShape] at hshape ⊢

/-- A successful acquire carries lock discipline by its own premise. -/
theorem lockAcquireGuarantee_lockDiscipline :
    GroupRuleGuarantee Ref.lockDisciplineAt (lockAcquireRule concRank) := by
  intro s t e hr
  rcases lockAcquire concRank s e t hr with ⟨c, l, hok, he, htref, hdis, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
    exact hdis
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A successful release carries lock discipline by its own premise. -/
theorem lockReleaseGuarantee_lockDiscipline :
    GroupRuleGuarantee Ref.lockDisciplineAt lockReleaseRule := by
  intro s t e hr
  rcases lockRelease s e t hr with ⟨c, l, hok, he, htref, hdis, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
    exact hdis
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A wait emits no event and carries every property vacuously. -/
theorem waitGuarantee_lockDiscipline :
    GroupRuleGuarantee Ref.lockDisciplineAt (waitConditionRule concRank) := by
  intro s t e hr
  rcases hr with ⟨c, l, hs | he⟩
  · rcases hs with ⟨_, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt]
  · rcases he with ⟨_, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A spawn emits a spawn step, which is no lock step. -/
theorem spawnGuarantee_lockDiscipline :
    GroupRuleGuarantee Ref.lockDisciplineAt spawnRule := by
  intro s t e hr
  rcases hr with ⟨c, c', cfg', hs | he⟩
  · rcases hs with ⟨_, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.lockDisciplineAt]
  · rcases he with ⟨_, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A join emits a join step, which is no lock step. -/
theorem joinGuarantee_lockDiscipline :
    GroupRuleGuarantee Ref.lockDisciplineAt joinRule := by
  intro s t e hr
  rcases hr with ⟨c, c', hs | he⟩
  · rcases hs with ⟨_, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.lockDisciplineAt]
  · rcases he with ⟨_, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- The concurrency layer carries lock discipline. -/
theorem concRulesLockDiscipline {r : GroupRules}
    (hr : GroupRulesGuarantee Ref.lockDisciplineAt r) :
    GroupRulesGuarantee Ref.lockDisciplineAt (concurrencyRules concRank r) :=
  concurrencyRulesGoodA lockAcquireGuarantee_lockDiscipline lockReleaseGuarantee_lockDiscipline
    waitGuarantee_lockDiscipline spawnGuarantee_lockDiscipline joinGuarantee_lockDiscipline hr

/-- A key creation emits an allocation, which is no lock step. -/
theorem keyCreateGuarantee_lockDiscipline :
    GroupRuleGuarantee Ref.lockDisciplineAt keyCreateRule :=
  relRule_guaranteeA (spec := keyCreateSpec) (Rel := allocRel) (err := fun _ _ => allocError)
    (fun s e t => Iff.rfl)
    (fun s o st t h => by simpa only [allocRel] using h)
    (fun s o t h => by simpa only [allocRel] using h)
    (fun s o _ _ => by simp only [allocStep, Ref.lockDisciplineAt])

/-- A nonce creation emits an allocation, which is no lock step. -/
theorem nonceCreateGuarantee_lockDiscipline :
    GroupRuleGuarantee Ref.lockDisciplineAt nonceCreateRule :=
  relRule_guaranteeA (spec := nonceCreateSpec) (Rel := allocRel) (err := fun _ _ => allocError)
    (fun s e t => Iff.rfl)
    (fun s o st t h => by simpa only [allocRel] using h)
    (fun s o t h => by simpa only [allocRel] using h)
    (fun s o _ _ => by simp only [allocStep, Ref.lockDisciplineAt])

/-- A wrap emits a crypto or wrap step, neither a lock step. -/
theorem wrapGuarantee_lockDiscipline :
    GroupRuleGuarantee Ref.lockDisciplineAt wrapRule :=
  relRule_guaranteeA (spec := fun _ : WrapOp => True) (Rel := wrapRel) (err := wrapError)
    (fun s e t => by
      constructor
      · rintro ⟨op, h⟩
        exact ⟨op, trivial, h⟩
      · rintro ⟨op, _, h⟩
        exact ⟨op, h⟩)
    (fun s o st t h => by simpa only [wrapRel] using h)
    (fun s o t h => by simpa only [wrapRel] using h)
    (fun s o _ _ => by cases hm : o.mode <;> simp only [wrapStep, hm, Ref.lockDisciplineAt])

/-- A measurement emits an access, which is no lock step. -/
theorem measureGuarantee_lockDiscipline :
    GroupRuleGuarantee Ref.lockDisciplineAt measureRule :=
  relRule_guaranteeA (spec := measureSpec) (Rel := accessRel) (err := fun _ _ => accessError)
    (fun s e t => Iff.rfl)
    (fun s o st t h => by simpa only [accessRel] using h)
    (fun s o t h => by simpa only [accessRel] using h)
    (fun s o _ _ => by simp only [accessStep, Ref.lockDisciplineAt])

/-- An attestation emits a send, which is no lock step. -/
theorem attestGuarantee_lockDiscipline :
    GroupRuleGuarantee Ref.lockDisciplineAt attestRule :=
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
    (fun s o _ _ => by simp only [attestStep, Ref.lockDisciplineAt])

/-- An erasure emits an erase step, which is no lock step. -/
theorem eraseHighGuarantee_lockDiscipline :
    GroupRuleGuarantee Ref.lockDisciplineAt eraseHighRule := by
  intro s t e hr
  rcases eraseHighToRef s e t hr with ⟨op, hspec, hcan, he, htref, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, eraseStep, Ref.lockDisciplineAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- The security layer carries lock discipline. -/
theorem secRulesLockDiscipline : GroupRulesGuarantee Ref.lockDisciplineAt securityRules :=
  securityRulesGoodA keyCreateGuarantee_lockDiscipline nonceCreateGuarantee_lockDiscipline
    wrapGuarantee_lockDiscipline measureGuarantee_lockDiscipline attestGuarantee_lockDiscipline
    eraseHighGuarantee_lockDiscipline

/-- The memory layer carries lock discipline over any disciplined tail. -/
theorem memRulesLockDiscipline {r : GroupRules}
    (hr : GroupRulesGuarantee Ref.lockDisciplineAt r) :
    GroupRulesGuarantee Ref.lockDisciplineAt (Memory.memoryRules r) :=
  memoryRulesGoodA memoryGuarantee_lockDiscipline hr

/-- An answer arrival or question registration emits a receive or ask step. -/
theorem askAtGuarantee_lockDiscipline (c : Ref.Ctx) :
    GroupRuleGuarantee Ref.lockDisciplineAt (askRuleAt c) := by
  intro s t e hr
  rcases hr with ⟨hpre, hA | hB⟩ | ⟨hnot, he, ht⟩
  · rcases hA with ⟨q, m, _, _, _, _, _, _, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.lockDisciplineAt]
  · rcases hB with ⟨q, _, _, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.lockDisciplineAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A consumed answer emits a receive step, which is no lock step. -/
theorem consumeAnswerAtGuarantee_lockDiscipline (c : Ref.Ctx) :
    GroupRuleGuarantee Ref.lockDisciplineAt (consumeAnswerRuleAt c) := by
  intro s t e hr
  rcases hr with ⟨m, hok, he, ht⟩ | ⟨_, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, consumeStep, Ref.lockDisciplineAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- An emit sends, which is no lock step. -/
theorem emitAtGuarantee_lockDiscipline (c : Ref.Ctx) :
    GroupRuleGuarantee Ref.lockDisciplineAt (emitRuleAt c) := by
  intro s t e hr
  rcases hr with ⟨m, channel, authBy, hpre, hlabel, he, ht⟩ | ⟨hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.lockDisciplineAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A release sends, which is no lock step. -/
theorem releaseAtGuarantee_lockDiscipline (c : Ref.Ctx) :
    GroupRuleGuarantee Ref.lockDisciplineAt (releaseRuleAt c) := by
  intro s t e hr
  rcases hr with ⟨m, channel, hpre, he, ht⟩ | ⟨hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.lockDisciplineAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A device read emits an access, which is no lock step. -/
theorem deviceReadAtGuarantee_lockDiscipline (c : Ref.Ctx) :
    GroupRuleGuarantee Ref.lockDisciplineAt (deviceReadRuleAt c) := by
  intro s t e hr
  rcases hr with ⟨dev, cap, hok, hloc, husable, he, ht⟩ | ⟨hracy, he, ht⟩ | ⟨hntrace, hnocap, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.lockDisciplineAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A device write emits an access, which is no lock step. -/
theorem deviceWriteAtGuarantee_lockDiscipline (c : Ref.Ctx) :
    GroupRuleGuarantee Ref.lockDisciplineAt (deviceWriteRuleAt c) := by
  intro s t e hr
  rcases hr with ⟨dev, value, cap, hok, hloc, hwrite, husable, he, ht⟩ | ⟨hracy, he, ht⟩ | ⟨hntrace, hnocap, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.lockDisciplineAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A fallible device read emits an access or nothing, neither a lock step. -/
theorem deviceFallibleReadAtGuarantee_lockDiscipline (c : Ref.Ctx) :
    GroupRuleGuarantee Ref.lockDisciplineAt (deviceFallibleReadRuleAt c) := by
  intro s t e hr
  rcases hr with ⟨dev, cap, hok, hloc, husable, he, ht⟩ | ⟨dev, hok, he, ht⟩ | ⟨hracy, he, ht⟩ | ⟨hntrace, hnocap, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.lockDisciplineAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A phase transition emits a device-phase step, which is no lock step. -/
theorem deviceTransitionAtGuarantee_lockDiscipline (c : Ref.Ctx) :
    GroupRuleGuarantee Ref.lockDisciplineAt (deviceTransitionRuleAt c) := by
  intro s t e hr
  rcases hr with ⟨dev, next, hok, he, ht⟩ | ⟨_, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, deviceTransitionStep, Ref.lockDisciplineAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A consumed device answer emits an access, which is no lock step. -/
theorem deviceConsumeAtGuarantee_lockDiscipline (c : Ref.Ctx) :
    GroupRuleGuarantee Ref.lockDisciplineAt (deviceConsumeRuleAt c) := by
  intro s t e hr
  rcases hr with ⟨dev, m, cap, hok, hloc, husable, he, ht⟩ | ⟨hhandle, hnotok, he, ht⟩ | ⟨hnohandle, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.lockDisciplineAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A device lend emits a grant, which is no lock step. -/
theorem deviceLendAtGuarantee_lockDiscipline (c : Ref.Ctx) :
    GroupRuleGuarantee Ref.lockDisciplineAt (deviceLendRuleAt c) := by
  intro s t e hr
  rcases hr with ⟨d, cap, hok, he, ht⟩ | ⟨_, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.lockDisciplineAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A device take-back emits a take-back step, which is no lock step. -/
theorem deviceTakeBackAtGuarantee_lockDiscipline (c : Ref.Ctx) :
    GroupRuleGuarantee Ref.lockDisciplineAt (deviceTakeBackRuleAt c) := by
  intro s t e hr
  rcases hr with ⟨d, cap, hok, he, ht⟩ | ⟨_, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, deviceTakeBackStep, Ref.lockDisciplineAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- The external layer carries lock discipline over any disciplined tail. -/
theorem extRulesLockDiscipline {r : GroupRules}
    (hr : GroupRulesGuarantee Ref.lockDisciplineAt r) :
    GroupRulesGuarantee Ref.lockDisciplineAt (externalRules r) :=
  externalRulesGoodA (anyContext_guaranteeA askAtGuarantee_lockDiscipline)
    (anyContext_guaranteeA consumeAnswerAtGuarantee_lockDiscipline)
    (anyContext_guaranteeA emitAtGuarantee_lockDiscipline)
    (anyContext_guaranteeA releaseAtGuarantee_lockDiscipline)
    (anyContext_guaranteeA deviceReadAtGuarantee_lockDiscipline)
    (anyContext_guaranteeA deviceWriteAtGuarantee_lockDiscipline)
    (anyContext_guaranteeA deviceFallibleReadAtGuarantee_lockDiscipline)
    (anyContext_guaranteeA deviceTransitionAtGuarantee_lockDiscipline)
    (anyContext_guaranteeA deviceConsumeAtGuarantee_lockDiscipline)
    (anyContext_guaranteeA deviceLendAtGuarantee_lockDiscipline)
    (anyContext_guaranteeA deviceTakeBackAtGuarantee_lockDiscipline) hr

/-- Every part-two rule emits a step of a non-lock constructor. -/
theorem partTwoBundleLockDiscipline :
    GroupRulesGuarantee Ref.lockDisciplineAt Group.externalGroupRules := by
  intro name
  cases name <;>
    simp only [Group.externalGroupRules, Group.externalRules, GroupRules.rule, noRule]
  all_goals first
    | exact stepRuleCase_guaranteeA Group.map_case
        (fun s p _ => by simp only [Group.mapStep, Ref.lockDisciplineAt])
    | exact stepRuleCase_guaranteeA Group.unmap_case
        (fun s p _ => by simp only [Group.unmapStep, Ref.lockDisciplineAt])
    | exact stepRuleCase_guaranteeA Group.protect_case
        (fun s p _ => by simp only [Group.protectStep, Ref.lockDisciplineAt])
    | exact stepRuleCase_guaranteeA Group.flush_case
        (fun s p _ => by simp only [Group.flushStep, Ref.lockDisciplineAt])
    | exact stepRuleCase_guaranteeA Group.stateDecl_case
        (fun s p _ => by simp only [Group.stateDeclStep, Ref.lockDisciplineAt])
    | exact stepRuleCase_guaranteeA Group.jump_case
        (fun s p _ => by simp only [Group.jumpStep, Ref.lockDisciplineAt])
    | exact stepRuleCase_guaranteeA Group.jumpLong_case
        (fun s p _ => by simp only [Group.jumpLongStep, Ref.lockDisciplineAt])
    | exact stepRuleCase_guaranteeA Group.entryDecl_case
        (fun s p _ => by simp only [Group.entryDeclStep, Ref.lockDisciplineAt])
    | exact stepRuleCase_guaranteeA Group.waitInterrupt_case
        (fun s p _ => by simp only [Group.waitInterruptStep, Ref.lockDisciplineAt])
    | exact stepRuleCase_guaranteeA Group.stopCore_case
        (fun s p _ => by simp only [Group.stopCoreStep, Ref.lockDisciplineAt])
    | exact noRule_guarantee Ref.lockDisciplineAt

/-- The part-two layer carries lock discipline over any disciplined tail. -/
theorem groupExtRulesLockDiscipline {r : GroupRules}
    (hr : GroupRulesGuarantee Ref.lockDisciplineAt r) :
    GroupRulesGuarantee Ref.lockDisciplineAt (Group.externalRules r) :=
  groupExternalRulesBundleA partTwoBundleLockDiscipline hr

/-- A durability step persists or crashes, neither a lock step. -/
theorem persistGuarantee_lockDiscipline :
    GroupRuleGuarantee Ref.lockDisciplineAt Group.persistRule := by
  intro s t e hr
  rcases Group.persist s e t hr with ⟨p, hok, he, htref, hcrash, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
    rcases p with ⟨c, via, step⟩
    cases step <;> simp only [Group.persistStep, Ref.lockDisciplineAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A protected read emits an access, which is no lock step. -/
theorem protectedReadGuarantee_lockDiscipline :
    GroupRuleGuarantee Ref.lockDisciplineAt Group.protectedReadRule := by
  intro s t e hr
  rcases hr with ⟨c, via, loc, authBy, hok, he, ht⟩ | ⟨c, via, loc, authBy, hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.protectedReadStep,
      Ref.lockDisciplineAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A redundant comparison emits a constant-time step, which is no lock step. -/
theorem redundantCompareGuarantee_lockDiscipline :
    GroupRuleGuarantee Ref.lockDisciplineAt Group.redundantCompareRule := by
  intro s t e hr
  rcases Group.redundantCompare s e t hr with ⟨c, a, b, hok, he, htref, hdur, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.redundantCompareStep,
      Ref.lockDisciplineAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A lane step emits a fence, which is no lock step. -/
theorem laneGuarantee_lockDiscipline :
    GroupRuleGuarantee Ref.lockDisciplineAt Group.laneRule := by
  intro s t e hr
  rcases Group.lane s e t hr with ⟨c, lane, hok, he, htref, hact, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.laneStep, Ref.lockDisciplineAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A barrier step emits a barrier arrival, which is no lock step. -/
theorem barrierGuarantee_lockDiscipline :
    GroupRuleGuarantee Ref.lockDisciplineAt Group.barrierRule := by
  intro s t e hr
  rcases Group.barrier s e t hr with ⟨c, group, hok, he, htref, hcomplete, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.barrierStep, Ref.lockDisciplineAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A special-cell use emits a fence, which is no lock step. -/
theorem specialCellGuarantee_lockDiscipline :
    GroupRuleGuarantee Ref.lockDisciplineAt Group.specialCellRule := by
  intro s t e hr
  rcases Group.specialCell s e t hr with ⟨c, cell, hok, he, htref, hact, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.specialCellStep, Ref.lockDisciplineAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A clock observation emits a clock read, which is no lock step. -/
theorem clockReadGuarantee_lockDiscipline :
    GroupRuleGuarantee Ref.lockDisciplineAt Group.clockReadRule := by
  intro s t e hr
  rcases hr with ⟨c, observed, hok, he, ht⟩ | ⟨c, hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.lockDisciplineAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A system suspend emits a suspend step, which is no lock step. -/
theorem suspendSystemGuarantee_lockDiscipline :
    GroupRuleGuarantee Ref.lockDisciplineAt Group.suspendSystemRule := by
  intro s t e hr
  rcases Group.suspendSystem s e t hr with ⟨c, hctx, he, htref, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.suspendCoreStep, Ref.lockDisciplineAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A core suspend emits a suspend step, which is no lock step. -/
theorem suspendCoreGuarantee_lockDiscipline :
    GroupRuleGuarantee Ref.lockDisciplineAt Group.suspendCoreRule := by
  intro s t e hr
  rcases Group.suspendCore s e t hr with ⟨c, hok, he, htref, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.suspendCoreStep, Ref.lockDisciplineAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A resume arrival emits a resume step, which is no lock step. -/
theorem resumeArrivalGuarantee_lockDiscipline :
    GroupRuleGuarantee Ref.lockDisciplineAt Group.resumeArrivalRule := by
  intro s t e hr
  rcases Group.resumeArrival s e t hr with ⟨c, hok, he, htref, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.resumeArrivalStep, Ref.lockDisciplineAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- The part-three layer carries lock discipline over any disciplined tail. -/
theorem part3RulesLockDiscipline {r : GroupRules}
    (hr : GroupRulesGuarantee Ref.lockDisciplineAt r) :
    GroupRulesGuarantee Ref.lockDisciplineAt (Group.bExternalPart3Rules r) :=
  bExternalPart3RulesGoodA persistGuarantee_lockDiscipline protectedReadGuarantee_lockDiscipline
    redundantCompareGuarantee_lockDiscipline laneGuarantee_lockDiscipline
    barrierGuarantee_lockDiscipline specialCellGuarantee_lockDiscipline
    clockReadGuarantee_lockDiscipline suspendSystemGuarantee_lockDiscipline
    suspendCoreGuarantee_lockDiscipline resumeArrivalGuarantee_lockDiscipline hr

/-- Every field of the combined record carries lock discipline. -/
theorem allRules_guarantee_lockDiscipline :
    GroupRulesGuarantee Ref.lockDisciplineAt allRules :=
  part3RulesLockDiscipline (groupExtRulesLockDiscipline (extRulesLockDiscipline
    (concRulesLockDiscipline (memRulesLockDiscipline secRulesLockDiscipline))))

end Gabbro.Core.Base.Impl
