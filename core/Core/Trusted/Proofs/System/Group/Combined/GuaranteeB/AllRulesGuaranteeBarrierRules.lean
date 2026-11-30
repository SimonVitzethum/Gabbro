module

public import Core.Trusted.Proofs.System.Group.Combined.AllRules
public import Core.Trusted.Proofs.System.Group.Combined.AllRulesRefines
public import Core.Trusted.Proofs.System.Simulates
public import Core.Trusted.Simulation
public import Core.Trusted.Properties2
public import Core.Trusted.Proofs.System.Discharge.Memory
public import Core.Trusted.Proofs.System.Group.Concurrency.LocksProofs
public import Core.Trusted.Proofs.System.Group.Concurrency.SpawnJoin
public import Core.Trusted.Proofs.System.Group.External.Ask
public import Core.Trusted.Proofs.System.Group.External.Channel
public import Core.Trusted.Proofs.System.Group.External.Device
public import Core.Trusted.Proofs.System.Group.External.DeviceControl
public import Core.Trusted.Proofs.System.Group.AddressSpace
public import Core.Trusted.Proofs.System.Group.Execution
public import Core.Trusted.Proofs.System.Group.Control
public import Core.Trusted.Proofs.System.Group.Persist
public import Core.Trusted.Proofs.System.Group.ProtectedRead
public import Core.Trusted.Proofs.System.Group.RedundantCompare
public import Core.Trusted.Proofs.System.Group.Accelerator
public import Core.Trusted.Proofs.System.Group.SuspendResume
public import Core.Trusted.Proofs.System.Group.ClockRead
public import Core.Trusted.Proofs.System.Group.Security.Common
public import Core.Trusted.Proofs.System.Group.Security.KeyCreate
public import Core.Trusted.Proofs.System.Group.Security.NonceCreate
public import Core.Trusted.Proofs.System.Group.Security.Wrap
public import Core.Trusted.Proofs.System.Group.Security.Measure
public import Core.Trusted.Proofs.System.Group.Security.Attest
public import Core.Trusted.Proofs.System.Group.Security.EraseHigh
public import Core.Trusted.Proofs.System.Group.BExternalPart3
public import Core.Trusted.Proofs.System.Group.Aussagen
public import Core.Trusted.Proofs.System.Group.Memory.Bundle
public import Core.Trusted.Proofs.System.Group.Memory.Rules

/-
  Barrier completion over the combined rules: every visible step carries `Ref.barrierCompleteAt`.
  The only rule emitting a `Ref.Step.barrier` is the group barrier, whose premise is exactly the
  reference barrier-completion guarantee; every other rule emits a step of a different shape or no
  reference step at all, for which `barrierCompleteAt` holds trivially. The trace consequence turns
  a system run into a barrier-complete reference run.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

/-- A spawn emits a `spawn` step, never a barrier. -/
theorem spawnRule_barrier : GroupRuleGuarantee (Ref.barrierCompleteAt) spawnRule := by
  intro s t e hr
  rcases hr with ⟨c, c', cfg', hs | he⟩
  · rcases hs with ⟨_, heq, ht⟩
    rw [heq]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.barrierCompleteAt]
  · rcases he with ⟨_, heq, ht⟩
    rw [heq]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A join emits a `join` step, never a barrier. -/
theorem joinRule_barrier : GroupRuleGuarantee (Ref.barrierCompleteAt) joinRule := by
  intro s t e hr
  rcases hr with ⟨c, c', hs | he⟩
  · rcases hs with ⟨_, heq, ht⟩
    rw [heq]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.barrierCompleteAt]
  · rcases he with ⟨_, heq, ht⟩
    rw [heq]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A lock acquisition emits a `lockAcquire` step, never a barrier. -/
theorem lockAcquireRule_barrier (rank : Nat → Nat) :
    GroupRuleGuarantee (Ref.barrierCompleteAt) (lockAcquireRule rank) := by
  intro s t e hr
  rcases lockAcquire rank s e t hr with ⟨c, l, hok, he, htref, hdis, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, lockAcquireStep, Ref.barrierCompleteAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A lock release emits a `lockRelease` step, never a barrier. -/
theorem lockReleaseRule_barrier :
    GroupRuleGuarantee (Ref.barrierCompleteAt) lockReleaseRule := by
  intro s t e hr
  rcases lockRelease s e t hr with ⟨c, l, hok, he, htref, hdis, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, lockReleaseStep, Ref.barrierCompleteAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A wait emits no reference step. -/
theorem waitConditionRule_barrier (rank : Nat → Nat) :
    GroupRuleGuarantee (Ref.barrierCompleteAt) (waitConditionRule rank) := by
  intro s t e hr
  rcases hr with ⟨c, l, hs | hs⟩
  · rw [hs.2.1]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
  · rw [hs.2.1]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- An answer arrival or question registration emits `recv` or `ask`, never a barrier. -/
theorem askRule_barrier : GroupRuleGuarantee (Ref.barrierCompleteAt) askRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with hgood | ⟨hnot, he, ht⟩
  · rcases hgood with ⟨_, hcase⟩
    rcases hcase with hA | hB
    · rcases hA with ⟨q, m, _, _, _, _, _, _, he, ht⟩
      rw [he]
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.barrierCompleteAt]
    · rcases hB with ⟨q, _, _, he, ht⟩
      rw [he]
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.barrierCompleteAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- Consuming an answer emits `recv`, never a barrier. -/
theorem consumeAnswerRule_barrier :
    GroupRuleGuarantee (Ref.barrierCompleteAt) consumeAnswerRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with ⟨m, hok, he, ht⟩ | ⟨hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, consumeStep, Ref.barrierCompleteAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- An emit is a `send`, never a barrier. -/
theorem emitRule_barrier : GroupRuleGuarantee (Ref.barrierCompleteAt) emitRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with ⟨m, channel, authBy, hpre, hlabel, he, ht⟩ | ⟨hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.barrierCompleteAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A release is a `send`, never a barrier. -/
theorem releaseRule_barrier : GroupRuleGuarantee (Ref.barrierCompleteAt) releaseRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with ⟨m, channel, hpre, he, ht⟩ | ⟨hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.barrierCompleteAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A device read is an `access`, never a barrier. -/
theorem deviceReadRule_barrier :
    GroupRuleGuarantee (Ref.barrierCompleteAt) deviceReadRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with hr | hr | hr
  · rcases hr with ⟨dev, cap, hok, hloc, husable, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.barrierCompleteAt]
  · rcases hr with ⟨hracy, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
  · rcases hr with ⟨hntrace, hnocap, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A device write is an `access`, never a barrier. -/
theorem deviceWriteRule_barrier :
    GroupRuleGuarantee (Ref.barrierCompleteAt) deviceWriteRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with hr | hr | hr
  · rcases hr with ⟨dev, value, cap, hok, hloc, hwrite, husable, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.barrierCompleteAt]
  · rcases hr with ⟨hracy, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
  · rcases hr with ⟨hntrace, hnocap, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A fallible device read is an `access` or an error, never a barrier. -/
theorem deviceFallibleReadRule_barrier :
    GroupRuleGuarantee (Ref.barrierCompleteAt) deviceFallibleReadRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with hr | hr | hr | hr
  · rcases hr with ⟨dev, cap, hok, hloc, husable, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.barrierCompleteAt]
  · rcases hr with ⟨dev, hok, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
  · rcases hr with ⟨hracy, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
  · rcases hr with ⟨hntrace, hnocap, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A phase transition is a `devicePhase` step, never a barrier. -/
theorem deviceTransitionRule_barrier :
    GroupRuleGuarantee (Ref.barrierCompleteAt) deviceTransitionRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with ⟨dev, next, hok, he, ht⟩ | ⟨hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, deviceTransitionStep, Ref.barrierCompleteAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- Consuming a device answer is an `access`, never a barrier. -/
theorem deviceConsumeRule_barrier :
    GroupRuleGuarantee (Ref.barrierCompleteAt) deviceConsumeRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with hr | hr | hr
  · rcases hr with ⟨dev, m, cap, hok, hloc, husable, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.barrierCompleteAt]
  · rcases hr with ⟨hhandle, hnotok, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
  · rcases hr with ⟨hnohandle, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A device lend is a `grant`, never a barrier. -/
theorem deviceLendRule_barrier :
    GroupRuleGuarantee (Ref.barrierCompleteAt) deviceLendRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with ⟨d, cap, hok, he, ht⟩ | ⟨hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.barrierCompleteAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A device take-back is a `takeBack`, never a barrier. -/
theorem deviceTakeBackRule_barrier :
    GroupRuleGuarantee (Ref.barrierCompleteAt) deviceTakeBackRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with ⟨d, cap, hok, he, ht⟩ | ⟨hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, deviceTakeBackStep, Ref.barrierCompleteAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- Part-two cases: every success step below has a shape different from `barrier`. -/
theorem stepCaseGuarantee_barrier {α : Type} {ok : BaseSystem → α → Prop} {step : α → Ref.Step}
    {rule : GroupRule} (hc : Group.StepRuleCase ok step rule)
    (hP : ∀ (s : BaseSystem) (p : α), ok s p → Ref.barrierCompleteAt s.toRef (step p)) :
    GroupRuleGuarantee Ref.barrierCompleteAt rule := by
  intro s t e hr
  rcases hc s t e hr with ⟨p, hok, htref, he, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
    exact hP s p hok
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
theorem mapRule_barrier : GroupRuleGuarantee Ref.barrierCompleteAt Group.mapRule :=
  stepCaseGuarantee_barrier Group.map_case
    (fun _ _ _ => by simp only [Group.mapStep, Ref.barrierCompleteAt])
theorem unmapRule_barrier : GroupRuleGuarantee Ref.barrierCompleteAt Group.unmapRule :=
  stepCaseGuarantee_barrier Group.unmap_case
    (fun _ _ _ => by simp only [Group.unmapStep, Ref.barrierCompleteAt])
theorem protectRule_barrier : GroupRuleGuarantee Ref.barrierCompleteAt Group.protectRule :=
  stepCaseGuarantee_barrier Group.protect_case
    (fun _ _ _ => by simp only [Group.protectStep, Ref.barrierCompleteAt])
theorem flushRule_barrier : GroupRuleGuarantee Ref.barrierCompleteAt Group.flushRule :=
  stepCaseGuarantee_barrier Group.flush_case
    (fun _ _ _ => by simp only [Group.flushStep, Ref.barrierCompleteAt])
theorem stateDeclRule_barrier : GroupRuleGuarantee Ref.barrierCompleteAt Group.stateDeclRule :=
  stepCaseGuarantee_barrier Group.stateDecl_case
    (fun _ _ _ => by simp only [Group.stateDeclStep, Ref.barrierCompleteAt])
theorem jumpRule_barrier : GroupRuleGuarantee Ref.barrierCompleteAt Group.jumpRule :=
  stepCaseGuarantee_barrier Group.jump_case
    (fun _ _ _ => by simp only [Group.jumpStep, Ref.barrierCompleteAt])
theorem jumpLongRule_barrier : GroupRuleGuarantee Ref.barrierCompleteAt Group.jumpLongRule :=
  stepCaseGuarantee_barrier Group.jumpLong_case
    (fun _ _ _ => by simp only [Group.jumpLongStep, Group.jumpStep, Ref.barrierCompleteAt])
theorem entryDeclRule_barrier : GroupRuleGuarantee Ref.barrierCompleteAt Group.entryDeclRule :=
  stepCaseGuarantee_barrier Group.entryDecl_case
    (fun _ _ _ => by simp only [Group.entryDeclStep, Ref.barrierCompleteAt])
theorem waitInterruptRule_barrier :
    GroupRuleGuarantee Ref.barrierCompleteAt Group.waitInterruptRule :=
  stepCaseGuarantee_barrier Group.waitInterrupt_case
    (fun _ _ _ => by simp only [Group.waitInterruptStep, Ref.barrierCompleteAt])
theorem stopCoreRule_barrier : GroupRuleGuarantee Ref.barrierCompleteAt Group.stopCoreRule :=
  stepCaseGuarantee_barrier Group.stopCore_case
    (fun _ _ _ => by simp only [Group.stopCoreStep, Ref.barrierCompleteAt])

/-- A persist is a `persist` or a `crash`, never a barrier. -/
theorem persistRule_barrier :
    GroupRuleGuarantee (Ref.barrierCompleteAt) Group.persistRule := by
  intro s t e hr
  rcases Group.persist s e t hr with ⟨p, hok, he, htref, hcrash, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
    rcases p with ⟨c, via, bs⟩
    cases bs <;> simp only [Group.persistStep, Ref.barrierCompleteAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A protected read is an `access`, never a barrier. -/
theorem protectedReadRule_barrier :
    GroupRuleGuarantee (Ref.barrierCompleteAt) Group.protectedReadRule := by
  intro s t e hr
  rcases hr with ⟨c, via, loc, authBy, hok, he, ht⟩ | ⟨c, via, loc, authBy, hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.protectedReadStep, Ref.barrierCompleteAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A successful comparison emits a `ctEq`, never a barrier. -/
theorem redundantCompareRule_barrier :
    GroupRuleGuarantee (Ref.barrierCompleteAt) Group.redundantCompareRule := by
  intro s t e hr
  rcases Group.redundantCompare s e t hr with
    ⟨c, a, b, hok, he, htref, hct, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.redundantCompareStep,
      Ref.barrierCompleteAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A lane use is a `fence`, never a barrier. -/
theorem laneRule_barrier :
    GroupRuleGuarantee (Ref.barrierCompleteAt) Group.laneRule := by
  intro s t e hr
  rcases Group.lane s e t hr with ⟨c, lane, hok, he, htref, hact, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.laneStep, Ref.barrierCompleteAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A barrier passes only when complete; an error carries nothing. -/
theorem barrierRule_barrier :
    GroupRuleGuarantee (Ref.barrierCompleteAt) Group.barrierRule := by
  intro s t e hr
  rcases Group.barrier s e t hr with ⟨c, group, hok, he, htref, hcomplete, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
    exact hcomplete
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A special-cell use is a `fence`, never a barrier. -/
theorem specialCellRule_barrier :
    GroupRuleGuarantee (Ref.barrierCompleteAt) Group.specialCellRule := by
  intro s t e hr
  rcases Group.specialCell s e t hr with
    ⟨c, cell, hok, he, htref, hact, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.specialCellStep, Ref.barrierCompleteAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A clock observation is a `clockRead`, never a barrier. -/
theorem clockReadRule_barrier :
    GroupRuleGuarantee (Ref.barrierCompleteAt) Group.clockReadRule := by
  intro s t e hr
  rcases hr with ⟨c, observed, hok, he, ht⟩ | ⟨c, hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.barrierCompleteAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- Suspending a system is a `suspend`, never a barrier. -/
theorem suspendSystemRule_barrier :
    GroupRuleGuarantee (Ref.barrierCompleteAt) Group.suspendSystemRule := by
  intro s t e hr
  rcases Group.suspendSystem s e t hr with ⟨c, hctx, he, htref, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.suspendCoreStep, Ref.barrierCompleteAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- Suspending a core is a `suspend`, never a barrier. -/
theorem suspendCoreRule_barrier :
    GroupRuleGuarantee (Ref.barrierCompleteAt) Group.suspendCoreRule := by
  intro s t e hr
  rcases Group.suspendCore s e t hr with ⟨c, hok, he, htref, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.suspendCoreStep, Ref.barrierCompleteAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- Resuming is a `resume`, never a barrier. -/
theorem resumeArrivalRule_barrier :
    GroupRuleGuarantee (Ref.barrierCompleteAt) Group.resumeArrivalRule := by
  intro s t e hr
  rcases Group.resumeArrival s e t hr with ⟨c, hok, he, htref, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.resumeArrivalStep, Ref.barrierCompleteAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A key allocation is an `alloc`, never a barrier. -/
theorem keyCreateRule_barrier :
    GroupRuleGuarantee (Ref.barrierCompleteAt) keyCreateRule := by
  intro s t e hr
  rcases hr with ⟨o, hspec, hrel⟩
  cases e with
  | none => exact False.elim (by simpa only [allocRel] using hrel)
  | some ev =>
    cases ev with
    | ref st =>
      have h : st = allocStep o ∧ allocCan s o ∧ t = allocApply s o := by
        simpa only [allocRel] using hrel
      rcases h with ⟨hst, hcan, ht⟩
      subst st
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef, allocStep, Ref.barrierCompleteAt]
    | error k =>
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A nonce allocation is an `alloc`, never a barrier. -/
theorem nonceCreateRule_barrier :
    GroupRuleGuarantee (Ref.barrierCompleteAt) nonceCreateRule := by
  intro s t e hr
  rcases hr with ⟨o, hspec, hrel⟩
  cases e with
  | none => exact False.elim (by simpa only [allocRel] using hrel)
  | some ev =>
    cases ev with
    | ref st =>
      have h : st = allocStep o ∧ allocCan s o ∧ t = allocApply s o := by
        simpa only [allocRel] using hrel
      rcases h with ⟨hst, hcan, ht⟩
      subst st
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef, allocStep, Ref.barrierCompleteAt]
    | error k =>
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A wrap is a `crypto` or a `wrap`, never a barrier. -/
theorem wrapRule_barrier : GroupRuleGuarantee (Ref.barrierCompleteAt) wrapRule := by
  intro s t e hr
  rcases hr with ⟨op, hrel⟩
  cases e with
  | none => exact False.elim (by simpa only [wrapRel] using hrel)
  | some ev =>
    cases ev with
    | ref st =>
      have h : st = wrapStep s op ∧ wrapCan s op ∧ t = wrapApply s op := by
        simpa only [wrapRel] using hrel
      rcases h with ⟨hst, hcan, ht⟩
      subst st
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
      cases hm : op.mode <;> simp only [wrapStep, hm, Ref.barrierCompleteAt]
    | error k =>
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A measurement is an `access`, never a barrier. -/
theorem measureRule_barrier :
    GroupRuleGuarantee (Ref.barrierCompleteAt) measureRule := by
  intro s t e hr
  rcases hr with ⟨op, hspec, hrel⟩
  cases e with
  | none => exact False.elim (by simpa only [accessRel] using hrel)
  | some ev =>
    cases ev with
    | ref st =>
      have h : st = accessStep s op ∧ accessCan s op ∧ t = accessApply s op := by
        simpa only [accessRel] using hrel
      rcases h with ⟨hst, hcan, ht⟩
      subst st
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef, accessStep, Ref.barrierCompleteAt]
    | error k =>
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- An attestation is a `send`, never a barrier. -/
theorem attestRule_barrier :
    GroupRuleGuarantee (Ref.barrierCompleteAt) attestRule := by
  intro s t e hr
  rcases hr with ⟨op, hrel⟩
  cases e with
  | none => exact False.elim (by simpa only [attestRel] using hrel)
  | some ev =>
    cases ev with
    | ref st =>
      have h : st = attestStep s op ∧ attestCan s op ∧ t = attestApply s op := by
        simpa only [attestRel] using hrel
      rcases h with ⟨hst, hcan, ht⟩
      subst st
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef, attestStep, Ref.barrierCompleteAt]
    | error k =>
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A high erasure is an `erase`, never a barrier. -/
theorem eraseHighRule_barrier :
    GroupRuleGuarantee (Ref.barrierCompleteAt) eraseHighRule := by
  intro s t e hr
  rcases eraseHighToRef s e t hr with ⟨op, hspec, hcan, he, htref, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, eraseStep, Ref.barrierCompleteAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

end Gabbro.Core.Base.Impl
