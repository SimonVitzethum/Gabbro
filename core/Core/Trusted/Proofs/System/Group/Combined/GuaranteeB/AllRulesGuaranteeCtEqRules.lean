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
  Constant-time duration over the combined rules: every visible step carries
  `Ref.ctEqDurAt Group.ctEqFixedDur`. The only rule emitting a `Ref.Step.ctEq` is the redundant
  comparison, whose emitted duration is the fixed constant `Group.ctEqFixedDur` (value 0, independent
  of the compared values); every other rule emits a step of a different shape or no reference step
  at all, for which `ctEqDurAt` holds trivially. The per-rule cases below carry the guarantee
  per visible step; the combination and the trace consequence live in `AllRulesGuaranteeCtEq`.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

/-- A spawn emits a `spawn` step, never a comparison. -/
theorem spawnRule_ctEq : GroupRuleGuarantee (Ref.ctEqDurAt Group.ctEqFixedDur) spawnRule := by
  intro s t e hr
  rcases hr with ⟨c, c', cfg', hs | he⟩
  · rcases hs with ⟨_, heq, ht⟩
    rw [heq]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.ctEqDurAt]
  · rcases he with ⟨_, heq, ht⟩
    rw [heq]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A join emits a `join` step, never a comparison. -/
theorem joinRule_ctEq : GroupRuleGuarantee (Ref.ctEqDurAt Group.ctEqFixedDur) joinRule := by
  intro s t e hr
  rcases hr with ⟨c, c', hs | he⟩
  · rcases hs with ⟨_, heq, ht⟩
    rw [heq]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.ctEqDurAt]
  · rcases he with ⟨_, heq, ht⟩
    rw [heq]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A lock acquisition emits a `lockAcquire` step, never a comparison. -/
theorem lockAcquireRule_ctEq (rank : Nat → Nat) :
    GroupRuleGuarantee (Ref.ctEqDurAt Group.ctEqFixedDur) (lockAcquireRule rank) := by
  intro s t e hr
  rcases lockAcquire rank s e t hr with ⟨c, l, hok, he, htref, hdis, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, lockAcquireStep, Ref.ctEqDurAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A lock release emits a `lockRelease` step, never a comparison. -/
theorem lockReleaseRule_ctEq :
    GroupRuleGuarantee (Ref.ctEqDurAt Group.ctEqFixedDur) lockReleaseRule := by
  intro s t e hr
  rcases lockRelease s e t hr with ⟨c, l, hok, he, htref, hdis, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, lockReleaseStep, Ref.ctEqDurAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A wait emits no reference step. -/
theorem waitConditionRule_ctEq (rank : Nat → Nat) :
    GroupRuleGuarantee (Ref.ctEqDurAt Group.ctEqFixedDur) (waitConditionRule rank) := by
  intro s t e hr
  rcases hr with ⟨c, l, hs | hs⟩
  · rw [hs.2.1]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
  · rw [hs.2.1]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- An answer arrival or question registration emits `recv` or `ask`, never a comparison. -/
theorem askRule_ctEq : GroupRuleGuarantee (Ref.ctEqDurAt Group.ctEqFixedDur) askRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with hgood | ⟨hnot, he, ht⟩
  · rcases hgood with ⟨_, hcase⟩
    rcases hcase with hA | hB
    · rcases hA with ⟨q, m, _, _, _, _, _, _, he, ht⟩
      rw [he]
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.ctEqDurAt]
    · rcases hB with ⟨q, _, _, he, ht⟩
      rw [he]
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.ctEqDurAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- Consuming an answer emits `recv`, never a comparison. -/
theorem consumeAnswerRule_ctEq :
    GroupRuleGuarantee (Ref.ctEqDurAt Group.ctEqFixedDur) consumeAnswerRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with ⟨m, hok, he, ht⟩ | ⟨hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, consumeStep, Ref.ctEqDurAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- An emit is a `send`, never a comparison. -/
theorem emitRule_ctEq : GroupRuleGuarantee (Ref.ctEqDurAt Group.ctEqFixedDur) emitRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with ⟨m, channel, authBy, hpre, hlabel, he, ht⟩ | ⟨hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.ctEqDurAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A release is a `send`, never a comparison. -/
theorem releaseRule_ctEq : GroupRuleGuarantee (Ref.ctEqDurAt Group.ctEqFixedDur) releaseRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with ⟨m, channel, hpre, he, ht⟩ | ⟨hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.ctEqDurAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A device read is an `access`, never a comparison. -/
theorem deviceReadRule_ctEq :
    GroupRuleGuarantee (Ref.ctEqDurAt Group.ctEqFixedDur) deviceReadRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with hr | hr | hr
  · rcases hr with ⟨dev, cap, hok, hloc, husable, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.ctEqDurAt]
  · rcases hr with ⟨hracy, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
  · rcases hr with ⟨hntrace, hnocap, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A device write is an `access`, never a comparison. -/
theorem deviceWriteRule_ctEq :
    GroupRuleGuarantee (Ref.ctEqDurAt Group.ctEqFixedDur) deviceWriteRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with hr | hr | hr
  · rcases hr with ⟨dev, value, cap, hok, hloc, hwrite, husable, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.ctEqDurAt]
  · rcases hr with ⟨hracy, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
  · rcases hr with ⟨hntrace, hnocap, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A fallible device read is an `access` or an error, never a comparison. -/
theorem deviceFallibleReadRule_ctEq :
    GroupRuleGuarantee (Ref.ctEqDurAt Group.ctEqFixedDur) deviceFallibleReadRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with hr | hr | hr | hr
  · rcases hr with ⟨dev, cap, hok, hloc, husable, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.ctEqDurAt]
  · rcases hr with ⟨dev, hok, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
  · rcases hr with ⟨hracy, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
  · rcases hr with ⟨hntrace, hnocap, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A phase transition is a `devicePhase` step, never a comparison. -/
theorem deviceTransitionRule_ctEq :
    GroupRuleGuarantee (Ref.ctEqDurAt Group.ctEqFixedDur) deviceTransitionRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with ⟨dev, next, hok, he, ht⟩ | ⟨hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, deviceTransitionStep, Ref.ctEqDurAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- Consuming a device answer is an `access`, never a comparison. -/
theorem deviceConsumeRule_ctEq :
    GroupRuleGuarantee (Ref.ctEqDurAt Group.ctEqFixedDur) deviceConsumeRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with hr | hr | hr
  · rcases hr with ⟨dev, m, cap, hok, hloc, husable, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.ctEqDurAt]
  · rcases hr with ⟨hhandle, hnotok, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
  · rcases hr with ⟨hnohandle, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A device lend is a `grant`, never a comparison. -/
theorem deviceLendRule_ctEq :
    GroupRuleGuarantee (Ref.ctEqDurAt Group.ctEqFixedDur) deviceLendRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with ⟨d, cap, hok, he, ht⟩ | ⟨hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.ctEqDurAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A device take-back is a `takeBack`, never a comparison. -/
theorem deviceTakeBackRule_ctEq :
    GroupRuleGuarantee (Ref.ctEqDurAt Group.ctEqFixedDur) deviceTakeBackRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with ⟨d, cap, hok, he, ht⟩ | ⟨hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, deviceTakeBackStep, Ref.ctEqDurAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- Part-two cases: every success step below has a shape different from `ctEq`. -/
theorem stepCaseGuarantee_ctEq {α : Type} {ok : BaseSystem → α → Prop} {step : α → Ref.Step}
    {rule : GroupRule} (hc : Group.StepRuleCase ok step rule)
    (hP : ∀ (s : BaseSystem) (p : α),
      ok s p → (Ref.ctEqDurAt Group.ctEqFixedDur) s.toRef (step p)) :
    GroupRuleGuarantee (Ref.ctEqDurAt Group.ctEqFixedDur) rule := by
  intro s t e hr
  rcases hc s t e hr with ⟨p, hok, htref, he, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
    exact hP s p hok
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
theorem mapRule_ctEq : GroupRuleGuarantee (Ref.ctEqDurAt Group.ctEqFixedDur) Group.mapRule :=
  stepCaseGuarantee_ctEq Group.map_case (fun _ _ _ => by simp only [Group.mapStep, Ref.ctEqDurAt])
theorem unmapRule_ctEq : GroupRuleGuarantee (Ref.ctEqDurAt Group.ctEqFixedDur) Group.unmapRule :=
  stepCaseGuarantee_ctEq Group.unmap_case (fun _ _ _ => by simp only [Group.unmapStep, Ref.ctEqDurAt])
theorem protectRule_ctEq : GroupRuleGuarantee (Ref.ctEqDurAt Group.ctEqFixedDur) Group.protectRule :=
  stepCaseGuarantee_ctEq Group.protect_case
    (fun _ _ _ => by simp only [Group.protectStep, Ref.ctEqDurAt])
theorem flushRule_ctEq : GroupRuleGuarantee (Ref.ctEqDurAt Group.ctEqFixedDur) Group.flushRule :=
  stepCaseGuarantee_ctEq Group.flush_case (fun _ _ _ => by simp only [Group.flushStep, Ref.ctEqDurAt])
theorem stateDeclRule_ctEq :
    GroupRuleGuarantee (Ref.ctEqDurAt Group.ctEqFixedDur) Group.stateDeclRule :=
  stepCaseGuarantee_ctEq Group.stateDecl_case
    (fun _ _ _ => by simp only [Group.stateDeclStep, Ref.ctEqDurAt])
theorem jumpRule_ctEq : GroupRuleGuarantee (Ref.ctEqDurAt Group.ctEqFixedDur) Group.jumpRule :=
  stepCaseGuarantee_ctEq Group.jump_case (fun _ _ _ => by simp only [Group.jumpStep, Ref.ctEqDurAt])
theorem jumpLongRule_ctEq :
    GroupRuleGuarantee (Ref.ctEqDurAt Group.ctEqFixedDur) Group.jumpLongRule :=
  stepCaseGuarantee_ctEq Group.jumpLong_case
    (fun _ _ _ => by simp only [Group.jumpLongStep, Group.jumpStep, Ref.ctEqDurAt])
theorem entryDeclRule_ctEq :
    GroupRuleGuarantee (Ref.ctEqDurAt Group.ctEqFixedDur) Group.entryDeclRule :=
  stepCaseGuarantee_ctEq Group.entryDecl_case
    (fun _ _ _ => by simp only [Group.entryDeclStep, Ref.ctEqDurAt])
theorem waitInterruptRule_ctEq :
    GroupRuleGuarantee (Ref.ctEqDurAt Group.ctEqFixedDur) Group.waitInterruptRule :=
  stepCaseGuarantee_ctEq Group.waitInterrupt_case
    (fun _ _ _ => by simp only [Group.waitInterruptStep, Ref.ctEqDurAt])
theorem stopCoreRule_ctEq :
    GroupRuleGuarantee (Ref.ctEqDurAt Group.ctEqFixedDur) Group.stopCoreRule :=
  stepCaseGuarantee_ctEq Group.stopCore_case
    (fun _ _ _ => by simp only [Group.stopCoreStep, Ref.ctEqDurAt])

/-- A persist is a `persist` or a `crash`, never a comparison. -/
theorem persistRule_ctEq :
    GroupRuleGuarantee (Ref.ctEqDurAt Group.ctEqFixedDur) Group.persistRule := by
  intro s t e hr
  rcases Group.persist s e t hr with ⟨p, hok, he, htref, hcrash, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
    rcases p with ⟨c, via, bs⟩
    cases bs <;> simp only [Group.persistStep, Ref.ctEqDurAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A protected read is an `access`, never a comparison. -/
theorem protectedReadRule_ctEq :
    GroupRuleGuarantee (Ref.ctEqDurAt Group.ctEqFixedDur) Group.protectedReadRule := by
  intro s t e hr
  rcases hr with ⟨c, via, loc, authBy, hok, he, ht⟩ | ⟨c, via, loc, authBy, hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.protectedReadStep, Ref.ctEqDurAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A successful comparison carries the fixed duration; an error carries nothing. -/
theorem redundantCompareRule_ctEq :
    GroupRuleGuarantee (Ref.ctEqDurAt Group.ctEqFixedDur) Group.redundantCompareRule := by
  intro s t e hr
  rcases Group.redundantCompare s e t hr with
    ⟨c, a, b, hok, he, htref, hct, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
    exact hct
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A lane use is a `fence`, never a comparison. -/
theorem laneRule_ctEq :
    GroupRuleGuarantee (Ref.ctEqDurAt Group.ctEqFixedDur) Group.laneRule := by
  intro s t e hr
  rcases Group.lane s e t hr with ⟨c, lane, hok, he, htref, hact, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.laneStep, Ref.ctEqDurAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A barrier is a `barrier`, never a comparison. -/
theorem barrierRule_ctEq :
    GroupRuleGuarantee (Ref.ctEqDurAt Group.ctEqFixedDur) Group.barrierRule := by
  intro s t e hr
  rcases Group.barrier s e t hr with ⟨c, group, hok, he, htref, hcomplete, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.barrierStep, Ref.ctEqDurAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A special-cell use is a `fence`, never a comparison. -/
theorem specialCellRule_ctEq :
    GroupRuleGuarantee (Ref.ctEqDurAt Group.ctEqFixedDur) Group.specialCellRule := by
  intro s t e hr
  rcases Group.specialCell s e t hr with
    ⟨c, cell, hok, he, htref, hact, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.specialCellStep, Ref.ctEqDurAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A clock observation is a `clockRead`, never a comparison. -/
theorem clockReadRule_ctEq :
    GroupRuleGuarantee (Ref.ctEqDurAt Group.ctEqFixedDur) Group.clockReadRule := by
  intro s t e hr
  rcases hr with ⟨c, observed, hok, he, ht⟩ | ⟨c, hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.ctEqDurAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- Suspending a system is a `suspend`, never a comparison. -/
theorem suspendSystemRule_ctEq :
    GroupRuleGuarantee (Ref.ctEqDurAt Group.ctEqFixedDur) Group.suspendSystemRule := by
  intro s t e hr
  rcases Group.suspendSystem s e t hr with ⟨c, hctx, he, htref, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.suspendCoreStep, Ref.ctEqDurAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- Suspending a core is a `suspend`, never a comparison. -/
theorem suspendCoreRule_ctEq :
    GroupRuleGuarantee (Ref.ctEqDurAt Group.ctEqFixedDur) Group.suspendCoreRule := by
  intro s t e hr
  rcases Group.suspendCore s e t hr with ⟨c, hok, he, htref, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.suspendCoreStep, Ref.ctEqDurAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- Resuming is a `resume`, never a comparison. -/
theorem resumeArrivalRule_ctEq :
    GroupRuleGuarantee (Ref.ctEqDurAt Group.ctEqFixedDur) Group.resumeArrivalRule := by
  intro s t e hr
  rcases Group.resumeArrival s e t hr with ⟨c, hok, he, htref, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.resumeArrivalStep, Ref.ctEqDurAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A key allocation is an `alloc`, never a comparison. -/
theorem keyCreateRule_ctEq :
    GroupRuleGuarantee (Ref.ctEqDurAt Group.ctEqFixedDur) keyCreateRule := by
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
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef, allocStep, Ref.ctEqDurAt]
    | error k =>
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A nonce allocation is an `alloc`, never a comparison. -/
theorem nonceCreateRule_ctEq :
    GroupRuleGuarantee (Ref.ctEqDurAt Group.ctEqFixedDur) nonceCreateRule := by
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
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef, allocStep, Ref.ctEqDurAt]
    | error k =>
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A wrap is a `crypto` or a `wrap`, never a comparison. -/
theorem wrapRule_ctEq : GroupRuleGuarantee (Ref.ctEqDurAt Group.ctEqFixedDur) wrapRule := by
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
      cases hm : op.mode <;> simp only [wrapStep, hm, Ref.ctEqDurAt]
    | error k =>
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A measurement is an `access`, never a comparison. -/
theorem measureRule_ctEq :
    GroupRuleGuarantee (Ref.ctEqDurAt Group.ctEqFixedDur) measureRule := by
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
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef, accessStep, Ref.ctEqDurAt]
    | error k =>
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- An attestation is a `send`, never a comparison. -/
theorem attestRule_ctEq :
    GroupRuleGuarantee (Ref.ctEqDurAt Group.ctEqFixedDur) attestRule := by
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
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef, attestStep, Ref.ctEqDurAt]
    | error k =>
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A high erasure is an `erase`, never a comparison. -/
theorem eraseHighRule_ctEq :
    GroupRuleGuarantee (Ref.ctEqDurAt Group.ctEqFixedDur) eraseHighRule := by
  intro s t e hr
  rcases eraseHighToRef s e t hr with ⟨op, hspec, hcan, he, htref, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, eraseStep, Ref.ctEqDurAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

end Gabbro.Core.Base.Impl
