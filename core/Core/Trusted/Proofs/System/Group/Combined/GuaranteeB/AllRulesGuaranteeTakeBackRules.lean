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
  Erasure order over the combined rules: every visible step carries `Ref.takeBackOrderAt`. The only
  rules emitting a `Ref.Step.takeBack` are the memory take-back and the device take-back, whose
  premises require the high cell to be erased already; every other rule emits a step of a different
  shape or no reference step at all, for which `takeBackOrderAt` holds trivially. The per-rule
  cases below carry the guarantee per visible step; the combination and the trace consequence live
  in `AllRulesGuaranteeTakeBack`.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

/-- A spawn emits a `spawn` step, never a take-back. -/
theorem spawnRule_takeBack : GroupRuleGuarantee (Ref.takeBackOrderAt) spawnRule := by
  intro s t e hr
  rcases hr with ⟨c, c', cfg', hs | he⟩
  · rcases hs with ⟨_, heq, ht⟩
    rw [heq]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.takeBackOrderAt]
  · rcases he with ⟨_, heq, ht⟩
    rw [heq]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A join emits a `join` step, never a take-back. -/
theorem joinRule_takeBack : GroupRuleGuarantee (Ref.takeBackOrderAt) joinRule := by
  intro s t e hr
  rcases hr with ⟨c, c', hs | he⟩
  · rcases hs with ⟨_, heq, ht⟩
    rw [heq]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.takeBackOrderAt]
  · rcases he with ⟨_, heq, ht⟩
    rw [heq]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A lock acquisition emits a `lockAcquire` step, never a take-back. -/
theorem lockAcquireRule_takeBack (rank : Nat → Nat) :
    GroupRuleGuarantee (Ref.takeBackOrderAt) (lockAcquireRule rank) := by
  intro s t e hr
  rcases lockAcquire rank s e t hr with ⟨c, l, hok, he, htref, hdis, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, lockAcquireStep, Ref.takeBackOrderAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A lock release emits a `lockRelease` step, never a take-back. -/
theorem lockReleaseRule_takeBack :
    GroupRuleGuarantee (Ref.takeBackOrderAt) lockReleaseRule := by
  intro s t e hr
  rcases lockRelease s e t hr with ⟨c, l, hok, he, htref, hdis, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, lockReleaseStep, Ref.takeBackOrderAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A wait emits no reference step. -/
theorem waitConditionRule_takeBack (rank : Nat → Nat) :
    GroupRuleGuarantee (Ref.takeBackOrderAt) (waitConditionRule rank) := by
  intro s t e hr
  rcases hr with ⟨c, l, hs | hs⟩
  · rw [hs.2.1]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
  · rw [hs.2.1]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- An answer arrival or question registration emits `recv` or `ask`, never a take-back. -/
theorem askRule_takeBack : GroupRuleGuarantee (Ref.takeBackOrderAt) askRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with hgood | ⟨hnot, he, ht⟩
  · rcases hgood with ⟨_, hcase⟩
    rcases hcase with hA | hB
    · rcases hA with ⟨q, m, _, _, _, _, _, _, he, ht⟩
      rw [he]
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.takeBackOrderAt]
    · rcases hB with ⟨q, _, _, he, ht⟩
      rw [he]
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.takeBackOrderAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- Consuming an answer emits `recv`, never a take-back. -/
theorem consumeAnswerRule_takeBack :
    GroupRuleGuarantee (Ref.takeBackOrderAt) consumeAnswerRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with ⟨m, hok, he, ht⟩ | ⟨hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, consumeStep, Ref.takeBackOrderAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- An emit is a `send`, never a take-back. -/
theorem emitRule_takeBack : GroupRuleGuarantee (Ref.takeBackOrderAt) emitRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with ⟨m, channel, authBy, hpre, hlabel, he, ht⟩ | ⟨hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.takeBackOrderAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A release is a `send`, never a take-back. -/
theorem releaseRule_takeBack : GroupRuleGuarantee (Ref.takeBackOrderAt) releaseRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with ⟨m, channel, hpre, he, ht⟩ | ⟨hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.takeBackOrderAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A device read is an `access`, never a take-back. -/
theorem deviceReadRule_takeBack :
    GroupRuleGuarantee (Ref.takeBackOrderAt) deviceReadRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with hr | hr | hr
  · rcases hr with ⟨dev, cap, hok, hloc, husable, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.takeBackOrderAt]
  · rcases hr with ⟨hracy, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
  · rcases hr with ⟨hntrace, hnocap, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A device write is an `access`, never a take-back. -/
theorem deviceWriteRule_takeBack :
    GroupRuleGuarantee (Ref.takeBackOrderAt) deviceWriteRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with hr | hr | hr
  · rcases hr with ⟨dev, value, cap, hok, hloc, hwrite, husable, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.takeBackOrderAt]
  · rcases hr with ⟨hracy, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
  · rcases hr with ⟨hntrace, hnocap, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A fallible device read is an `access` or an error, never a take-back. -/
theorem deviceFallibleReadRule_takeBack :
    GroupRuleGuarantee (Ref.takeBackOrderAt) deviceFallibleReadRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with hr | hr | hr | hr
  · rcases hr with ⟨dev, cap, hok, hloc, husable, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.takeBackOrderAt]
  · rcases hr with ⟨dev, hok, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
  · rcases hr with ⟨hracy, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
  · rcases hr with ⟨hntrace, hnocap, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A phase transition is a `devicePhase` step, never a take-back. -/
theorem deviceTransitionRule_takeBack :
    GroupRuleGuarantee (Ref.takeBackOrderAt) deviceTransitionRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with ⟨dev, next, hok, he, ht⟩ | ⟨hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, deviceTransitionStep, Ref.takeBackOrderAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- Consuming a device answer is an `access`, never a take-back. -/
theorem deviceConsumeRule_takeBack :
    GroupRuleGuarantee (Ref.takeBackOrderAt) deviceConsumeRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with hr | hr | hr
  · rcases hr with ⟨dev, m, cap, hok, hloc, husable, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.takeBackOrderAt]
  · rcases hr with ⟨hhandle, hnotok, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
  · rcases hr with ⟨hnohandle, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A device lend is a `grant`, never a take-back. -/
theorem deviceLendRule_takeBack :
    GroupRuleGuarantee (Ref.takeBackOrderAt) deviceLendRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with ⟨d, cap, hok, he, ht⟩ | ⟨hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.takeBackOrderAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- Part-two cases: every success step below takes back only what it erased. -/
theorem stepCaseGuarantee_takeBack {α : Type} {ok : BaseSystem → α → Prop} {step : α → Ref.Step}
    {rule : GroupRule} (hc : Group.StepRuleCase ok step rule)
    (hP : ∀ (s : BaseSystem) (p : α), ok s p → Ref.takeBackOrderAt s.toRef (step p)) :
    GroupRuleGuarantee Ref.takeBackOrderAt rule := by
  intro s t e hr
  rcases hc s t e hr with ⟨p, hok, htref, he, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
    exact hP s p hok
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
theorem mapRule_takeBack : GroupRuleGuarantee Ref.takeBackOrderAt Group.mapRule :=
  stepCaseGuarantee_takeBack Group.map_case
    (fun _ _ _ => by simp only [Group.mapStep, Ref.takeBackOrderAt])
theorem unmapRule_takeBack : GroupRuleGuarantee Ref.takeBackOrderAt Group.unmapRule :=
  stepCaseGuarantee_takeBack Group.unmap_case
    (fun _ _ _ => by simp only [Group.unmapStep, Ref.takeBackOrderAt])
theorem protectRule_takeBack : GroupRuleGuarantee Ref.takeBackOrderAt Group.protectRule :=
  stepCaseGuarantee_takeBack Group.protect_case
    (fun _ _ _ => by simp only [Group.protectStep, Ref.takeBackOrderAt])
theorem flushRule_takeBack : GroupRuleGuarantee Ref.takeBackOrderAt Group.flushRule :=
  stepCaseGuarantee_takeBack Group.flush_case
    (fun _ _ _ => by simp only [Group.flushStep, Ref.takeBackOrderAt])
theorem stateDeclRule_takeBack : GroupRuleGuarantee Ref.takeBackOrderAt Group.stateDeclRule :=
  stepCaseGuarantee_takeBack Group.stateDecl_case
    (fun _ _ _ => by simp only [Group.stateDeclStep, Ref.takeBackOrderAt])
theorem jumpRule_takeBack : GroupRuleGuarantee Ref.takeBackOrderAt Group.jumpRule :=
  stepCaseGuarantee_takeBack Group.jump_case
    (fun _ _ _ => by simp only [Group.jumpStep, Ref.takeBackOrderAt])
theorem jumpLongRule_takeBack : GroupRuleGuarantee Ref.takeBackOrderAt Group.jumpLongRule :=
  stepCaseGuarantee_takeBack Group.jumpLong_case
    (fun _ _ _ => by simp only [Group.jumpLongStep, Group.jumpStep, Ref.takeBackOrderAt])
theorem entryDeclRule_takeBack : GroupRuleGuarantee Ref.takeBackOrderAt Group.entryDeclRule :=
  stepCaseGuarantee_takeBack Group.entryDecl_case
    (fun _ _ _ => by simp only [Group.entryDeclStep, Ref.takeBackOrderAt])
theorem waitInterruptRule_takeBack :
    GroupRuleGuarantee Ref.takeBackOrderAt Group.waitInterruptRule :=
  stepCaseGuarantee_takeBack Group.waitInterrupt_case
    (fun _ _ _ => by simp only [Group.waitInterruptStep, Ref.takeBackOrderAt])
theorem stopCoreRule_takeBack : GroupRuleGuarantee Ref.takeBackOrderAt Group.stopCoreRule :=
  stepCaseGuarantee_takeBack Group.stopCore_case
    (fun _ _ _ => by simp only [Group.stopCoreStep, Ref.takeBackOrderAt])

/-- A persist is a `persist` or a `crash`, never a take-back. -/
theorem persistRule_takeBack :
    GroupRuleGuarantee (Ref.takeBackOrderAt) Group.persistRule := by
  intro s t e hr
  rcases Group.persist s e t hr with ⟨p, hok, he, htref, hcrash, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
    rcases p with ⟨c, via, bs⟩
    cases bs <;> simp only [Group.persistStep, Ref.takeBackOrderAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A protected read is an `access`, never a take-back. -/
theorem protectedReadRule_takeBack :
    GroupRuleGuarantee (Ref.takeBackOrderAt) Group.protectedReadRule := by
  intro s t e hr
  rcases hr with ⟨c, via, loc, authBy, hok, he, ht⟩ | ⟨c, via, loc, authBy, hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.protectedReadStep, Ref.takeBackOrderAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A successful comparison emits a `ctEq`, never a take-back. -/
theorem redundantCompareRule_takeBack :
    GroupRuleGuarantee (Ref.takeBackOrderAt) Group.redundantCompareRule := by
  intro s t e hr
  rcases Group.redundantCompare s e t hr with
    ⟨c, a, b, hok, he, htref, hct, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.redundantCompareStep,
      Ref.takeBackOrderAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A lane use is a `fence`, never a take-back. -/
theorem laneRule_takeBack :
    GroupRuleGuarantee (Ref.takeBackOrderAt) Group.laneRule := by
  intro s t e hr
  rcases Group.lane s e t hr with ⟨c, lane, hok, he, htref, hact, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.laneStep, Ref.takeBackOrderAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A barrier is a `barrier`, never a take-back. -/
theorem barrierRule_takeBack :
    GroupRuleGuarantee (Ref.takeBackOrderAt) Group.barrierRule := by
  intro s t e hr
  rcases Group.barrier s e t hr with ⟨c, group, hok, he, htref, hcomplete, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.barrierStep, Ref.takeBackOrderAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A special-cell use is a `fence`, never a take-back. -/
theorem specialCellRule_takeBack :
    GroupRuleGuarantee (Ref.takeBackOrderAt) Group.specialCellRule := by
  intro s t e hr
  rcases Group.specialCell s e t hr with
    ⟨c, cell, hok, he, htref, hact, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.specialCellStep, Ref.takeBackOrderAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A clock observation is a `clockRead`, never a take-back. -/
theorem clockReadRule_takeBack :
    GroupRuleGuarantee (Ref.takeBackOrderAt) Group.clockReadRule := by
  intro s t e hr
  rcases hr with ⟨c, observed, hok, he, ht⟩ | ⟨c, hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.takeBackOrderAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- Suspending a system is a `suspend`, never a take-back. -/
theorem suspendSystemRule_takeBack :
    GroupRuleGuarantee (Ref.takeBackOrderAt) Group.suspendSystemRule := by
  intro s t e hr
  rcases Group.suspendSystem s e t hr with ⟨c, hctx, he, htref, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.suspendCoreStep, Ref.takeBackOrderAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- Suspending a core is a `suspend`, never a take-back. -/
theorem suspendCoreRule_takeBack :
    GroupRuleGuarantee (Ref.takeBackOrderAt) Group.suspendCoreRule := by
  intro s t e hr
  rcases Group.suspendCore s e t hr with ⟨c, hok, he, htref, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.suspendCoreStep, Ref.takeBackOrderAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- Resuming is a `resume`, never a take-back. -/
theorem resumeArrivalRule_takeBack :
    GroupRuleGuarantee (Ref.takeBackOrderAt) Group.resumeArrivalRule := by
  intro s t e hr
  rcases Group.resumeArrival s e t hr with ⟨c, hok, he, htref, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.resumeArrivalStep, Ref.takeBackOrderAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A key allocation is an `alloc`, never a take-back. -/
theorem keyCreateRule_takeBack :
    GroupRuleGuarantee (Ref.takeBackOrderAt) keyCreateRule := by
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
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef, allocStep, Ref.takeBackOrderAt]
    | error k =>
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A nonce allocation is an `alloc`, never a take-back. -/
theorem nonceCreateRule_takeBack :
    GroupRuleGuarantee (Ref.takeBackOrderAt) nonceCreateRule := by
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
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef, allocStep, Ref.takeBackOrderAt]
    | error k =>
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A wrap is a `crypto` or a `wrap`, never a take-back. -/
theorem wrapRule_takeBack : GroupRuleGuarantee (Ref.takeBackOrderAt) wrapRule := by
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
      cases hm : op.mode <;> simp only [wrapStep, hm, Ref.takeBackOrderAt]
    | error k =>
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A measurement is an `access`, never a take-back. -/
theorem measureRule_takeBack :
    GroupRuleGuarantee (Ref.takeBackOrderAt) measureRule := by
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
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef, accessStep, Ref.takeBackOrderAt]
    | error k =>
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- An attestation is a `send`, never a take-back. -/
theorem attestRule_takeBack :
    GroupRuleGuarantee (Ref.takeBackOrderAt) attestRule := by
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
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef, attestStep, Ref.takeBackOrderAt]
    | error k =>
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A high erasure is an `erase`, never a take-back. -/
theorem eraseHighRule_takeBack :
    GroupRuleGuarantee (Ref.takeBackOrderAt) eraseHighRule := by
  intro s t e hr
  rcases eraseHighToRef s e t hr with ⟨op, hspec, hcan, he, htref, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, eraseStep, Ref.takeBackOrderAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

end Gabbro.Core.Base.Impl
