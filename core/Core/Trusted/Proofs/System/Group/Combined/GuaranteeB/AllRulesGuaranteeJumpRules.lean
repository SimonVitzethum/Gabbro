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
  Declared jumps over the combined rules: every visible step carries `Ref.jumpDeclaredAt`. The only
  rules emitting a `Ref.Step.jump` are the short and long jumps, whose premise is exactly the
  reference jump-declaration guarantee; every other rule emits a step of a different shape or no
  reference step at all, for which `jumpDeclaredAt` holds trivially. The trace consequence turns a
  system run into a jump-declared reference run.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

/-- A spawn emits a `spawn` step, never a jump. -/
theorem spawnRule_jump : GroupRuleGuarantee (Ref.jumpDeclaredAt) spawnRule := by
  intro s t e hr
  rcases hr with ⟨c, c', cfg', hs | he⟩
  · rcases hs with ⟨_, heq, ht⟩
    rw [heq]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.jumpDeclaredAt]
  · rcases he with ⟨_, heq, ht⟩
    rw [heq]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A join emits a `join` step, never a jump. -/
theorem joinRule_jump : GroupRuleGuarantee (Ref.jumpDeclaredAt) joinRule := by
  intro s t e hr
  rcases hr with ⟨c, c', hs | he⟩
  · rcases hs with ⟨_, heq, ht⟩
    rw [heq]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.jumpDeclaredAt]
  · rcases he with ⟨_, heq, ht⟩
    rw [heq]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A lock acquisition emits a `lockAcquire` step, never a jump. -/
theorem lockAcquireRule_jump (rank : Nat → Nat) :
    GroupRuleGuarantee (Ref.jumpDeclaredAt) (lockAcquireRule rank) := by
  intro s t e hr
  rcases lockAcquire rank s e t hr with ⟨c, l, hok, he, htref, hdis, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, lockAcquireStep, Ref.jumpDeclaredAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A lock release emits a `lockRelease` step, never a jump. -/
theorem lockReleaseRule_jump :
    GroupRuleGuarantee (Ref.jumpDeclaredAt) lockReleaseRule := by
  intro s t e hr
  rcases lockRelease s e t hr with ⟨c, l, hok, he, htref, hdis, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, lockReleaseStep, Ref.jumpDeclaredAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A wait emits no reference step. -/
theorem waitConditionRule_jump (rank : Nat → Nat) :
    GroupRuleGuarantee (Ref.jumpDeclaredAt) (waitConditionRule rank) := by
  intro s t e hr
  rcases hr with ⟨c, l, hs | hs⟩
  · rw [hs.2.1]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
  · rw [hs.2.1]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- An answer arrival or question registration emits `recv` or `ask`, never a jump. -/
theorem askRule_jump : GroupRuleGuarantee (Ref.jumpDeclaredAt) askRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with hgood | ⟨hnot, he, ht⟩
  · rcases hgood with ⟨_, hcase⟩
    rcases hcase with hA | hB
    · rcases hA with ⟨q, m, _, _, _, _, _, _, he, ht⟩
      rw [he]
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.jumpDeclaredAt]
    · rcases hB with ⟨q, _, _, he, ht⟩
      rw [he]
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.jumpDeclaredAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- Consuming an answer emits `recv`, never a jump. -/
theorem consumeAnswerRule_jump :
    GroupRuleGuarantee (Ref.jumpDeclaredAt) consumeAnswerRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with ⟨m, hok, he, ht⟩ | ⟨hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, consumeStep, Ref.jumpDeclaredAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- An emit is a `send`, never a jump. -/
theorem emitRule_jump : GroupRuleGuarantee (Ref.jumpDeclaredAt) emitRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with ⟨m, channel, authBy, hpre, hlabel, he, ht⟩ | ⟨hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.jumpDeclaredAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A release is a `send`, never a jump. -/
theorem releaseRule_jump : GroupRuleGuarantee (Ref.jumpDeclaredAt) releaseRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with ⟨m, channel, hpre, he, ht⟩ | ⟨hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.jumpDeclaredAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A device read is an `access`, never a jump. -/
theorem deviceReadRule_jump :
    GroupRuleGuarantee (Ref.jumpDeclaredAt) deviceReadRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with hr | hr | hr
  · rcases hr with ⟨dev, cap, hok, hloc, husable, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.jumpDeclaredAt]
  · rcases hr with ⟨hracy, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
  · rcases hr with ⟨hntrace, hnocap, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A device write is an `access`, never a jump. -/
theorem deviceWriteRule_jump :
    GroupRuleGuarantee (Ref.jumpDeclaredAt) deviceWriteRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with hr | hr | hr
  · rcases hr with ⟨dev, value, cap, hok, hloc, hwrite, husable, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.jumpDeclaredAt]
  · rcases hr with ⟨hracy, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
  · rcases hr with ⟨hntrace, hnocap, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A fallible device read is an `access` or an error, never a jump. -/
theorem deviceFallibleReadRule_jump :
    GroupRuleGuarantee (Ref.jumpDeclaredAt) deviceFallibleReadRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with hr | hr | hr | hr
  · rcases hr with ⟨dev, cap, hok, hloc, husable, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.jumpDeclaredAt]
  · rcases hr with ⟨dev, hok, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
  · rcases hr with ⟨hracy, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
  · rcases hr with ⟨hntrace, hnocap, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A phase transition is a `devicePhase` step, never a jump. -/
theorem deviceTransitionRule_jump :
    GroupRuleGuarantee (Ref.jumpDeclaredAt) deviceTransitionRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with ⟨dev, next, hok, he, ht⟩ | ⟨hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, deviceTransitionStep, Ref.jumpDeclaredAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- Consuming a device answer is an `access`, never a jump. -/
theorem deviceConsumeRule_jump :
    GroupRuleGuarantee (Ref.jumpDeclaredAt) deviceConsumeRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with hr | hr | hr
  · rcases hr with ⟨dev, m, cap, hok, hloc, husable, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.jumpDeclaredAt]
  · rcases hr with ⟨hhandle, hnotok, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
  · rcases hr with ⟨hnohandle, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A device lend is a `grant`, never a jump. -/
theorem deviceLendRule_jump :
    GroupRuleGuarantee (Ref.jumpDeclaredAt) deviceLendRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with ⟨d, cap, hok, he, ht⟩ | ⟨hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.jumpDeclaredAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A device take-back is a `takeBack`, never a jump. -/
theorem deviceTakeBackRule_jump :
    GroupRuleGuarantee (Ref.jumpDeclaredAt) deviceTakeBackRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with ⟨d, cap, hok, he, ht⟩ | ⟨hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, deviceTakeBackStep, Ref.jumpDeclaredAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- Part-two cases: every success step below jumps only where it declares. -/
theorem stepCaseGuarantee_jump {α : Type} {ok : BaseSystem → α → Prop} {step : α → Ref.Step}
    {rule : GroupRule} (hc : Group.StepRuleCase ok step rule)
    (hP : ∀ (s : BaseSystem) (p : α), ok s p → Ref.jumpDeclaredAt s.toRef (step p)) :
    GroupRuleGuarantee Ref.jumpDeclaredAt rule := by
  intro s t e hr
  rcases hc s t e hr with ⟨p, hok, htref, he, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
    exact hP s p hok
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
theorem mapRule_jump : GroupRuleGuarantee Ref.jumpDeclaredAt Group.mapRule :=
  stepCaseGuarantee_jump Group.map_case
    (fun _ _ _ => by simp only [Group.mapStep, Ref.jumpDeclaredAt])
theorem unmapRule_jump : GroupRuleGuarantee Ref.jumpDeclaredAt Group.unmapRule :=
  stepCaseGuarantee_jump Group.unmap_case
    (fun _ _ _ => by simp only [Group.unmapStep, Ref.jumpDeclaredAt])
theorem protectRule_jump : GroupRuleGuarantee Ref.jumpDeclaredAt Group.protectRule :=
  stepCaseGuarantee_jump Group.protect_case
    (fun _ _ _ => by simp only [Group.protectStep, Ref.jumpDeclaredAt])
theorem flushRule_jump : GroupRuleGuarantee Ref.jumpDeclaredAt Group.flushRule :=
  stepCaseGuarantee_jump Group.flush_case
    (fun _ _ _ => by simp only [Group.flushStep, Ref.jumpDeclaredAt])
theorem stateDeclRule_jump : GroupRuleGuarantee Ref.jumpDeclaredAt Group.stateDeclRule :=
  stepCaseGuarantee_jump Group.stateDecl_case
    (fun _ _ _ => by simp only [Group.stateDeclStep, Ref.jumpDeclaredAt])
theorem jumpRule_jump : GroupRuleGuarantee Ref.jumpDeclaredAt Group.jumpRule :=
  stepCaseGuarantee_jump Group.jump_case (fun s p h => Group.jump_declared s p h)
theorem jumpLongRule_jump : GroupRuleGuarantee Ref.jumpDeclaredAt Group.jumpLongRule :=
  stepCaseGuarantee_jump Group.jumpLong_case (fun s p h => Group.jump_declared s p h)
theorem entryDeclRule_jump : GroupRuleGuarantee Ref.jumpDeclaredAt Group.entryDeclRule :=
  stepCaseGuarantee_jump Group.entryDecl_case
    (fun _ _ _ => by simp only [Group.entryDeclStep, Ref.jumpDeclaredAt])
theorem waitInterruptRule_jump : GroupRuleGuarantee Ref.jumpDeclaredAt Group.waitInterruptRule :=
  stepCaseGuarantee_jump Group.waitInterrupt_case
    (fun _ _ _ => by simp only [Group.waitInterruptStep, Ref.jumpDeclaredAt])
theorem stopCoreRule_jump : GroupRuleGuarantee Ref.jumpDeclaredAt Group.stopCoreRule :=
  stepCaseGuarantee_jump Group.stopCore_case
    (fun _ _ _ => by simp only [Group.stopCoreStep, Ref.jumpDeclaredAt])

/-- A persist is a `persist` or a `crash`, never a jump. -/
theorem persistRule_jump :
    GroupRuleGuarantee (Ref.jumpDeclaredAt) Group.persistRule := by
  intro s t e hr
  rcases Group.persist s e t hr with ⟨p, hok, he, htref, hcrash, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
    rcases p with ⟨c, via, bs⟩
    cases bs <;> simp only [Group.persistStep, Ref.jumpDeclaredAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A protected read is an `access`, never a jump. -/
theorem protectedReadRule_jump :
    GroupRuleGuarantee (Ref.jumpDeclaredAt) Group.protectedReadRule := by
  intro s t e hr
  rcases hr with ⟨c, via, loc, authBy, hok, he, ht⟩ | ⟨c, via, loc, authBy, hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.protectedReadStep, Ref.jumpDeclaredAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A successful comparison emits a `ctEq`, never a jump. -/
theorem redundantCompareRule_jump :
    GroupRuleGuarantee (Ref.jumpDeclaredAt) Group.redundantCompareRule := by
  intro s t e hr
  rcases Group.redundantCompare s e t hr with
    ⟨c, a, b, hok, he, htref, hct, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.redundantCompareStep,
      Ref.jumpDeclaredAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A lane use is a `fence`, never a jump. -/
theorem laneRule_jump :
    GroupRuleGuarantee (Ref.jumpDeclaredAt) Group.laneRule := by
  intro s t e hr
  rcases Group.lane s e t hr with ⟨c, lane, hok, he, htref, hact, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.laneStep, Ref.jumpDeclaredAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A barrier is a `barrier`, never a jump. -/
theorem barrierRule_jump :
    GroupRuleGuarantee (Ref.jumpDeclaredAt) Group.barrierRule := by
  intro s t e hr
  rcases Group.barrier s e t hr with ⟨c, group, hok, he, htref, hcomplete, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.barrierStep, Ref.jumpDeclaredAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A special-cell use is a `fence`, never a jump. -/
theorem specialCellRule_jump :
    GroupRuleGuarantee (Ref.jumpDeclaredAt) Group.specialCellRule := by
  intro s t e hr
  rcases Group.specialCell s e t hr with
    ⟨c, cell, hok, he, htref, hact, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.specialCellStep, Ref.jumpDeclaredAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A clock observation is a `clockRead`, never a jump. -/
theorem clockReadRule_jump :
    GroupRuleGuarantee (Ref.jumpDeclaredAt) Group.clockReadRule := by
  intro s t e hr
  rcases hr with ⟨c, observed, hok, he, ht⟩ | ⟨c, hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.jumpDeclaredAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- Suspending a system is a `suspend`, never a jump. -/
theorem suspendSystemRule_jump :
    GroupRuleGuarantee (Ref.jumpDeclaredAt) Group.suspendSystemRule := by
  intro s t e hr
  rcases Group.suspendSystem s e t hr with ⟨c, hctx, he, htref, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.suspendCoreStep, Ref.jumpDeclaredAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- Suspending a core is a `suspend`, never a jump. -/
theorem suspendCoreRule_jump :
    GroupRuleGuarantee (Ref.jumpDeclaredAt) Group.suspendCoreRule := by
  intro s t e hr
  rcases Group.suspendCore s e t hr with ⟨c, hok, he, htref, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.suspendCoreStep, Ref.jumpDeclaredAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- Resuming is a `resume`, never a jump. -/
theorem resumeArrivalRule_jump :
    GroupRuleGuarantee (Ref.jumpDeclaredAt) Group.resumeArrivalRule := by
  intro s t e hr
  rcases Group.resumeArrival s e t hr with ⟨c, hok, he, htref, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.resumeArrivalStep, Ref.jumpDeclaredAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A key allocation is an `alloc`, never a jump. -/
theorem keyCreateRule_jump :
    GroupRuleGuarantee (Ref.jumpDeclaredAt) keyCreateRule := by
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
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef, allocStep, Ref.jumpDeclaredAt]
    | error k =>
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A nonce allocation is an `alloc`, never a jump. -/
theorem nonceCreateRule_jump :
    GroupRuleGuarantee (Ref.jumpDeclaredAt) nonceCreateRule := by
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
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef, allocStep, Ref.jumpDeclaredAt]
    | error k =>
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A wrap is a `crypto` or a `wrap`, never a jump. -/
theorem wrapRule_jump : GroupRuleGuarantee (Ref.jumpDeclaredAt) wrapRule := by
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
      cases hm : op.mode <;> simp only [wrapStep, hm, Ref.jumpDeclaredAt]
    | error k =>
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A measurement is an `access`, never a jump. -/
theorem measureRule_jump :
    GroupRuleGuarantee (Ref.jumpDeclaredAt) measureRule := by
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
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef, accessStep, Ref.jumpDeclaredAt]
    | error k =>
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- An attestation is a `send`, never a jump. -/
theorem attestRule_jump :
    GroupRuleGuarantee (Ref.jumpDeclaredAt) attestRule := by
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
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef, attestStep, Ref.jumpDeclaredAt]
    | error k =>
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A high erasure is an `erase`, never a jump. -/
theorem eraseHighRule_jump :
    GroupRuleGuarantee (Ref.jumpDeclaredAt) eraseHighRule := by
  intro s t e hr
  rcases eraseHighToRef s e t hr with ⟨op, hspec, hcan, he, htref, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, eraseStep, Ref.jumpDeclaredAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

end Gabbro.Core.Base.Impl
