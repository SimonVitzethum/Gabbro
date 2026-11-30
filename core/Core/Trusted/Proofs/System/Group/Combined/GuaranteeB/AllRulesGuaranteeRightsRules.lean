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
  Rights shrinking over the combined rules: every visible step carries `Ref.rightsOnlyShrinkAt`.
  The only rule emitting a `Ref.Step.protect` is the address-space protection, whose premise is
  exactly the reference rights-shrinking guarantee; every other rule emits a step of a different
  shape or no reference step at all, for which `rightsOnlyShrinkAt` holds trivially. The trace
  consequence turns a system run into a rights-shrinking reference run.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

/-- A spawn emits a `spawn` step, never a rights change. -/
theorem spawnRule_rights : GroupRuleGuarantee (Ref.rightsOnlyShrinkAt) spawnRule := by
  intro s t e hr
  rcases hr with ⟨c, c', cfg', hs | he⟩
  · rcases hs with ⟨_, heq, ht⟩
    rw [heq]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.rightsOnlyShrinkAt]
  · rcases he with ⟨_, heq, ht⟩
    rw [heq]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A join emits a `join` step, never a rights change. -/
theorem joinRule_rights : GroupRuleGuarantee (Ref.rightsOnlyShrinkAt) joinRule := by
  intro s t e hr
  rcases hr with ⟨c, c', hs | he⟩
  · rcases hs with ⟨_, heq, ht⟩
    rw [heq]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.rightsOnlyShrinkAt]
  · rcases he with ⟨_, heq, ht⟩
    rw [heq]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A lock acquisition emits a `lockAcquire` step, never a rights change. -/
theorem lockAcquireRule_rights (rank : Nat → Nat) :
    GroupRuleGuarantee (Ref.rightsOnlyShrinkAt) (lockAcquireRule rank) := by
  intro s t e hr
  rcases lockAcquire rank s e t hr with ⟨c, l, hok, he, htref, hdis, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, lockAcquireStep, Ref.rightsOnlyShrinkAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A lock release emits a `lockRelease` step, never a rights change. -/
theorem lockReleaseRule_rights :
    GroupRuleGuarantee (Ref.rightsOnlyShrinkAt) lockReleaseRule := by
  intro s t e hr
  rcases lockRelease s e t hr with ⟨c, l, hok, he, htref, hdis, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, lockReleaseStep, Ref.rightsOnlyShrinkAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A wait emits no reference step. -/
theorem waitConditionRule_rights (rank : Nat → Nat) :
    GroupRuleGuarantee (Ref.rightsOnlyShrinkAt) (waitConditionRule rank) := by
  intro s t e hr
  rcases hr with ⟨c, l, hs | hs⟩
  · rw [hs.2.1]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
  · rw [hs.2.1]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- An answer arrival or question registration emits `recv` or `ask`, never a rights change. -/
theorem askRule_rights : GroupRuleGuarantee (Ref.rightsOnlyShrinkAt) askRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with hgood | ⟨hnot, he, ht⟩
  · rcases hgood with ⟨_, hcase⟩
    rcases hcase with hA | hB
    · rcases hA with ⟨q, m, _, _, _, _, _, _, he, ht⟩
      rw [he]
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.rightsOnlyShrinkAt]
    · rcases hB with ⟨q, _, _, he, ht⟩
      rw [he]
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.rightsOnlyShrinkAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- Consuming an answer emits `recv`, never a rights change. -/
theorem consumeAnswerRule_rights :
    GroupRuleGuarantee (Ref.rightsOnlyShrinkAt) consumeAnswerRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with ⟨m, hok, he, ht⟩ | ⟨hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, consumeStep, Ref.rightsOnlyShrinkAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- An emit is a `send`, never a rights change. -/
theorem emitRule_rights : GroupRuleGuarantee (Ref.rightsOnlyShrinkAt) emitRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with ⟨m, channel, authBy, hpre, hlabel, he, ht⟩ | ⟨hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.rightsOnlyShrinkAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A release is a `send`, never a rights change. -/
theorem releaseRule_rights : GroupRuleGuarantee (Ref.rightsOnlyShrinkAt) releaseRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with ⟨m, channel, hpre, he, ht⟩ | ⟨hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.rightsOnlyShrinkAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A device read is an `access`, never a rights change. -/
theorem deviceReadRule_rights :
    GroupRuleGuarantee (Ref.rightsOnlyShrinkAt) deviceReadRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with hr | hr | hr
  · rcases hr with ⟨dev, cap, hok, hloc, husable, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.rightsOnlyShrinkAt]
  · rcases hr with ⟨hracy, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
  · rcases hr with ⟨hntrace, hnocap, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A device write is an `access`, never a rights change. -/
theorem deviceWriteRule_rights :
    GroupRuleGuarantee (Ref.rightsOnlyShrinkAt) deviceWriteRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with hr | hr | hr
  · rcases hr with ⟨dev, value, cap, hok, hloc, hwrite, husable, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.rightsOnlyShrinkAt]
  · rcases hr with ⟨hracy, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
  · rcases hr with ⟨hntrace, hnocap, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A fallible device read is an `access` or an error, never a rights change. -/
theorem deviceFallibleReadRule_rights :
    GroupRuleGuarantee (Ref.rightsOnlyShrinkAt) deviceFallibleReadRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with hr | hr | hr | hr
  · rcases hr with ⟨dev, cap, hok, hloc, husable, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.rightsOnlyShrinkAt]
  · rcases hr with ⟨dev, hok, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
  · rcases hr with ⟨hracy, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
  · rcases hr with ⟨hntrace, hnocap, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A phase transition is a `devicePhase` step, never a rights change. -/
theorem deviceTransitionRule_rights :
    GroupRuleGuarantee (Ref.rightsOnlyShrinkAt) deviceTransitionRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with ⟨dev, next, hok, he, ht⟩ | ⟨hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, deviceTransitionStep, Ref.rightsOnlyShrinkAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- Consuming a device answer is an `access`, never a rights change. -/
theorem deviceConsumeRule_rights :
    GroupRuleGuarantee (Ref.rightsOnlyShrinkAt) deviceConsumeRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with hr | hr | hr
  · rcases hr with ⟨dev, m, cap, hok, hloc, husable, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.rightsOnlyShrinkAt]
  · rcases hr with ⟨hhandle, hnotok, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
  · rcases hr with ⟨hnohandle, he, ht⟩
    rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A device lend is a `grant`, never a rights change. -/
theorem deviceLendRule_rights :
    GroupRuleGuarantee (Ref.rightsOnlyShrinkAt) deviceLendRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with ⟨d, cap, hok, he, ht⟩ | ⟨hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.rightsOnlyShrinkAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A device take-back is a `takeBack`, never a rights change. -/
theorem deviceTakeBackRule_rights :
    GroupRuleGuarantee (Ref.rightsOnlyShrinkAt) deviceTakeBackRule := by
  intro s t e hr
  rcases hr with ⟨c, hr⟩
  rcases hr with ⟨d, cap, hok, he, ht⟩ | ⟨hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, deviceTakeBackStep, Ref.rightsOnlyShrinkAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- Part-two cases: every success step below only shrinks rights where it protects. -/
theorem stepCaseGuarantee_rights {α : Type} {ok : BaseSystem → α → Prop} {step : α → Ref.Step}
    {rule : GroupRule} (hc : Group.StepRuleCase ok step rule)
    (hP : ∀ (s : BaseSystem) (p : α), ok s p → Ref.rightsOnlyShrinkAt s.toRef (step p)) :
    GroupRuleGuarantee Ref.rightsOnlyShrinkAt rule := by
  intro s t e hr
  rcases hc s t e hr with ⟨p, hok, htref, he, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
    exact hP s p hok
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
theorem mapRule_rights : GroupRuleGuarantee Ref.rightsOnlyShrinkAt Group.mapRule :=
  stepCaseGuarantee_rights Group.map_case
    (fun _ _ _ => by simp only [Group.mapStep, Ref.rightsOnlyShrinkAt])
theorem unmapRule_rights : GroupRuleGuarantee Ref.rightsOnlyShrinkAt Group.unmapRule :=
  stepCaseGuarantee_rights Group.unmap_case
    (fun _ _ _ => by simp only [Group.unmapStep, Ref.rightsOnlyShrinkAt])
theorem protectRule_rights : GroupRuleGuarantee Ref.rightsOnlyShrinkAt Group.protectRule :=
  stepCaseGuarantee_rights Group.protect_case (fun s p h => Group.protect_rights s p h)
theorem flushRule_rights : GroupRuleGuarantee Ref.rightsOnlyShrinkAt Group.flushRule :=
  stepCaseGuarantee_rights Group.flush_case
    (fun _ _ _ => by simp only [Group.flushStep, Ref.rightsOnlyShrinkAt])
theorem stateDeclRule_rights : GroupRuleGuarantee Ref.rightsOnlyShrinkAt Group.stateDeclRule :=
  stepCaseGuarantee_rights Group.stateDecl_case
    (fun _ _ _ => by simp only [Group.stateDeclStep, Ref.rightsOnlyShrinkAt])
theorem jumpRule_rights : GroupRuleGuarantee Ref.rightsOnlyShrinkAt Group.jumpRule :=
  stepCaseGuarantee_rights Group.jump_case
    (fun _ _ _ => by simp only [Group.jumpStep, Ref.rightsOnlyShrinkAt])
theorem jumpLongRule_rights : GroupRuleGuarantee Ref.rightsOnlyShrinkAt Group.jumpLongRule :=
  stepCaseGuarantee_rights Group.jumpLong_case
    (fun _ _ _ => by simp only [Group.jumpLongStep, Group.jumpStep, Ref.rightsOnlyShrinkAt])
theorem entryDeclRule_rights : GroupRuleGuarantee Ref.rightsOnlyShrinkAt Group.entryDeclRule :=
  stepCaseGuarantee_rights Group.entryDecl_case
    (fun _ _ _ => by simp only [Group.entryDeclStep, Ref.rightsOnlyShrinkAt])
theorem waitInterruptRule_rights : GroupRuleGuarantee Ref.rightsOnlyShrinkAt Group.waitInterruptRule :=
  stepCaseGuarantee_rights Group.waitInterrupt_case
    (fun _ _ _ => by simp only [Group.waitInterruptStep, Ref.rightsOnlyShrinkAt])
theorem stopCoreRule_rights : GroupRuleGuarantee Ref.rightsOnlyShrinkAt Group.stopCoreRule :=
  stepCaseGuarantee_rights Group.stopCore_case
    (fun _ _ _ => by simp only [Group.stopCoreStep, Ref.rightsOnlyShrinkAt])

/-- A persist is a `persist` or a `crash`, never a rights change. -/
theorem persistRule_rights :
    GroupRuleGuarantee (Ref.rightsOnlyShrinkAt) Group.persistRule := by
  intro s t e hr
  rcases Group.persist s e t hr with ⟨p, hok, he, htref, hcrash, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]
    rcases p with ⟨c, via, bs⟩
    cases bs <;> simp only [Group.persistStep, Ref.rightsOnlyShrinkAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A protected read is an `access`, never a rights change. -/
theorem protectedReadRule_rights :
    GroupRuleGuarantee (Ref.rightsOnlyShrinkAt) Group.protectedReadRule := by
  intro s t e hr
  rcases hr with ⟨c, via, loc, authBy, hok, he, ht⟩ | ⟨c, via, loc, authBy, hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.protectedReadStep, Ref.rightsOnlyShrinkAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A successful comparison emits a `ctEq`, never a rights change. -/
theorem redundantCompareRule_rights :
    GroupRuleGuarantee (Ref.rightsOnlyShrinkAt) Group.redundantCompareRule := by
  intro s t e hr
  rcases Group.redundantCompare s e t hr with
    ⟨c, a, b, hok, he, htref, hct, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.redundantCompareStep,
      Ref.rightsOnlyShrinkAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A lane use is a `fence`, never a rights change. -/
theorem laneRule_rights :
    GroupRuleGuarantee (Ref.rightsOnlyShrinkAt) Group.laneRule := by
  intro s t e hr
  rcases Group.lane s e t hr with ⟨c, lane, hok, he, htref, hact, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.laneStep, Ref.rightsOnlyShrinkAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A barrier is a `barrier`, never a rights change. -/
theorem barrierRule_rights :
    GroupRuleGuarantee (Ref.rightsOnlyShrinkAt) Group.barrierRule := by
  intro s t e hr
  rcases Group.barrier s e t hr with ⟨c, group, hok, he, htref, hcomplete, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.barrierStep, Ref.rightsOnlyShrinkAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A special-cell use is a `fence`, never a rights change. -/
theorem specialCellRule_rights :
    GroupRuleGuarantee (Ref.rightsOnlyShrinkAt) Group.specialCellRule := by
  intro s t e hr
  rcases Group.specialCell s e t hr with
    ⟨c, cell, hok, he, htref, hact, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.specialCellStep, Ref.rightsOnlyShrinkAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A clock observation is a `clockRead`, never a rights change. -/
theorem clockReadRule_rights :
    GroupRuleGuarantee (Ref.rightsOnlyShrinkAt) Group.clockReadRule := by
  intro s t e hr
  rcases hr with ⟨c, observed, hok, he, ht⟩ | ⟨c, hnot, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Ref.rightsOnlyShrinkAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- Suspending a system is a `suspend`, never a rights change. -/
theorem suspendSystemRule_rights :
    GroupRuleGuarantee (Ref.rightsOnlyShrinkAt) Group.suspendSystemRule := by
  intro s t e hr
  rcases Group.suspendSystem s e t hr with ⟨c, hctx, he, htref, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.suspendCoreStep, Ref.rightsOnlyShrinkAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- Suspending a core is a `suspend`, never a rights change. -/
theorem suspendCoreRule_rights :
    GroupRuleGuarantee (Ref.rightsOnlyShrinkAt) Group.suspendCoreRule := by
  intro s t e hr
  rcases Group.suspendCore s e t hr with ⟨c, hok, he, htref, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.suspendCoreStep, Ref.rightsOnlyShrinkAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- Resuming is a `resume`, never a rights change. -/
theorem resumeArrivalRule_rights :
    GroupRuleGuarantee (Ref.rightsOnlyShrinkAt) Group.resumeArrivalRule := by
  intro s t e hr
  rcases Group.resumeArrival s e t hr with ⟨c, hok, he, htref, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Group.resumeArrivalStep, Ref.rightsOnlyShrinkAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A key allocation is an `alloc`, never a rights change. -/
theorem keyCreateRule_rights :
    GroupRuleGuarantee (Ref.rightsOnlyShrinkAt) keyCreateRule := by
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
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef, allocStep, Ref.rightsOnlyShrinkAt]
    | error k =>
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A nonce allocation is an `alloc`, never a rights change. -/
theorem nonceCreateRule_rights :
    GroupRuleGuarantee (Ref.rightsOnlyShrinkAt) nonceCreateRule := by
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
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef, allocStep, Ref.rightsOnlyShrinkAt]
    | error k =>
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A wrap is a `crypto` or a `wrap`, never a rights change. -/
theorem wrapRule_rights : GroupRuleGuarantee (Ref.rightsOnlyShrinkAt) wrapRule := by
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
      cases hm : op.mode <;> simp only [wrapStep, hm, Ref.rightsOnlyShrinkAt]
    | error k =>
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A measurement is an `access`, never a rights change. -/
theorem measureRule_rights :
    GroupRuleGuarantee (Ref.rightsOnlyShrinkAt) measureRule := by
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
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef, accessStep, Ref.rightsOnlyShrinkAt]
    | error k =>
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- An attestation is a `send`, never a rights change. -/
theorem attestRule_rights :
    GroupRuleGuarantee (Ref.rightsOnlyShrinkAt) attestRule := by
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
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef, attestStep, Ref.rightsOnlyShrinkAt]
    | error k =>
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

/-- A high erasure is an `erase`, never a rights change. -/
theorem eraseHighRule_rights :
    GroupRuleGuarantee (Ref.rightsOnlyShrinkAt) eraseHighRule := by
  intro s t e hr
  rcases eraseHighToRef s e t hr with ⟨op, hspec, hcan, he, htref, hg⟩ | ⟨k, he, ht⟩
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, eraseStep, Ref.rightsOnlyShrinkAt]
  · rw [he]
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef]

end Gabbro.Core.Base.Impl
