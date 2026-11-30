module

public import Core.Trusted.Proofs.System.Group.Combined.AllRulesSystemRun
public import Core.Trusted.Proofs.System.Discharge.Memory
public import Core.Trusted.Proofs.System.Erfuellbar
public import Core.Trusted.Proofs.System.Group.Concurrency.Satisfiable

/-
  Joint satisfiability of the combined-rule premises on one real run. The start state already used
  for the answer-supported memory access is extended by five group steps: a newest-answer load, a
  lock acquire, a lock release, a spawn and a clock observation. Five distinct group fields fire,
  including an answer-backed access and a complete acquire/release pair. No compiler witness and no
  kernel evaluation of a source text is used.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ref

/-- The states of the witness run. -/
def arAcq : BaseSystem := Group.applyStep ansMid (lockAcquireStep concRank 0 0)
def arRel : BaseSystem := Group.applyStep arAcq (lockReleaseStep 0 0)
def arSpawn : BaseSystem := spawnSucc arRel 0 1 c0

theorem ansMid_context0 : ansMid.contexts 0 ≠ none := by
  unfold ansMid Memory.applyRefStep ansGoodStep
  simp only [ansStart, if_pos]
  exact Option.some_ne_none c0

theorem ansMid_locks_none (l : Nat) : ansMid.shared.locks l = none := by
  unfold ansMid Memory.applyRefStep ansGoodStep
  rfl

theorem arRel_context0 : arRel.contexts 0 ≠ none := by
  change (Group.applyStep arAcq (lockReleaseStep 0 0)).contexts 0 ≠ none
  rw [(Group.applyStep_frame arAcq (lockReleaseStep 0 0)).1]
  change (Group.applyStep ansMid (lockAcquireStep concRank 0 0)).contexts 0 ≠ none
  rw [(Group.applyStep_frame ansMid (lockAcquireStep concRank 0 0)).1]
  exact ansMid_context0

theorem arRel_context1 : arRel.contexts 1 = none := by
  change (Group.applyStep arAcq (lockReleaseStep 0 0)).contexts 1 = none
  rw [(Group.applyStep_frame arAcq (lockReleaseStep 0 0)).1]
  change (Group.applyStep ansMid (lockAcquireStep concRank 0 0)).contexts 1 = none
  rw [(Group.applyStep_frame ansMid (lockAcquireStep concRank 0 0)).1]
  change (Memory.applyRefStep ansStart ansGoodStep).contexts 1 = none
  simp only [Memory.applyRefStep, ansStart, if_neg (by omega : (1 : Nat) ≠ 0)]

/-- The load rule fires at the combined record. -/
theorem arLoadRule :
    allRules.rule BName.load ansStart (some (.ref ansGoodStep)) ansMid := by
  change Memory.memLoadRule ansStart (some (.ref ansGoodStep)) ansMid
  simp only [Memory.memLoadRule, Memory.memRule]
  exact ⟨ansGoodStep, Or.inl ⟨ansGuardGood, rfl, rfl⟩⟩

/-- The acquire rule fires at the combined record. -/
theorem arAcqRule :
    allRules.rule BName.lockAcquire ansMid (some (.ref (lockAcquireStep concRank 0 0))) arAcq := by
  change lockAcquireRule concRank ansMid (some (.ref (lockAcquireStep concRank 0 0))) arAcq
  refine ⟨0, 0, Or.inl ?_⟩
  unfold lockAcquireSuccess lockAcquireOk
  refine ⟨?_, rfl, rfl⟩
  refine ⟨ansMid_context0, ?_, ?_⟩
  · intro l' r' h
    rw [ansMid_locks_none] at h
    cases h
  · rw [ansMid_locks_none]
    trivial

/-- The release rule fires at the combined record. -/
theorem arRelRule :
    allRules.rule BName.lockRelease arAcq (some (.ref (lockReleaseStep 0 0))) arRel := by
  change lockReleaseRule arAcq (some (.ref (lockReleaseStep 0 0))) arRel
  refine ⟨0, 0, Or.inl ?_⟩
  unfold lockReleaseSuccess
  refine ⟨?_, rfl, rfl⟩
  unfold lockReleaseOk
  change ∃ r, arAcq.shared.locks 0 = some (0, r)
  refine ⟨0, ?_⟩
  unfold arAcq Group.applyStep
  simp only [BaseSystem.toRef, Ref.Step.apply, lockAcquireStep, concRank,
    ansMid_locks_none, Ref.upd, if_pos]

/-- The spawn rule fires at the combined record. -/
theorem arSpawnRule :
    allRules.rule BName.spawn arRel (some (.ref (.spawn 0 1 1))) arSpawn := by
  change spawnRule arRel (some (.ref (.spawn 0 1 1))) arSpawn
  refine ⟨0, 1, c0, Or.inl ?_⟩
  unfold spawnSuccess spawnPre
  refine ⟨⟨arRel_context0, arRel_context1⟩, rfl, rfl⟩

/-- The clock observation fires at the combined record. -/
theorem arClockRule :
    allRules.rule BName.clockRead arSpawn (some (.ref (.clockRead 0 7))) arSpawn := by
  change Group.clockReadRule arSpawn (some (.ref (.clockRead 0 7))) arSpawn
  refine Or.inl ⟨0, 7, ?_, rfl, rfl⟩
  change arSpawn.contexts 0 ≠ none
  simp only [arSpawn, spawnSucc, Ref.upd, if_pos]
  exact Option.some_ne_none c0

/-- The five system steps. -/
def arStepLoad : SysStep ansStart (some (.ref ansGoodStep)) ansMid :=
  SysStep.memStep allRules BName.load ansStart ansMid (some (.ref ansGoodStep)) arLoadRule

def arStepAcq : SysStep ansMid (some (.ref (lockAcquireStep concRank 0 0))) arAcq :=
  SysStep.concStep allRules BName.lockAcquire ansMid arAcq
    (some (.ref (lockAcquireStep concRank 0 0))) arAcqRule

def arStepRel : SysStep arAcq (some (.ref (lockReleaseStep 0 0))) arRel :=
  SysStep.concStep allRules BName.lockRelease arAcq arRel
    (some (.ref (lockReleaseStep 0 0))) arRelRule

def arStepSpawn : SysStep arRel (some (.ref (.spawn 0 1 1))) arSpawn :=
  SysStep.concStep allRules BName.spawn arRel arSpawn
    (some (.ref (.spawn 0 1 1))) arSpawnRule

def arStepClock : SysStep arSpawn (some (.ref (.clockRead 0 7))) arSpawn :=
  SysStep.extStep allRules BName.clockRead arSpawn arSpawn
    (some (.ref (.clockRead 0 7))) arClockRule

/-- Every witness state runs context zero: the status is never touched by these steps. -/
theorem ansStart_toRef_status0 : ansStart.toRef.status 0 = .running := rfl

/-- The access successor still runs context zero. -/
theorem ansMid_toRef_status0 : ansMid.toRef.status 0 = .running := rfl

/-- The acquire successor still runs context zero. -/
theorem arAcq_toRef_status0 : arAcq.toRef.status 0 = .running := rfl

/-- The release successor still runs context zero. -/
theorem arRel_toRef_status0 : arRel.toRef.status 0 = .running := rfl

/-- The spawn successor still runs context zero. -/
theorem arSpawn_toRef_status0 : arSpawn.toRef.status 0 = .running := rfl

/-- The scheduler gate holds for the load step. -/
theorem arGateLoad : ActiveGate ansStart (some (.ref ansGoodStep)) := by
  intro r hr
  simp only [BaseEvent.toRefOpt, BaseEvent.toRef] at hr
  cases hr
  simp only [Ref.activeOnlyAt, Ref.Step.ctx, ansGoodStep, ansStart_toRef_status0]

/-- The scheduler gate holds for the acquire step. -/
theorem arGateAcq : ActiveGate ansMid (some (.ref (lockAcquireStep concRank 0 0))) := by
  intro r hr
  simp only [BaseEvent.toRefOpt, BaseEvent.toRef] at hr
  cases hr
  simp only [Ref.activeOnlyAt, Ref.Step.ctx, lockAcquireStep, ansMid_toRef_status0]

/-- The scheduler gate holds for the release step. -/
theorem arGateRel : ActiveGate arAcq (some (.ref (lockReleaseStep 0 0))) := by
  intro r hr
  simp only [BaseEvent.toRefOpt, BaseEvent.toRef] at hr
  cases hr
  simp only [Ref.activeOnlyAt, Ref.Step.ctx, lockReleaseStep, arAcq_toRef_status0]

/-- The scheduler gate holds for the spawn step. -/
theorem arGateSpawn : ActiveGate arRel (some (.ref (.spawn 0 1 1))) := by
  intro r hr
  simp only [BaseEvent.toRefOpt, BaseEvent.toRef] at hr
  cases hr
  simp only [Ref.activeOnlyAt, Ref.Step.ctx, arRel_toRef_status0]

/-- The scheduler gate holds for the clock observation. -/
theorem arGateClock : ActiveGate arSpawn (some (.ref (.clockRead 0 7))) := by
  intro r hr
  simp only [BaseEvent.toRefOpt, BaseEvent.toRef] at hr
  cases hr
  simp only [Ref.activeOnlyAt, Ref.Step.ctx, arSpawn_toRef_status0]

theorem arUsesLoad : SysStepUsesRules allRules arStepLoad :=
  SysStepUsesRules.memStep rfl BName.load ansStart ansMid (some (.ref ansGoodStep)) arLoadRule
    arGateLoad

theorem arUsesAcq : SysStepUsesRules allRules arStepAcq :=
  SysStepUsesRules.concStep rfl BName.lockAcquire ansMid arAcq
    (some (.ref (lockAcquireStep concRank 0 0))) arAcqRule arGateAcq

theorem arUsesRel : SysStepUsesRules allRules arStepRel :=
  SysStepUsesRules.concStep rfl BName.lockRelease arAcq arRel
    (some (.ref (lockReleaseStep 0 0))) arRelRule arGateRel

theorem arUsesSpawn : SysStepUsesRules allRules arStepSpawn :=
  SysStepUsesRules.concStep rfl BName.spawn arRel arSpawn
    (some (.ref (.spawn 0 1 1))) arSpawnRule arGateSpawn

theorem arUsesClock : SysStepUsesRules allRules arStepClock :=
  SysStepUsesRules.extStep rfl BName.clockRead arSpawn arSpawn
    (some (.ref (.clockRead 0 7))) arClockRule arGateClock

/-- The five-step run uses only the combined rule record. -/
def arRun : SysRun ansStart [some (.ref ansGoodStep), some (.ref (lockAcquireStep concRank 0 0)),
    some (.ref (lockReleaseStep 0 0)), some (.ref (.spawn 0 1 1)), some (.ref (.clockRead 0 7))] arSpawn :=
  SysRun.cons arStepLoad (SysRun.cons arStepAcq (SysRun.cons arStepRel
    (SysRun.cons arStepSpawn (SysRun.cons arStepClock (SysRun.nil arSpawn)))))

def arUsesRun : SysRunUsesRules allRules arRun := by
  unfold arRun
  exact SysRunUsesRules.cons arStepLoad arUsesLoad
    (SysRun.cons arStepAcq (SysRun.cons arStepRel
      (SysRun.cons arStepSpawn (SysRun.cons arStepClock (SysRun.nil arSpawn)))))
    (SysRunUsesRules.cons arStepAcq arUsesAcq
      (SysRun.cons arStepRel (SysRun.cons arStepSpawn
        (SysRun.cons arStepClock (SysRun.nil arSpawn))))
      (SysRunUsesRules.cons arStepRel arUsesRel
        (SysRun.cons arStepSpawn (SysRun.cons arStepClock (SysRun.nil arSpawn)))
        (SysRunUsesRules.cons arStepSpawn arUsesSpawn
          (SysRun.cons arStepClock (SysRun.nil arSpawn))
          (SysRunUsesRules.cons arStepClock arUsesClock (SysRun.nil arSpawn)
            (SysRunUsesRules.nil arSpawn)))))

/-- The combined premises hold jointly with the real run: refinement, the six step properties,
    five distinct group fields, an answer-supported access and a complete lock acquisition and
    release. -/
def AllRulesErfuellbarAussage : Prop :=
  ∃ (s t : BaseSystem) (es : SysEvents) (hrun : SysRun s es t),
    s.contexts 0 ≠ none ∧ s.contexts 1 = none ∧
    GroupRulesRefinesAussage allRules ∧
    (GroupRulesGuarantee Ref.memorySafeAt allRules ∧
      GroupRulesGuarantee Ref.toctouFreeAt allRules ∧
      GroupRulesGuarantee Ref.leakFreeAt allRules ∧
      GroupRulesGuarantee Ref.noDownFlowAt allRules ∧
      GroupRulesGuarantee Ref.confinementAt allRules ∧
      GroupRulesGuarantee Ref.erasureAt allRules) ∧
    SysRunUsesRules allRules hrun ∧
    GroupStepFires allRules BName.load s ansMid (some (.ref ansGoodStep)) ∧
    GroupStepFires allRules BName.lockAcquire ansMid arAcq
      (some (.ref (lockAcquireStep concRank 0 0))) ∧
    GroupStepFires allRules BName.lockRelease arAcq arRel
      (some (.ref (lockReleaseStep 0 0))) ∧
    GroupStepFires allRules BName.spawn arRel arSpawn (some (.ref (.spawn 0 1 1))) ∧
    GroupStepFires allRules BName.clockRead arSpawn arSpawn (some (.ref (.clockRead 0 7))) ∧
    BName.load ≠ BName.lockAcquire ∧ BName.load ≠ BName.lockRelease ∧
    BName.load ≠ BName.spawn ∧ BName.load ≠ BName.clockRead ∧
    BName.lockAcquire ≠ BName.lockRelease ∧ BName.lockAcquire ≠ BName.spawn ∧
    BName.lockAcquire ≠ BName.clockRead ∧ BName.lockRelease ≠ BName.spawn ∧
    BName.lockRelease ≠ BName.clockRead ∧ BName.spawn ≠ BName.clockRead

theorem allRules_erfuellbar : AllRulesErfuellbarAussage := by
  refine ⟨ansStart, arSpawn, [some (.ref ansGoodStep), some (.ref (lockAcquireStep concRank 0 0)),
    some (.ref (lockReleaseStep 0 0)), some (.ref (.spawn 0 1 1)), some (.ref (.clockRead 0 7))],
    arRun, ?_, ?_, allRules_refines, ?_, arUsesRun, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ansStart]
    exact Option.some_ne_none c0
  · simp only [ansStart, if_neg (by omega : (1 : Nat) ≠ 0)]
  · exact ⟨allRules_guarantee_memorySafe, allRules_guarantee_toctouFree,
      allRules_guarantee_leakFree, allRules_guarantee_noDownFlow,
      allRules_guarantee_confinement, allRules_guarantee_erasure⟩
  · exact ⟨arStepLoad, arUsesLoad, arLoadRule⟩
  · exact ⟨arStepAcq, arUsesAcq, arAcqRule⟩
  · exact ⟨arStepRel, arUsesRel, arRelRule⟩
  · exact ⟨arStepSpawn, arUsesSpawn, arSpawnRule⟩
  · exact ⟨arStepClock, arUsesClock, arClockRule⟩
  all_goals intro h; cases h

end Gabbro.Core.Base.Impl
