module

public import Core.Sicherheit.Base.Impl.System.Group.AllRulesSystemRun
public import Core.Sicherheit.Base.Impl.System.Discharge.Memory
public import Core.Sicherheit.Base.Impl.System.Erfuellbar
public import Core.Sicherheit.Base.Impl.System.Group.Concurrency.Satisfiable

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

private theorem ansMid_context0 : ansMid.contexts 0 ≠ none := by
  change (Memory.applyRefStep ansStart ansGoodStep).contexts 0 ≠ none
  simp only [Memory.applyRefStep, ansStart, if_pos]

private theorem ansMid_locks_none (l : Nat) : ansMid.shared.locks l = none := by
  change (Memory.applyRefStep ansStart ansGoodStep).shared.locks l = none
  simp only [Memory.applyRefStep, BaseSystem.toRef, Ref.Step.apply, ansStart, Shared.empty]

private theorem arRel_context0 : arRel.contexts 0 ≠ none := by
  change (Group.applyStep arAcq (lockReleaseStep 0 0)).contexts 0 ≠ none
  rw [(Group.applyStep_frame arAcq (lockReleaseStep 0 0)).1]
  change (Group.applyStep ansMid (lockAcquireStep concRank 0 0)).contexts 0 ≠ none
  rw [(Group.applyStep_frame ansMid (lockAcquireStep concRank 0 0)).1]
  exact ansMid_context0

private theorem arRel_context1 : arRel.contexts 1 = none := by
  change (Group.applyStep arAcq (lockReleaseStep 0 0)).contexts 1 = none
  rw [(Group.applyStep_frame arAcq (lockReleaseStep 0 0)).1]
  change (Group.applyStep ansMid (lockAcquireStep concRank 0 0)).contexts 1 = none
  rw [(Group.applyStep_frame ansMid (lockAcquireStep concRank 0 0)).1]
  change (Memory.applyRefStep ansStart ansGoodStep).contexts 1 = none
  simp only [Memory.applyRefStep, ansStart, if_neg (by omega : (1 : Nat) ≠ 0)]

/-- The load rule fires at the combined record. -/
private theorem arLoadRule :
    allRules.rule BName.load ansStart (some (.ref ansGoodStep)) ansMid := by
  change Memory.memLoadRule ansStart (some (.ref ansGoodStep)) ansMid
  simp only [Memory.memLoadRule, Memory.memRule]
  exact ⟨ansGoodStep, Or.inl ⟨ansGuardGood, rfl, rfl⟩⟩

/-- The acquire rule fires at the combined record. -/
private theorem arAcqRule :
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

/-- The release rule fires at the combined record. -/
private theorem arRelRule :
    allRules.rule BName.lockRelease arAcq (some (.ref (lockReleaseStep 0 0))) arRel := by
  change lockReleaseRule arAcq (some (.ref (lockReleaseStep 0 0))) arRel
  refine ⟨0, 0, Or.inl ?_⟩
  unfold lockReleaseSuccess
  refine ⟨?_, rfl, rfl⟩
  unfold lockReleaseOk
  change ∃ r, (Group.applyStep ansMid (lockAcquireStep concRank 0 0)).shared.locks 0 = some (0, r)
  refine ⟨0, ?_⟩
  simp only [Group.applyStep, Ref.Step.apply, Ref.State.charge, ansMid, Memory.applyRefStep,
    BaseSystem.toRef, ansStart, Shared.empty, Ref.upd, if_pos]

/-- The spawn rule fires at the combined record. -/
private theorem arSpawnRule :
    allRules.rule BName.spawn arRel (some (.ref (.spawn 0 1 1))) arSpawn := by
  change spawnRule arRel (some (.ref (.spawn 0 1 1))) arSpawn
  refine ⟨0, 1, c0, Or.inl ?_⟩
  unfold spawnSuccess spawnPre
  refine ⟨⟨arRel_context0, arRel_context1⟩, rfl, rfl⟩

/-- The clock observation fires at the combined record. -/
private theorem arClockRule :
    allRules.rule BName.clockRead arSpawn (some (.ref (.clockRead 0 7))) arSpawn := by
  change Group.clockReadRule arSpawn (some (.ref (.clockRead 0 7))) arSpawn
  exact Or.inl ⟨0, 7, ?_, rfl, rfl⟩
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

private theorem arUsesLoad : SysStepUsesRules allRules arStepLoad :=
  SysStepUsesRules.memStep rfl BName.load ansStart ansMid (some (.ref ansGoodStep)) arLoadRule

private theorem arUsesAcq : SysStepUsesRules allRules arStepAcq :=
  SysStepUsesRules.concStep rfl BName.lockAcquire ansMid arAcq
    (some (.ref (lockAcquireStep concRank 0 0))) arAcqRule

private theorem arUsesRel : SysStepUsesRules allRules arStepRel :=
  SysStepUsesRules.concStep rfl BName.lockRelease arAcq arRel
    (some (.ref (lockReleaseStep 0 0))) arRelRule

private theorem arUsesSpawn : SysStepUsesRules allRules arStepSpawn :=
  SysStepUsesRules.concStep rfl BName.spawn arRel arSpawn
    (some (.ref (.spawn 0 1 1))) arSpawnRule

private theorem arUsesClock : SysStepUsesRules allRules arStepClock :=
  SysStepUsesRules.extStep rfl BName.clockRead arSpawn arSpawn
    (some (.ref (.clockRead 0 7))) arClockRule

/-- The five-step run uses only the combined rule record. -/
def arRun : SysRun ansStart [some (.ref ansGoodStep), some (.ref (lockAcquireStep concRank 0 0)),
    some (.ref (lockReleaseStep 0 0)), some (.ref (.spawn 0 1 1)), some (.ref (.clockRead 0 7))] arSpawn :=
  SysRun.cons arStepLoad (SysRun.cons arStepAcq (SysRun.cons arStepRel
    (SysRun.cons arStepSpawn (SysRun.cons arStepClock (SysRun.nil arSpawn)))))

def arUsesRun : SysRunUsesRules allRules arRun :=
  SysRunUsesRules.cons arStepLoad arUsesLoad arStepAcq
    (SysRunUsesRules.cons arStepAcq arUsesAcq arStepRel
      (SysRunUsesRules.cons arStepRel arUsesRel arStepSpawn
        (SysRunUsesRules.cons arStepSpawn arUsesSpawn arStepClock
          (SysRunUsesRules.cons arStepClock arUsesClock (SysRunUsesRules.nil arSpawn)))))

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
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ansStart]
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
