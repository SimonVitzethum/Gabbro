module

public import Core.Sicherheit.Base.Impl.Satisfiable
public import Core.Sicherheit.Base.Impl.System.Group.Concurrency.Rules

/-
  Joint satisfiability of the concurrency premises without a witness run of a compiler: one context
  acquires a free lock, releases it, and spawns a second context with its own domain. The three
  steps use real rules of the group; both contexts are live at the end.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

/-- The declared rank order of the witness: a lock's rank is its number. -/
def concRank : Nat → Nat := fun l => l

/-- The group rules with every concurrency field filled and every other field left empty. -/
def concRules : GroupRules := concurrencyRules concRank GroupRules.empty

/-- Start: context 0 is live, context 1 is free, no lock is held. -/
def concStart : BaseSystem :=
  { contexts := fun c => if c = 0 then some c0 else none
    domain := fun c => c
    status := fun _ => .running
    shared := Shared.empty (fun c => c) }

/-- The event of the acquire step of the witness. -/
def concAcqEvent : Option BaseEvent := some (.ref (lockAcquireStep concRank 0 0))

/-- The event of the release step of the witness. -/
def concRelEvent : Option BaseEvent := some (.ref (lockReleaseStep 0 0))

/-- After context 0 acquires the free lock 0. -/
def concAcq0 : BaseSystem := Group.applyStep concStart (lockAcquireStep concRank 0 0)

/-- After context 0 releases lock 0. -/
def concRel0 : BaseSystem := Group.applyStep concAcq0 (lockReleaseStep 0 0)

/-- After context 0 spawns context 1 into its own domain. -/
def concFinal : BaseSystem := spawnSucc concRel0 0 1 c0

theorem concStepAcquire0 : SysStep concStart concAcqEvent concAcq0 := by
  apply SysStep.concStep concRules .lockAcquire
  simp only [concRules, concurrencyRules_lockAcquire, lockAcquireRule]
  refine ⟨0, 0, Or.inl ?_⟩
  unfold lockAcquireSuccess
  refine ⟨?_, rfl, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · change (if (0 : Nat) = 0 then some c0 else none) ≠ none
    rw [if_pos rfl]
    exact Option.some_ne_none c0
  · intro l' r' h
    simp only [concStart, Shared.empty] at h
    cases h
  · simp only [concStart, Shared.empty]

theorem concStepRelease0 : SysStep concAcq0 concRelEvent concRel0 := by
  apply SysStep.concStep concRules .lockRelease
  simp only [concRules, concurrencyRules_lockRelease, lockReleaseRule]
  refine ⟨0, 0, Or.inl ?_⟩
  unfold lockReleaseSuccess
  refine ⟨?_, rfl, rfl⟩
  change ∃ r, concAcq0.shared.locks 0 = some (0, r)
  refine ⟨0, ?_⟩
  simp only [concAcq0, Group.applyStep, concStart, Shared.empty, BaseSystem.toRef,
    Ref.Step.apply, lockAcquireStep, concRank, Ref.upd, if_pos]

/-- The two lock steps leave the context map unchanged. -/
theorem concRel0_contexts : concRel0.contexts = concStart.contexts := by
  unfold concRel0 concAcq0
  rw [(Group.applyStep_frame (Group.applyStep concStart (lockAcquireStep concRank 0 0))
      (lockReleaseStep 0 0)).1,
    (Group.applyStep_frame concStart (lockAcquireStep concRank 0 0)).1]

theorem concStepSpawn1 : SysStep concRel0 (some (.ref (.spawn 0 1 1))) concFinal := by
  apply SysStep.concStep concRules .spawn
  simp only [concRules, concurrencyRules_spawn, spawnRule]
  refine ⟨0, 1, c0, Or.inl ?_⟩
  unfold spawnSuccess spawnPre
  constructor
  · constructor
    · intro h
      rw [concRel0_contexts] at h
      simp only [concStart, if_pos] at h
      cases h
    · rw [concRel0_contexts]
      simp only [concStart, if_pos, if_neg (by omega : (1 : Nat) ≠ 0)]
  · constructor <;> rfl

/-- A non-empty run of three real concurrency steps over two live contexts. -/
def ConcurrencySatisfiableAussage : Prop :=
  ∃ (s : BaseSystem),
    s.contexts 0 ≠ none ∧ s.contexts 1 = none ∧
    SysStep s concAcqEvent concAcq0 ∧
    SysStep concAcq0 concRelEvent concRel0 ∧
    SysStep concRel0 (some (.ref (.spawn 0 1 1))) concFinal ∧
    concFinal.contexts 0 ≠ none ∧ concFinal.contexts 1 ≠ none ∧
    SysRun s [concAcqEvent, concRelEvent, some (.ref (.spawn 0 1 1))] concFinal

theorem concurrency_satisfiable : ConcurrencySatisfiableAussage := by
  refine ⟨concStart, ?_, ?_, concStepAcquire0, concStepRelease0, concStepSpawn1, ?_, ?_, ?_⟩
  · intro h
    simp only [concStart, if_pos] at h
    cases h
  · simp only [concStart, if_pos, if_neg (by omega : (1 : Nat) ≠ 0)]
  · intro h
    simp only [concFinal, spawnSucc, Ref.upd, if_pos, if_neg] at h
    rw [concRel0_contexts] at h
    simp only [concStart, if_pos] at h
    cases h
  · simp only [concFinal, spawnSucc, Ref.upd, if_pos]
    exact Option.some_ne_none c0
  · exact SysRun.cons concStepAcquire0
      (SysRun.cons concStepRelease0
        (SysRun.cons concStepSpawn1 (SysRun.nil concFinal)))

end Gabbro.Core.Base.Impl
