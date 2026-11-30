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

/-- After context 0 acquires the free lock 0. -/
def concAcq0 : BaseSystem :=
  { concStart with shared := acquireFreeShared concStart.shared 0 0 }

/-- After context 0 releases lock 0. -/
def concRel0 : BaseSystem :=
  { concAcq0 with shared := releaseShared concAcq0.shared 0 }

/-- After context 0 spawns context 1 into its own domain. -/
def concFinal : BaseSystem := spawnSucc concRel0 0 1 c0

theorem concStepAcquire0 : SysStep concStart none concAcq0 := by
  apply SysStep.concStep concRules .lockAcquire
  simp only [concRules, concurrencyRules_lockAcquire, lockAcquireRule]
  refine ⟨0, 0, Or.inl ?_⟩
  unfold lockAcquireSuccess acquirePre heldBelow
  constructor
  · constructor
    · intro h
      simp only [concStart, if_pos] at h
      cases h
    · constructor
      · intro h hh
        simp only [concStart, Shared.empty] at hh
        cases hh
      · left
        rfl
  · constructor
    · rfl
    · left
      constructor <;> rfl

theorem concStepRelease0 : SysStep concAcq0 none concRel0 := by
  apply SysStep.concStep concRules .lockRelease
  simp only [concRules, concurrencyRules_lockRelease, lockReleaseRule]
  refine ⟨0, 0, Or.inl ?_⟩
  unfold lockReleaseSuccess
  constructor
  · simp only [concAcq0, acquireFreeShared, concStart, Shared.empty, Ref.upd, if_pos]
  · constructor <;> rfl

theorem concStepSpawn1 : SysStep concRel0 (some (.ref (.spawn 0 1 1))) concFinal := by
  apply SysStep.concStep concRules .spawn
  simp only [concRules, concurrencyRules_spawn, spawnRule]
  refine ⟨0, 1, c0, Or.inl ?_⟩
  unfold spawnSuccess spawnPre
  constructor
  · constructor
    · intro h
      simp only [concRel0, concAcq0, concStart, if_pos] at h
      cases h
    · simp only [concRel0, concAcq0, concStart, if_pos, if_neg (by omega : (1 : Nat) ≠ 0)]
  · constructor <;> rfl

/-- A non-empty run of three real concurrency steps over two live contexts. -/
def ConcurrencySatisfiableAussage : Prop :=
  ∃ (s : BaseSystem),
    s.contexts 0 ≠ none ∧ s.contexts 1 = none ∧
    SysStep s none concAcq0 ∧
    SysStep concAcq0 none concRel0 ∧
    SysStep concRel0 (some (.ref (.spawn 0 1 1))) concFinal ∧
    concFinal.contexts 0 ≠ none ∧ concFinal.contexts 1 ≠ none ∧
    SysRun s [none, none, some (.ref (.spawn 0 1 1))] concFinal

theorem concurrency_satisfiable : ConcurrencySatisfiableAussage := by
  refine ⟨concStart, ?_, ?_, concStepAcquire0, concStepRelease0, concStepSpawn1, ?_, ?_, ?_⟩
  · intro h
    simp only [concStart, if_pos] at h
    cases h
  · simp only [concStart, if_pos, if_neg (by omega : (1 : Nat) ≠ 0)]
  · intro h
    simp only [concFinal, spawnSucc, concRel0, concAcq0, concStart, Ref.upd, if_pos, if_neg] at h
    cases h
  · intro h
    simp only [concFinal, spawnSucc, concRel0, concAcq0, concStart, Ref.upd, if_pos, if_neg] at h
    cases h
  · exact SysRun.cons concStepAcquire0
      (SysRun.cons concStepRelease0
        (SysRun.cons concStepSpawn1 (SysRun.nil concFinal)))

end Gabbro.Core.Base.Impl
