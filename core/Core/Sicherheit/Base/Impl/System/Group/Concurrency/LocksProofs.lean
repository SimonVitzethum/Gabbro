module

public import Core.Sicherheit.Base.Impl.System.Group.Concurrency.Locks
public import Core.Sicherheit.Base.Impl.Satisfiable

/-
  The four obligations of PERFECT-MODEL §3.5 for each lock construct: compatibility with `Ref`
  (a success emits no `Ref` step and leaves the projection unchanged), completeness of the error
  case split (`error_iff`), the frame property, and their bundle as a pinned `…Aussage`.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

/-- A successful acquire emits `Ref.Step.lockAcquire`, projects onto its application and satisfies
    `Ref.lockDisciplineAt`; an error leaves the state unchanged. -/
def LockAcquireAussage : Prop :=
  ∀ (rank : Nat → Nat) (s : BaseSystem) (e : Option BaseEvent) (t : BaseSystem),
    lockAcquireRule rank s e t →
      (∃ c l, lockAcquireOk rank s c l ∧
        e = some (.ref (lockAcquireStep rank c l)) ∧
        t.toRef = Ref.Step.apply s.toRef (lockAcquireStep rank c l) ∧
        Ref.lockDisciplineAt s.toRef (lockAcquireStep rank c l) ∧
        Group.RefGuarantees s.toRef (lockAcquireStep rank c l)) ∨
      (∃ k : ErrorKind, e = some (.error k) ∧ t = s)

theorem lockAcquire : LockAcquireAussage := by
  intro rank s e t hr
  rcases hr with ⟨c, l, hs | hs⟩
  · rcases hs with ⟨hok, he, ht⟩
    left
    refine ⟨c, l, hok, he, ?_, ?_, ?_⟩
    · rw [ht]
      exact Group.applyStep_toRef s (lockAcquireStep rank c l)
    · rcases hok with ⟨_, hrank, hforeign⟩
      cases hl : s.shared.locks l with
      | none =>
          simpa only [lockAcquireStep, Ref.lockDisciplineAt, BaseSystem.toRef, hl, and_true] using hrank
      | some owner =>
          simp only [lockAcquireStep, Ref.lockDisciplineAt, BaseSystem.toRef, hl] at hforeign ⊢
          exact ⟨hrank, hforeign⟩
    · simp only [lockAcquireStep, Group.RefGuarantees, Ref.memorySafeAt, Ref.toctouFreeAt,
        Ref.leakFreeAt, Ref.noDownFlowAt, Ref.cryptoHygienicAt, Ref.erasureAt, Ref.confinementAt,
        and_self]
  · exact Or.inr ⟨ErrorKind.brokenLockDiscipline, hs.2.1, hs.2.2⟩

/-- The acquire premise is jointly satisfiable: an active context holding no lock takes a free lock. -/
theorem lockAcquire_erfuellbar : ∃ (rank : Nat → Nat) (s : BaseSystem) (c l : Nat),
    lockAcquireOk rank s c l := by
  let s : BaseSystem :=
    { contexts := fun c => if c = 0 then some c0 else none
      domain := fun c => c
      status := fun _ => .running
      shared := Shared.empty (fun c => c) }
  refine ⟨fun l => l, s, 0, 0, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · change (if (0 : Nat) = 0 then some c0 else none) ≠ none
    rw [if_pos rfl]
    exact Option.some_ne_none c0
  · intro l' r' h
    simp only [s, Shared.empty] at h
    cases h
  · simp only [s, Shared.empty]

/-- A successful release emits `Ref.Step.lockRelease`, projects onto its application and satisfies
    `Ref.lockDisciplineAt`; an error leaves the state unchanged. -/
def LockReleaseAussage : Prop :=
  ∀ (s : BaseSystem) (e : Option BaseEvent) (t : BaseSystem),
    lockReleaseRule s e t →
      (∃ c l, lockReleaseOk s c l ∧
        e = some (.ref (lockReleaseStep c l)) ∧
        t.toRef = Ref.Step.apply s.toRef (lockReleaseStep c l) ∧
        Ref.lockDisciplineAt s.toRef (lockReleaseStep c l) ∧
        Group.RefGuarantees s.toRef (lockReleaseStep c l)) ∨
      (∃ k : ErrorKind, e = some (.error k) ∧ t = s)

theorem lockRelease : LockReleaseAussage := by
  intro s e t hr
  rcases hr with ⟨c, l, hs | hs⟩
  · rcases hs with ⟨hok, he, ht⟩
    left
    refine ⟨c, l, hok, he, ?_, ?_, ?_⟩
    · rw [ht]
      exact Group.applyStep_toRef s (lockReleaseStep c l)
    · change ∃ r, s.shared.locks l = some (c, r) at hok
      simpa only [lockReleaseStep, Ref.lockDisciplineAt, BaseSystem.toRef] using hok
    · simp only [lockReleaseStep, Group.RefGuarantees, Ref.memorySafeAt, Ref.toctouFreeAt,
        Ref.leakFreeAt, Ref.noDownFlowAt, Ref.cryptoHygienicAt, Ref.erasureAt, Ref.confinementAt,
        and_self]
  · exact Or.inr ⟨ErrorKind.releaseOfFreedOrForeign, hs.2.1, hs.2.2⟩

/-- The release premise is jointly satisfiable: a context holding a lock releases it. -/
theorem lockRelease_erfuellbar : ∃ (s : BaseSystem) (c l : Nat), lockReleaseOk s c l := by
  let s : BaseSystem :=
    { contexts := fun c => if c = 0 then some c0 else none
      domain := fun c => c
      status := fun _ => .running
      shared := { (Shared.empty (fun c => c)) with
        locks := fun l => if l = 0 then some (0, 0) else none } }
  refine ⟨s, 0, 0, ?_⟩
  change ∃ r, s.shared.locks 0 = some (0, r)
  exact ⟨0, by simp only [s, if_pos]⟩

/-- A successful wait invents no `Ref` step and leaves the projection unchanged. -/
def WaitConditionToRefAussage : Prop :=
  ∀ (rank : Nat → Nat) (s : BaseSystem) (c : Ref.Ctx) (l : Nat) (e : Option BaseEvent) (t : BaseSystem),
    waitConditionSuccess rank c l s e t →
      e = none ∧ BaseEvent.toRefOpt e = none ∧ t.toRef = s.toRef

/-- The wait error occurs exactly when the success precondition fails. -/
def WaitConditionErrorIffAussage : Prop :=
  ∀ (rank : Nat → Nat) (s : BaseSystem) (e : Option BaseEvent) (t : BaseSystem),
    waitConditionRule rank s e t →
      ((∃ c l, waitConditionError rank c l s e t) ↔
        ¬ (∃ c l, waitConditionSuccess rank c l s e t))

/-- A wait changes only the lock owner and the lock queue; an error changes nothing. -/
def WaitConditionFrameAussage : Prop :=
  ∀ (rank : Nat → Nat) (s : BaseSystem) (c : Ref.Ctx) (l : Nat) (e : Option BaseEvent) (t : BaseSystem),
    (waitConditionSuccess rank c l s e t → Shared.sameExceptLocks s.shared t.shared) ∧
    (waitConditionError rank c l s e t → t = s)

/-- The wait error is the rank-discipline error and changes no state. -/
def WaitConditionErrorKindAussage : Prop :=
  ∀ (rank : Nat → Nat) (s : BaseSystem) (e : Option BaseEvent) (t : BaseSystem),
    (∃ c l, waitConditionError rank c l s e t) →
      e = some (.error .brokenLockDiscipline) ∧ t = s

theorem waitCondition_errorKind : WaitConditionErrorKindAussage := by
  intro rank s e t h
  rcases h with ⟨c, l, herr⟩
  unfold waitConditionError at herr
  rcases herr with ⟨_, he, ht⟩
  exact ⟨he, ht⟩

/-- The wait bundle. -/
def WaitConditionAussage : Prop :=
  WaitConditionToRefAussage ∧ WaitConditionErrorIffAussage ∧ WaitConditionFrameAussage ∧
    WaitConditionErrorKindAussage

theorem waitCondition_toRef : WaitConditionToRefAussage := by
  intro rank s c l e t h
  unfold waitConditionSuccess at h
  rcases h with ⟨_, rfl, rfl⟩
  exact ⟨rfl, rfl, rfl⟩

theorem waitCondition_error_iff : WaitConditionErrorIffAussage := by
  intro rank s e t h
  constructor
  · rintro ⟨c, l, herr⟩
    unfold waitConditionError at herr
    rcases herr with ⟨_, heq, _⟩
    intro hsucc
    rcases hsucc with ⟨c', l', hs⟩
    unfold waitConditionSuccess at hs
    rcases hs with ⟨_, heq', _⟩
    rw [heq] at heq'
    cases heq'
  · intro hno
    rcases h with ⟨c, l, hs | he⟩
    · exfalso
      exact hno ⟨c, l, hs⟩
    · exact ⟨c, l, he⟩

theorem waitCondition_frame : WaitConditionFrameAussage := by
  intro rank s c l e t
  constructor
  · intro hs
    unfold waitConditionSuccess at hs
    rcases hs with ⟨_, _, rfl⟩
    simp only [Shared.sameExceptLocks, waitShared, true_and, and_true]
  · intro he
    unfold waitConditionError at he
    rcases he with ⟨_, _, rfl⟩
    rfl

theorem waitCondition_aussage : WaitConditionAussage := by
  exact ⟨waitCondition_toRef, waitCondition_error_iff, waitCondition_frame, waitCondition_errorKind⟩

end Gabbro.Core.Base.Impl
