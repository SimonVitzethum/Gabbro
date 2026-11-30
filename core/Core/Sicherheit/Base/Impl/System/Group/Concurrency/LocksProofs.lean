module

public import Core.Sicherheit.Base.Impl.System.Group.Concurrency.Locks

/-
  The four obligations of PERFECT-MODEL §3.5 for each lock construct: compatibility with `Ref`
  (a success emits no `Ref` step and leaves the projection unchanged), completeness of the error
  case split (`error_iff`), the frame property, and their bundle as a pinned `…Aussage`.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

/-- A successful acquire invents no `Ref` step and leaves the `Ref` projection unchanged. -/
def LockAcquireToRefAussage : Prop :=
  ∀ (rank : Nat → Nat) (s : BaseSystem) (c : Ref.Ctx) (l : Nat) (e : Option BaseEvent) (t : BaseSystem),
    lockAcquireSuccess rank c l s e t →
      e = none ∧ BaseEvent.toRefOpt e = none ∧ t.toRef = s.toRef

/-- The acquire error occurs exactly when the success precondition fails. -/
def LockAcquireErrorIffAussage : Prop :=
  ∀ (rank : Nat → Nat) (s : BaseSystem) (e : Option BaseEvent) (t : BaseSystem),
    lockAcquireRule rank s e t →
      ((∃ c l, lockAcquireError rank c l s e t) ↔ ¬ (∃ c l, lockAcquireSuccess rank c l s e t))

/-- An acquire changes only the lock owner and the lock queue; an error changes nothing. -/
def LockAcquireFrameAussage : Prop :=
  ∀ (rank : Nat → Nat) (s : BaseSystem) (c : Ref.Ctx) (l : Nat) (e : Option BaseEvent) (t : BaseSystem),
    (lockAcquireSuccess rank c l s e t → Shared.sameExceptLocks s.shared t.shared) ∧
    (lockAcquireError rank c l s e t → t = s)

/-- The acquire error is the rank-discipline error and changes no state. -/
def LockAcquireErrorKindAussage : Prop :=
  ∀ (rank : Nat → Nat) (s : BaseSystem) (e : Option BaseEvent) (t : BaseSystem),
    (∃ c l, lockAcquireError rank c l s e t) →
      e = some (.error .brokenLockDiscipline) ∧ t = s

theorem lockAcquire_errorKind : LockAcquireErrorKindAussage := by
  intro rank s e t h
  rcases h with ⟨c, l, herr⟩
  unfold lockAcquireError at herr
  rcases herr with ⟨_, he, ht⟩
  exact ⟨he, ht⟩

/-- The acquire bundle. -/
def LockAcquireAussage : Prop :=
  LockAcquireToRefAussage ∧ LockAcquireErrorIffAussage ∧ LockAcquireFrameAussage ∧
    LockAcquireErrorKindAussage

theorem lockAcquire_toRef : LockAcquireToRefAussage := by
  intro rank s c l e t h
  unfold lockAcquireSuccess at h
  rcases h with ⟨_, rfl, hcase⟩
  rcases hcase with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

theorem lockAcquire_error_iff : LockAcquireErrorIffAussage := by
  intro rank s e t h
  constructor
  · rintro ⟨c, l, herr⟩
    unfold lockAcquireError at herr
    rcases herr with ⟨_, heq, _⟩
    intro hsucc
    rcases hsucc with ⟨c', l', hs⟩
    unfold lockAcquireSuccess at hs
    rcases hs with ⟨_, heq', _⟩
    rw [heq] at heq'
    cases heq'
  · intro hno
    rcases h with ⟨c, l, hs | he⟩
    · exfalso
      exact hno ⟨c, l, hs⟩
    · exact ⟨c, l, he⟩

theorem lockAcquire_frame : LockAcquireFrameAussage := by
  intro rank s c l e t
  constructor
  · intro hs
    unfold lockAcquireSuccess at hs
    rcases hs with ⟨_, _, hcase⟩
    rcases hcase with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩
    · simp only [Shared.sameExceptLocks, acquireFreeShared, true_and, and_true]
    · simp only [Shared.sameExceptLocks, enqueueShared, true_and, and_true]
  · intro he
    unfold lockAcquireError at he
    rcases he with ⟨_, _, rfl⟩
    rfl

theorem lockAcquire_aussage : LockAcquireAussage := by
  exact ⟨lockAcquire_toRef, lockAcquire_error_iff, lockAcquire_frame, lockAcquire_errorKind⟩

/-- A successful release invents no `Ref` step and leaves the projection unchanged. -/
def LockReleaseToRefAussage : Prop :=
  ∀ (s : BaseSystem) (c : Ref.Ctx) (l : Nat) (e : Option BaseEvent) (t : BaseSystem),
    lockReleaseSuccess c l s e t →
      e = none ∧ BaseEvent.toRefOpt e = none ∧ t.toRef = s.toRef

/-- The release error occurs exactly when the lock is not held by the releasing context. -/
def LockReleaseErrorIffAussage : Prop :=
  ∀ (s : BaseSystem) (e : Option BaseEvent) (t : BaseSystem),
    lockReleaseRule s e t →
      ((∃ c l, lockReleaseError c l s e t) ↔ ¬ (∃ c l, lockReleaseSuccess c l s e t))

/-- A release changes only the lock owner and the lock queue; an error changes nothing. -/
def LockReleaseFrameAussage : Prop :=
  ∀ (s : BaseSystem) (c : Ref.Ctx) (l : Nat) (e : Option BaseEvent) (t : BaseSystem),
    (lockReleaseSuccess c l s e t → Shared.sameExceptLocks s.shared t.shared) ∧
    (lockReleaseError c l s e t → t = s)

/-- The release error is the release-of-foreign error and changes no state. -/
def LockReleaseErrorKindAussage : Prop :=
  ∀ (s : BaseSystem) (e : Option BaseEvent) (t : BaseSystem),
    (∃ c l, lockReleaseError c l s e t) →
      e = some (.error .releaseOfFreedOrForeign) ∧ t = s

theorem lockRelease_errorKind : LockReleaseErrorKindAussage := by
  intro s e t h
  rcases h with ⟨c, l, herr⟩
  unfold lockReleaseError at herr
  rcases herr with ⟨_, he, ht⟩
  exact ⟨he, ht⟩

/-- The release bundle. -/
def LockReleaseAussage : Prop :=
  LockReleaseToRefAussage ∧ LockReleaseErrorIffAussage ∧ LockReleaseFrameAussage ∧
    LockReleaseErrorKindAussage

theorem lockRelease_toRef : LockReleaseToRefAussage := by
  intro s c l e t h
  unfold lockReleaseSuccess at h
  rcases h with ⟨_, rfl, rfl⟩
  exact ⟨rfl, rfl, rfl⟩

theorem lockRelease_error_iff : LockReleaseErrorIffAussage := by
  intro s e t h
  constructor
  · rintro ⟨c, l, herr⟩
    unfold lockReleaseError at herr
    rcases herr with ⟨_, heq, _⟩
    intro hsucc
    rcases hsucc with ⟨c', l', hs⟩
    unfold lockReleaseSuccess at hs
    rcases hs with ⟨_, heq', _⟩
    rw [heq] at heq'
    cases heq'
  · intro hno
    rcases h with ⟨c, l, hs | he⟩
    · exfalso
      exact hno ⟨c, l, hs⟩
    · exact ⟨c, l, he⟩

theorem lockRelease_frame : LockReleaseFrameAussage := by
  intro s c l e t
  constructor
  · intro hs
    unfold lockReleaseSuccess at hs
    rcases hs with ⟨_, _, rfl⟩
    simp only [Shared.sameExceptLocks, releaseShared, true_and, and_true]
  · intro he
    unfold lockReleaseError at he
    rcases he with ⟨_, _, rfl⟩
    rfl

theorem lockRelease_aussage : LockReleaseAussage := by
  exact ⟨lockRelease_toRef, lockRelease_error_iff, lockRelease_frame, lockRelease_errorKind⟩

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
