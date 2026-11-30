module

public import Core.Sicherheit.Base.Impl.System.Rules
public import Core.Sicherheit.Base.Impl.System.Group.CommonRef
public import Core.Sicherheit.Ref.Properties2

/-
  The lock part of group BConcurrency. Acquire and release emit the real `Ref` steps of the same
  name: a lock is acquired at a rank above every rank the context already holds and is released only
  by its owner, which is exactly `Ref.lockDisciplineAt`. The error steps are the two lock-discipline
  kinds of PERFECT-MODEL §3.5: a rank violation and the release of a foreign or already released lock.
  Waiting has no `Ref` step and stays a checked silent rule.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Base.Impl.Group

/-- Rank discipline: every lock held by `c` ranks strictly below `l`. -/
def heldBelow (rank : Nat → Nat) (s : BaseSystem) (c : Ref.Ctx) (l : Nat) : Prop :=
  ∀ h, s.shared.lockOwner h = some c → rank h < rank l

/-- Every `Shared` field except the lock owner and the lock queue. -/
def Shared.sameExceptLocks (a b : Shared) : Prop :=
  a.cells = b.cells ∧ a.word = b.word ∧ a.held = b.held ∧ a.events = b.events ∧
  a.answered = b.answered ∧ a.elapsed = b.elapsed ∧ a.noncesSeen = b.noncesSeen ∧
  a.ended = b.ended ∧ a.questions = b.questions ∧ a.devices = b.devices ∧ a.coreOf = b.coreOf

/-- Shared state after context `c` takes the free lock `l`. -/
def acquireFreeShared (s : Shared) (c : Ref.Ctx) (l : Nat) : Shared :=
  { s with lockOwner := Ref.upd s.lockOwner l (some c), lockQueue := Ref.upd s.lockQueue l [] }

/-- Shared state after context `c` queues behind the owner of lock `l`. -/
def enqueueShared (s : Shared) (c : Ref.Ctx) (l : Nat) : Shared :=
  { s with lockQueue := Ref.upd s.lockQueue l (s.lockQueue l ++ [c]) }

/-- Shared state after releasing lock `l`: hand it to the queue head, or leave it free. -/
def releaseShared (s : Shared) (l : Nat) : Shared :=
  let lo := Ref.upd s.lockOwner l (List.head? (s.lockQueue l))
  let lq := Ref.upd s.lockQueue l (List.drop 1 (s.lockQueue l))
  { s with lockOwner := lo, lockQueue := lq }

/-- Shared state after waiting on lock `l`: release it and join its queue. -/
def waitShared (s : Shared) (c : Ref.Ctx) (l : Nat) : Shared :=
  let lo := Ref.upd s.lockOwner l none
  let lq := Ref.upd s.lockQueue l (s.lockQueue l ++ [c])
  { s with lockOwner := lo, lockQueue := lq }

/-- The reference rank discipline: every lock held by `c` ranks strictly below `l`, and a lock held
    by another context may be joined but not seized. -/
def lockAcquireOk (rank : Nat → Nat) (s : BaseSystem) (c : Ref.Ctx) (l : Nat) : Prop :=
  s.contexts c ≠ none ∧
  (∀ l' r', s.shared.locks l' = some (c, r') → r' < rank l) ∧
  (match s.shared.locks l with | none => True | some (c', _) => c' ≠ c)

/-- The reference step of an acquire at the declared rank. -/
def lockAcquireStep (rank : Nat → Nat) (c : Ref.Ctx) (l : Nat) : Ref.Step :=
  Ref.Step.lockAcquire c l (rank l)

/-- Successful acquire: a real `Ref.Step.lockAcquire` written back into the system. -/
def lockAcquireSuccess (rank : Nat → Nat) (c : Ref.Ctx) (l : Nat) : GroupRule := fun s e t =>
  lockAcquireOk rank s c l ∧ e = some (.ref (lockAcquireStep rank c l)) ∧
    t = applyStep s (lockAcquireStep rank c l)

/-- Acquire error: the rank discipline is broken. No state change and no halt. -/
def lockAcquireError (rank : Nat → Nat) (c : Ref.Ctx) (l : Nat) : GroupRule := fun s e t =>
  ¬ lockAcquireOk rank s c l ∧ e = some (.error .brokenLockDiscipline) ∧ t = s

/-- The acquire rule: for some context and lock, success or its complementary error. -/
def lockAcquireRule (rank : Nat → Nat) : GroupRule := fun s e t =>
  ∃ c l, lockAcquireSuccess rank c l s e t ∨ lockAcquireError rank c l s e t

/-- A release needs the lock to be held by the releasing context. -/
def lockReleaseOk (s : BaseSystem) (c : Ref.Ctx) (l : Nat) : Prop :=
  ∃ r, s.shared.locks l = some (c, r)

/-- The reference step of a release. -/
def lockReleaseStep (c : Ref.Ctx) (l : Nat) : Ref.Step := Ref.Step.lockRelease c l

/-- Successful release by the owner. -/
def lockReleaseSuccess (c : Ref.Ctx) (l : Nat) : GroupRule := fun s e t =>
  lockReleaseOk s c l ∧ e = some (.ref (lockReleaseStep c l)) ∧
    t = applyStep s (lockReleaseStep c l)

/-- Release error: the lock is free or belongs to another context. -/
def lockReleaseError (c : Ref.Ctx) (l : Nat) : GroupRule := fun s e t =>
  ¬ lockReleaseOk s c l ∧ e = some (.error .releaseOfFreedOrForeign) ∧ t = s

/-- The release rule. -/
def lockReleaseRule : GroupRule := fun s e t =>
  ∃ c l, lockReleaseSuccess c l s e t ∨ lockReleaseError c l s e t

/-- Waiting is allowed only while holding the condition lock at the maximal held rank. -/
def waitAllowed (rank : Nat → Nat) (s : BaseSystem) (c : Ref.Ctx) (l : Nat) : Prop :=
  s.shared.lockOwner l = some c ∧ ∀ h, s.shared.lockOwner h = some c → rank h ≤ rank l

/-- Precondition of a successful wait: an active context, the declared rank order, and no duplicate
    queue entry. -/
def waitPre (rank : Nat → Nat) (s : BaseSystem) (c : Ref.Ctx) (l : Nat) : Prop :=
  s.contexts c ≠ none ∧ waitAllowed rank s c l ∧ c ∉ s.shared.lockQueue l

/-- Successful wait: release the condition lock and join its queue. Non-`Ref` event. -/
def waitConditionSuccess (rank : Nat → Nat) (c : Ref.Ctx) (l : Nat) : GroupRule := fun s e t =>
  waitPre rank s c l ∧ e = none ∧ t = { s with shared := waitShared s.shared c l }

/-- Wait error: the declared rank order or the held condition lock is broken. -/
def waitConditionError (rank : Nat → Nat) (c : Ref.Ctx) (l : Nat) : GroupRule := fun s e t =>
  ¬ waitPre rank s c l ∧ e = some (.error .brokenLockDiscipline) ∧ t = s

/-- The wait rule. -/
def waitConditionRule (rank : Nat → Nat) : GroupRule := fun s e t =>
  ∃ c l, waitConditionSuccess rank c l s e t ∨ waitConditionError rank c l s e t

end Gabbro.Core.Base.Impl
