module

public import Core.Sicherheit.Base.Impl.System.Rules
public import Core.Sicherheit.Base.Impl.System.ToRef
public import Core.Sicherheit.Ref.Properties

/-
  The lock part of group BConcurrency. A lock has an owner, a queue and a declared rank. `Ref` has
  no lock step, so a successful lock step emits no event and is explicitly marked as invisible to
  `Ref`; the lead-owned `Ref` draft needs acquire/release/wait steps with owner, queue and rank.
  The error steps are the two lock-discipline kinds of PERFECT-MODEL §3.5: a rank violation and the
  release of a foreign or already released lock.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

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
  match s.lockQueue l with
  | [] => { s with lockOwner := Ref.upd s.lockOwner l none }
  | next :: rest =>
      let lo := Ref.upd s.lockOwner l (some next)
      let lq := Ref.upd s.lockQueue l rest
      { s with lockOwner := lo, lockQueue := lq }

/-- Shared state after waiting on lock `l`: release it and join its queue. -/
def waitShared (s : Shared) (c : Ref.Ctx) (l : Nat) : Shared :=
  let lo := Ref.upd s.lockOwner l none
  let lq := Ref.upd s.lockQueue l (s.lockQueue l ++ [c])
  { s with lockOwner := lo, lockQueue := lq }

/-- Precondition of a successful acquire: an active context, a respected rank, and either a free
    lock or a lock held by a different context with room in the queue. -/
def acquirePre (rank : Nat → Nat) (s : BaseSystem) (c : Ref.Ctx) (l : Nat) : Prop :=
  s.contexts c ≠ none ∧ heldBelow rank s c l ∧
    (s.shared.lockOwner l = none ∨
      ∃ d, d ≠ c ∧ s.shared.lockOwner l = some d ∧ c ∉ s.shared.lockQueue l)

/-- Successful acquire. The event `none` is the marked non-`Ref` event: `Ref` has no lock step. -/
def lockAcquireSuccess (rank : Nat → Nat) (c : Ref.Ctx) (l : Nat) : GroupRule := fun s e t =>
  acquirePre rank s c l ∧ e = none ∧
    ((s.shared.lockOwner l = none ∧ t = { s with shared := acquireFreeShared s.shared c l }) ∨
      (∃ d, d ≠ c ∧ s.shared.lockOwner l = some d ∧ c ∉ s.shared.lockQueue l ∧
        t = { s with shared := enqueueShared s.shared c l }))

/-- Acquire error: the rank discipline is broken. No state change and no halt. -/
def lockAcquireError (rank : Nat → Nat) (c : Ref.Ctx) (l : Nat) : GroupRule := fun s e t =>
  ¬ acquirePre rank s c l ∧ e = some (.error .brokenLockDiscipline) ∧ t = s

/-- The acquire rule: for some context and lock, success or its complementary error. -/
def lockAcquireRule (rank : Nat → Nat) : GroupRule := fun s e t =>
  ∃ c l, lockAcquireSuccess rank c l s e t ∨ lockAcquireError rank c l s e t

/-- Successful release by the owner; the queue head becomes the next owner. Non-`Ref` event. -/
def lockReleaseSuccess (c : Ref.Ctx) (l : Nat) : GroupRule := fun s e t =>
  s.shared.lockOwner l = some c ∧ e = none ∧
    t = { s with shared := releaseShared s.shared l }

/-- Release error: the lock is free or belongs to another context. No state change and no halt. -/
def lockReleaseError (c : Ref.Ctx) (l : Nat) : GroupRule := fun s e t =>
  s.shared.lockOwner l ≠ some c ∧ e = some (.error .releaseOfFreedOrForeign) ∧ t = s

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
