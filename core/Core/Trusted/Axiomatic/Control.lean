module

public import Core.Trusted.Axiomatic.Memory

/-
  The control guarantees of machine B: lock discipline, answer provenance, constant
  time, crash consistency and order obligations. Each is a statement over the
  event graph; none refers to a state.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The context `c` holds the lock `l` at event `i`: it acquired it before `i` in program order and has not
    released it since. -/
def Execution.HoldsLock (x : Execution) (c l i : Nat) : Prop :=
  ∃ s rank, x.po s i ∧ x.event s = some (.lockAcquire c l rank) ∧
    ∀ t, x.po s t → x.po t i → x.event t ≠ some (.lockRelease c l)

/-- Lock discipline: a lock is acquired at a rank above every rank the context already holds, a lock the
    context already holds is not acquired again, and a lock is released only by a context that holds it. -/
def LockDiscipline (x : Execution) : Prop :=
  (∀ i c l rank, x.event i = some (.lockAcquire c l rank) →
    ¬ x.HoldsLock c l i ∧
    ∀ s l' r', x.po s i → x.event s = some (.lockAcquire c l' r') → x.HoldsLock c l' i → r' < rank) ∧
  (∀ i c l, x.event i = some (.lockRelease c l) → x.HoldsLock c l i)

/-- Mutual exclusion: of two acquisitions of one lock, the first is released before the second in
    happens-before. -/
def LockExclusive (x : Execution) : Prop :=
  ∀ i j c c' l r r', x.event i = some (.lockAcquire c l r) → x.event j = some (.lockAcquire c' l r') → i ≠ j →
    (∃ t, x.event t = some (.lockRelease c l) ∧ Hb x i t ∧ Hb x t j) ∨
    (∃ t, x.event t = some (.lockRelease c' l) ∧ Hb x j t ∧ Hb x t i)

/-- Answer provenance: a message is received only for a question that was asked and that happened before
    the receipt. -/
def AskProvenance (x : Execution) : Prop :=
  ∀ i c m, x.event i = some (.recv c m) → ∃ a c', x.event a = some (.ask c' m.qid) ∧ Hb x a i

/-- Constant time: every comparison carries the declared fixed duration `d`. -/
def ConstTime (x : Execution) (d : Nat) : Prop :=
  ∀ i c a b dur, x.event i = some (.ctEq c a b dur) → dur = d


/-- Crash consistency: every write before a crash is made durable before it by a persist of its cell that
    comes after the write. -/
def CrashConsistent (x : Execution) : Prop :=
  ∀ i, x.event i = some .crash → ∀ w l, x.WritesAt w l → Hb x w i →
    ∃ p c h, x.event p = some (.persist c h) ∧ Hb x w p ∧ Hb x p i ∧
      ∃ n size owner label kind purpose, x.Created n h.base size h.gen owner label kind purpose ∧
        h.base ≤ l ∧ l < h.base + size

/-- Order obligations: every required point was marked before the requirement. -/
def Required (x : Execution) : Prop :=
  ∀ i c p, x.event i = some (.require c p) → ∃ j c', x.event j = some (.mark c' p) ∧ Hb x j i

end Gabbro.Core.Axiomatic
