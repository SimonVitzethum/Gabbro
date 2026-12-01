module

public import Core.Trusted.Axiomatic.Memory

/-
  The control guarantees of machine B: lock discipline, answer provenance, device phases, activity of
  contexts, crash consistency, constant time, barriers and declared jumps. Each is a statement over the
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

/-- Answer provenance: a message is received only for a question that was asked and that happened before
    the receipt. -/
def AskProvenance (x : Execution) : Prop :=
  ∀ i c m, x.event i = some (.recv c m) → ∃ a c', x.event a = some (.ask c' m.qid) ∧ Hb x a i

/-- Device phases: a phase change needs a held, writable handle of a cell of kind device at the device. -/
def DevicePhase (x : Execution) : Prop :=
  ∀ i c dev phase, x.event i = some (.devicePhase c dev phase) →
    ∃ h, x.Holds c h i ∧ h.base = dev ∧ h.write = true ∧
      ∃ n size owner label purpose, x.Created n h.base size h.gen owner label .device purpose

/-- The context `c` is not running at event `i`: its latest status change before `i` in program order is a
    suspension or a core stop. -/
def Execution.Inactive (x : Execution) (c i : Nat) : Prop :=
  ∃ s, x.po s i ∧ (x.event s = some (.suspend c) ∨ ∃ k, x.event s = some (.stopCore c k)) ∧
    ∀ t, x.po s t → x.po t i → ∀ k, x.event t ≠ some (.resume c k)

/-- Only a running context performs an effect: a status change and a crash are not effects, every other
    event of a context happens while the context is not suspended or stopped. -/
def ActiveOnly (x : Execution) : Prop :=
  ∀ i e, x.event i = some e → x.Inactive e.ctx i →
    (∃ c, e = .suspend c) ∨ (∃ c k, e = .resume c k) ∨ (∃ c k, e = .stopCore c k) ∨ e = .crash

/-- Crash consistency: when a crash happens, every write before it has been made durable before it: a
    persist of its cell lies between the write and the crash. -/
def CrashConsistent (x : Execution) : Prop :=
  ∀ i, x.event i = some .crash → ∀ w l, x.WritesAt w l → Hb x w i →
    ∃ p c h, x.event p = some (.persist c h) ∧ Hb x w p ∧ Hb x p i ∧
      ∃ n size owner label kind purpose, x.Created n h.base size h.gen owner label kind purpose ∧
        h.base ≤ l ∧ l < h.base + size

/-- Constant time: every comparison carries the declared fixed duration `d`. -/
def ConstTime (x : Execution) (d : Nat) : Prop :=
  ∀ i c a b dur, x.event i = some (.ctEq c a b dur) → dur = d

/-- Barriers in rounds: only members arrive at or pass the barrier of a group, and a member passes it in a
    round only after every other member arrived in that round. -/
def BarrierComplete (x : Execution) : Prop :=
  (∀ i c g k, x.event i = some (.barrier c g k) → c ∈ x.members g ∧
    ∀ c', c' ∈ x.members g → c' ≠ c → ∃ j, x.event j = some (.arrive c' g k) ∧ Hb x j i) ∧
  (∀ i c g k, x.event i = some (.arrive c g k) → c ∈ x.members g)

/-- A jump goes only to a declared state: a declaration of it happens before the jump. -/
def JumpDeclared (x : Execution) : Prop :=
  ∀ i c s, x.event i = some (.jump c s) → ∃ d c', x.event d = some (.declare c' s) ∧ Hb x d i

end Gabbro.Core.Axiomatic
