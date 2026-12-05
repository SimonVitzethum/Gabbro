module

public import Core.Trusted.Axiomatic.Execution

/-
  Progress over machine B. An execution of B is finite, so progress is stated as extension: once a context
  of the program has acted, every execution it reaches without a crash and without having ended, however
  the run went on, extends again, without a crash, to an execution of the same set in which that context
  advances: a synchronising event of it, as in A, so spinning on
  memory is no progress. An answer arriving for the context does not count as
  its acting, and the extension may not crash the machine to restart it: a deadlock or a wait that no
  answer can end is a violation.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- `y` extends `x`: it has the events of `x` at the same indices, with the same program order, hand-overs
    and starting domains among them, and possibly more events after them. -/
def Execution.Extends (x y : Execution) : Prop :=
  x.size ≤ y.size ∧ y.domain0 = x.domain0 ∧ (∀ i, i < x.size → y.event i = x.event i) ∧
    ∀ i j, i < x.size → j < x.size → (y.po i j ↔ x.po i j) ∧ (y.handoff i j ↔ x.handoff i j)

/-- Context `c` acts in event `i`: an event of `c` that is neither an answer arriving nor a crash. -/
def Execution.ActsIn (x : Execution) (c i : Nat) : Prop :=
  ∃ e, x.event i = some e ∧ e.ctx = c ∧ (∀ m, e ≠ .recv c m) ∧ e ≠ .crash

/-- An event that completes a synchronisation or reaches the outside, as A's `Step.synchronizes`: a lock is
    taken or waited for, a context is joined, started or ends, a message is sent, a question is asked, a
    handle is passed on. Memory accesses, atomic or not, are not among them, so spinning on a flag is not
    progress. -/
def Ev.synchronizes : Ev → Bool
  | .lockAcquire .. => true
  | .lockWait .. => true
  | .join .. => true
  | .spawn .. => true
  | .endCtx .. => true
  | .send .. => true
  | .ask .. => true
  | .grant .. => true
  | .share .. => true
  | _ => false

/-- Context `c` advances in event `i`: a synchronising event of `c`. -/
def Execution.AdvancesIn (x : Execution) (c i : Nat) : Prop :=
  ∃ e, x.event i = some e ∧ e.ctx = c ∧ e.synchronizes = true

/-- Progress over the set of executions `E` with outside parties `outside`: once a context of the program
    has acted, every execution in `E` it reaches without a crash and without having ended, however the run
    went on, extends again, without a crash, to one in `E` in which the context advances with a
    synchronising event: from no point on is the context stuck for ever. -/
def ProgressesB (E : Execution → Prop) (outside : Ctx → Bool) : Prop :=
  ∀ x, E x → ∀ c, outside c = false → (∃ i, x.ActsIn c i) → ∀ y, E y → x.Extends y →
    (∀ i, x.size ≤ i → y.event i ≠ some .crash) → (∀ i, y.event i ≠ some (.endCtx c)) →
    ∃ z, E z ∧ y.Extends z ∧ (∀ i, y.size ≤ i → z.event i ≠ some .crash) ∧ ∃ i, y.size ≤ i ∧ z.AdvancesIn c i

/-- Availability in B: once a context of the program acted in a domain with share `n`, every execution in
    `E` it reaches without a crash and without having ended extends again, without a crash and by at most `n`
    events, to one in `E` in which the context advances with a synchronising event. -/
def SharesKeptB (E : Execution → Prop) (outside : Ctx → Bool) (share : Nat → Option Nat) : Prop :=
  ∀ x, E x → ∀ c d n, outside c = false → share d = some n → (∃ i, x.ActsIn c i ∧ x.DomainAt c i d) →
    ∀ y, E y → x.Extends y → (∀ i, x.size ≤ i → y.event i ≠ some .crash) → (∀ i, y.event i ≠ some (.endCtx c)) →
    ∃ z, E z ∧ y.Extends z ∧ z.size ≤ y.size + n ∧ (∀ i, y.size ≤ i → z.event i ≠ some .crash) ∧
      ∃ i, y.size ≤ i ∧ z.AdvancesIn c i

end Gabbro.Core.Axiomatic
