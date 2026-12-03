module

public import Core.Trusted.Code

/-
  Infinite runs of machine A and the fairness of hardware and host. At every step a context acts, the
  outside acts, or nothing happens; a run that waits forever while nothing can act is a run (a deadlock is
  not hidden behind a crash). A context is enabled in a state when it can act there. Hardware and host are
  fair when every context that is enabled again and again also acts again and again (strong fairness).
  Fairness says nothing about the outside: it answers, writes and crashes as it likes, only it cannot keep
  an enabled context from acting forever. A context advances when it takes a step another context or the
  outside can see, or a step while it waits for an answer to a question that was asked and that it has
  not received.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- A step of machine A, or a step in which nothing happens. -/
def CStepOrWait (code : Code) (decl : Decl) (hw : Hw) (u : CSys) (e : Option CEv) (v : CSys) : Prop :=
  CStep code decl hw u e v ∨ (e = none ∧ v = u)

/-- `state` and `label` form an infinite run of machine A from `u₀`: step `n` leads from `state n` with
    label `label n` to `state (n + 1)`. -/
def IsInfRun (code : Code) (decl : Decl) (hw : Hw) (u₀ : CSys) (state : Nat → CSys)
    (label : Nat → Option CEv) : Prop :=
  state 0 = u₀ ∧ ∀ n, CStepOrWait code decl hw (state n) (label n) (state (n + 1))

/-- Context `c` can act in state `u`. -/
def Enabled (code : Code) (decl : Decl) (hw : Hw) (u : CSys) (c : Ctx) : Prop :=
  ∃ r v t, CStep code decl hw u (some (.act c r v)) t

/-- Context `c` acts in step `n`. -/
def ActsAt (label : Nat → Option CEv) (n : Nat) (c : Ctx) : Prop :=
  ∃ r v, label n = some (.act c r v)

/-- Hardware and host are fair on the run: every context that is enabled at infinitely many steps acts at
    infinitely many steps. -/
def FairRun (code : Code) (decl : Decl) (hw : Hw) (state : Nat → CSys) (label : Nat → Option CEv) : Prop :=
  ∀ c, (∀ n, ∃ m, n ≤ m ∧ Enabled code decl hw (state m) c) → ∀ n, ∃ m, n ≤ m ∧ ActsAt label m c

/-- Context `c` waits for the outside in `u`: its next instruction takes the answer to a question that was
    asked and of which it has received no answer. -/
def WaitsOutside (code : Code) (u : CSys) (c : Ctx) : Prop :=
  ∃ m q, code.instr (u.ctl c).pc = some (.take m q) ∧ (u.ctl c).reg q ∈ u.ref.asked ∧
    newestReceived u.ref c ((u.ctl c).reg q) = none

/-- Context `c` advances in step `n`: it acts, and the step is visible to another context or the outside,
    or `c` waits for the outside. -/
def AdvancesAt (code : Code) (state : Nat → CSys) (label : Nat → Option CEv) (n : Nat) (c : Ctx) : Prop :=
  ∃ r v, label n = some (.act c r v) ∧ (v = true ∨ WaitsOutside code (state n) c)

end Gabbro.Core.Ref
