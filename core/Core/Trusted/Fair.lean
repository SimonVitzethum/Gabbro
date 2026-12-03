module

public import Core.Trusted.Code

/-
  Infinite runs of machine A and the fairness of hardware and host. A run never stops: while some context
  of the program has not ended, a context acts or the outside acts (the outside can always crash the
  machine), and once every context has ended the run waits. A context is enabled in a state when it can
  act there. Hardware and host are fair when every context that is enabled again and again also acts again
  and again (strong fairness). Fairness says nothing about the outside: it answers, writes and crashes as it
  likes, only it cannot keep an enabled context from acting forever.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- A step of machine A, or waiting once every context of the program has ended. -/
def CStepOrWait (code : Code) (decl : Decl) (hw : Hw) (u : CSys) (e : Option CEv) (v : CSys) : Prop :=
  CStep code decl hw u e v ∨ (CodeFinal decl u ∧ e = none ∧ v = u)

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

end Gabbro.Core.Ref
