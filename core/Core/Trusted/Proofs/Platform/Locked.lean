module

public import Core.Trusted.Platform.S.Steps

/-
  What a locked instruction of S leaves of its thread as it was: everything but a register, the flags and the address of
  the next instruction.
-/

@[expose] public section

namespace Gabbro.Core.S

variable {t : Thread} {l : LockOp} {r : GReg} {old : Nat} {f : Flags}

theorem Thread.locked_rip : (t.locked l r old f).rip = t.rip + 1 := by cases l <;> rfl
theorem Thread.locked_buf : (t.locked l r old f).buf = t.buf := by cases l <;> rfl
theorem Thread.locked_done : (t.locked l r old f).done = t.done := by cases l <;> rfl
theorem Thread.locked_entry : (t.locked l r old f).entry = t.entry := by cases l <;> rfl
theorem Thread.locked_blocked : (t.locked l r old f).blocked = t.blocked := by cases l <;> rfl

/-- The registers change at most in the one that takes the word found. -/
theorem Thread.locked_reg {q : GReg} (h : l.out r ≠ some q) : (t.locked l r old f).reg q = t.reg q := by
  have key : ((l.out r).elim t fun q => t.set q old).reg q = t.reg q := by
    cases hq : l.out r with
    | none => rfl
    | some d => exact if_neg fun e => h (hq.trans (congrArg some e.symm))
  cases l <;> exact key

end Gabbro.Core.S
