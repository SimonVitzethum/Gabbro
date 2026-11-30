module

public import Core.Ast.LowLevel.Exec.Irq.Execution

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text Katalog Maschine

/-- Enter `offers.length` nested handlers on one core, in arrival order. The
    interrupted context and its NMI state are pushed once per occurrence. -/
def irqEnterN (s : IrqState) (k : Nat) : List IrqOffer → IrqState
  | [] => s
  | offer :: rest => irqEnterN (irqEnter s k offer) k rest

/-- Return `n` times on one core, in reverse arrival order. -/
def irqLeaveN (s : IrqState) (k : Nat) : Nat → IrqState
  | 0 => s
  | n + 1 => irqLeaveN (irqLeave s k) k n

/-- A first return commutes with the remaining returns: both sides apply the
    same `irqLeave` operation `n + 1` times to the starting state. -/
theorem irqLeaveN_leave (s : IrqState) (k : Nat) (n : Nat) :
    irqLeaveN (irqLeave s k) k n = irqLeave (irqLeaveN s k n) k := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
      change irqLeaveN (irqLeave (irqLeave s k) k) k n =
        irqLeave (irqLeaveN (irqLeave s k) k n) k
      exact ih (irqLeave s k)

/-- **Nested frames are restored bit for bit.** A stack of `n` preempted
    contexts returns to the exact state before the first acceptance: every
    saved frame, mask, floor and NMI state comes back unchanged. -/
def IrqVerschachteltRahmenAussage : Prop :=
  ∀ (s : IrqState) (k : Nat) (offers : List IrqOffer),
    irqLeaveN (irqEnterN s k offers) k offers.length = s

/-- Induction on the number of nested acceptances. The last entered frame is
    the first returned, and `irqEnterLeave` undoes exactly that innermost pair. -/
theorem irqVerschachteltRahmen : IrqVerschachteltRahmenAussage := by
  intro s k offers
  induction offers generalizing s with
  | nil => rfl
  | cons offer rest ih =>
      change irqLeaveN (irqLeave (irqEnterN (irqEnter s k offer) k rest) k) k rest.length = s
      rw [irqLeaveN_leave]
      rw [ih (irqEnter s k offer)]
      exact irqEnterLeave s k offer

end Gabbro.Core.Ast.LowLevel
