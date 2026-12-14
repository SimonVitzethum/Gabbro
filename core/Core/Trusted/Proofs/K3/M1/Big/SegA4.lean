module
public import Core.Trusted.Proofs.K3.M1.Big.SegA3
@[expose] public section
namespace Gabbro.Core.Goal.M1
open Gabbro.Core.Ref
open Gabbro.Core.Goal
/-- The phase bundle at program counter `6` of `p_big` after its segment step. -/
theorem phase_branch6 {u : CSys} {d w : Nat} {rd : Bool} (hu : PBigInv u)
    (hpc : (u.ctl 0).pc = 6)
    (hpcnew : (((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel
        (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5))
        (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next).pc = (u.ctl 0).pc + 1) :
    PBigPhase ⟨Step.apply u.ref (.tick 0 d rd), upd u.ctl 0 ((((u.ctl 0).atJoin (elaborateText p_big))).set 6
        (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText
        p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl
        0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next,
        upd u.uarch 0 w,
      u.timeline ++ [(0, u.ref.dom 0, d)]⟩ := by
  unfold PBigPhase
  repeat' apply And.intro
  · show ∀ c, u.ref.ended c = decide (c = 0 ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6
      (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText
      p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl
      0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc =
      112)
    exact ended_convert hu.ended (by omega) (by omega)
  · show 3 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
      (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel
      (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5))
      (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc
    omega
  · show ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
      (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel
      (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5))
      (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ≤ 112
    omega
  · intro c' hc'
    change ((upd u.ctl 0 ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl
        0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel
        (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText
        p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next) c').pc = 3
    rw [updAtOther _ _ hc']
    exact hu.pcRange.2.2 c' hc'
  · show ∀ c, u.ref.dom c = if c = 0 then (if ((((u.ctl 0).atJoin (elaborateText p_big))).set 6
      (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText
      p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl
      0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ≤
      106 then 0 else if ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl
      0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel
      (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText
      p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ≤ 107 then 1 else 0) else 0
    exact dom_convert hu.dom (by omega) (by omega)
  · intro h
    have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel
        (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5))
        (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ≤ 7) := h
    show ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel
        (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5))
        (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.reg 0 = 0
    change upd (((u.ctl 0).atJoin (elaborateText p_big)).reg) 6 ((ArithOp.add.eval (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5))) 0 = 0
    rw [updAtOther _ _ (show (0 : Nat) ≠ 6 by omega)]
    exact hu.reg0.1 (by omega)
  · intro h
    have h2 : (8 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
      (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel
      (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText
      p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ∧ ((((u.ctl 0).atJoin
      (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)
      (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin
      (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin
      (elaborateText p_big))).ctlLab)).next.pc ≤ 106) := h
    exact absurd h2 (by omega)
  · intro h
    have h2 : (107 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl
      0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5))
      (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin
      (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc) := h
    exact absurd h2 (by omega)
  · intro h
    have h2 : (24 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl
      0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5))
      (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin
      (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ∧
      ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
      (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel
      (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText
      p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ≤ 27 ∨ 31 ≤ ((((u.ctl
      0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText
      p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl
      0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl
      0).atJoin (elaborateText p_big))).ctlLab)).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText
      p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl
      0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText
      p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText
      p_big))).ctlLab)).next.pc ≤ 34 ∨ 41 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6
      (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin
      (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab
      5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText
      p_big))).ctlLab)).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval
      (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5))
      (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin
      (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ≤ 43 ∨
      47 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
      (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel
      (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText
      p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ∧ ((((u.ctl 0).atJoin
      (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)
      (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin
      (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin
      (elaborateText p_big))).ctlLab)).next.pc ≤ 50 ∨ 54 ≤ ((((u.ctl 0).atJoin (elaborateText
      p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl
      0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText
      p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText
      p_big))).ctlLab)).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval
      (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5))
      (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin
      (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ≤ 57 ∨
      61 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
      (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel
      (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText
      p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ∧ ((((u.ctl 0).atJoin
      (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)
      (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin
      (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin
      (elaborateText p_big))).ctlLab)).next.pc ≤ 63 ∨ 67 ≤ ((((u.ctl 0).atJoin (elaborateText
      p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl
      0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText
      p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText
      p_big))).ctlLab)).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval
      (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5))
      (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin
      (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ≤ 69 ∨
      83 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
      (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel
      (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText
      p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ∧ ((((u.ctl 0).atJoin
      (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)
      (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin
      (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin
      (elaborateText p_big))).ctlLab)).next.pc ≤ 88 ∨ 96 ≤ ((((u.ctl 0).atJoin (elaborateText
      p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl
      0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText
      p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText
      p_big))).ctlLab)).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval
      (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5))
      (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin
      (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ≤ 97) :=
      h
    exact absurd h2 (by omega)
  · intro h
    have h2 : (25 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl
      0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5))
      (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin
      (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ∧
      ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
      (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel
      (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText
      p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ≤ 26 ∨ 32 ≤ ((((u.ctl
      0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText
      p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl
      0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl
      0).atJoin (elaborateText p_big))).ctlLab)).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText
      p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl
      0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText
      p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText
      p_big))).ctlLab)).next.pc ≤ 33 ∨ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6
      (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin
      (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab
      5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText
      p_big))).ctlLab)).next.pc = 42 ∨ 48 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6
      (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin
      (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab
      5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText
      p_big))).ctlLab)).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval
      (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5))
      (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin
      (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ≤ 49 ∨
      55 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
      (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel
      (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText
      p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ∧ ((((u.ctl 0).atJoin
      (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)
      (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin
      (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin
      (elaborateText p_big))).ctlLab)).next.pc ≤ 56 ∨ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6
      (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin
      (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab
      5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText
      p_big))).ctlLab)).next.pc = 62 ∨ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6
      (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin
      (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab
      5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText
      p_big))).ctlLab)).next.pc = 68 ∨ 84 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6
      (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin
      (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab
      5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText
      p_big))).ctlLab)).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval
      (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5))
      (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin
      (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ≤ 86) :=
      h
    exact absurd h2 (by omega)
  · intro h
    have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel
        (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5))
        (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc = 73 ∨ ((((u.ctl 0).atJoin (elaborateText
        p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)
        (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab)).next.pc = 77) := h
    exact absurd h2 (by omega)
  · intro h
    have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel
        (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5))
        (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc = 4 ∨ ((((u.ctl 0).atJoin (elaborateText
        p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)
        (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab)).next.pc = 105) := h
    exact absurd h (by omega)
  · intro h
    have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
      (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel
      (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText
      p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc = 18 ∨ 23 ≤ ((((u.ctl
      0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText
      p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl
      0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl
      0).atJoin (elaborateText p_big))).ctlLab)).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText
      p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl
      0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText
      p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText
      p_big))).ctlLab)).next.pc ≤ 27 ∨ 30 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6
      (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin
      (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab
      5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText
      p_big))).ctlLab)).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval
      (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5))
      (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin
      (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ≤ 34 ∨
      ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
      (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel
      (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText
      p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc = 37 ∨ 40 ≤ ((((u.ctl
      0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText
      p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl
      0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl
      0).atJoin (elaborateText p_big))).ctlLab)).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText
      p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl
      0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText
      p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText
      p_big))).ctlLab)).next.pc ≤ 43 ∨ 46 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6
      (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin
      (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab
      5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText
      p_big))).ctlLab)).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval
      (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5))
      (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin
      (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ≤ 50 ∨
      53 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
      (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel
      (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText
      p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ∧ ((((u.ctl 0).atJoin
      (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)
      (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin
      (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin
      (elaborateText p_big))).ctlLab)).next.pc ≤ 57 ∨ 60 ≤ ((((u.ctl 0).atJoin (elaborateText
      p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl
      0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText
      p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText
      p_big))).ctlLab)).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval
      (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5))
      (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin
      (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ≤ 63 ∨
      66 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
      (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel
      (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText
      p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ∧ ((((u.ctl 0).atJoin
      (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)
      (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin
      (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin
      (elaborateText p_big))).ctlLab)).next.pc ≤ 69 ∨ 72 ≤ ((((u.ctl 0).atJoin (elaborateText
      p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl
      0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText
      p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText
      p_big))).ctlLab)).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval
      (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5))
      (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin
      (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ≤ 73 ∨
      76 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
      (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel
      (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText
      p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ∧ ((((u.ctl 0).atJoin
      (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)
      (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin
      (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin
      (elaborateText p_big))).ctlLab)).next.pc ≤ 78 ∨ 81 ≤ ((((u.ctl 0).atJoin (elaborateText
      p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl
      0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText
      p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText
      p_big))).ctlLab)).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval
      (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5))
      (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin
      (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ≤ 87) :=
      h
    exact absurd h2 (by omega)
  · intro h
    have h2 : (9 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
      (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel
      (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText
      p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ∧ ((((u.ctl 0).atJoin
      (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)
      (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin
      (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin
      (elaborateText p_big))).ctlLab)).next.pc ≤ 13) ∨ (94 ≤ ((((u.ctl 0).atJoin (elaborateText
      p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl
      0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText
      p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText
      p_big))).ctlLab)).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval
      (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5))
      (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin
      (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ≤ 97) :=
      h
    exact absurd h2 (by omega)
  · intro h
    have h2 : (82 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl
      0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5))
      (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin
      (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ∧
      ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
      (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel
      (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText
      p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ≤ 88) := h
    exact absurd h2 (by omega)
  · intro h
    have h2 : (10 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl
      0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5))
      (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin
      (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ∧
      ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
      (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel
      (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText
      p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ≤ 14) := h
    exact absurd h2 (by omega)
  · intro h
    have h2 : (11 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl
      0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5))
      (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin
      (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ∧
      ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
      (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel
      (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText
      p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ≤ 15) := h
    exact absurd h2 (by omega)
  · intro h
    have h2 : (10 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel
        (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5))
        (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText
        p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)
        (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab)).next.pc ≤ 13) := h
    exact absurd h2 (by omega)
  · intro h
    have h2 : (11 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel
        (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5))
        (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText
        p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)
        (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab)).next.pc ≤ 13) := h
    exact absurd h2 (by omega)
  · intro h
    have h2 : (11 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel
        (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5))
        (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText
        p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)
        (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab)).next.pc ≤ 14) := h
    exact absurd h2 (by omega)
  · intro h
    have h2 : (82 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel
        (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5))
        (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText
        p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)
        (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab)).next.pc ≤ 87) := h
    exact absurd h2 (by omega)
  · intro h
    have h2 : ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel
        (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5))
        (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc = 86 := h
    exact absurd h2 (by omega)
  · intro h
    have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel
        (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5))
        (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc = 10 ∨ ((((u.ctl 0).atJoin (elaborateText
        p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)
        (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab)).next.pc = 11) := h
    exact absurd h2 (by omega)
  · intro h
    have h2 : (103 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel
        (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5))
        (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc) := h
    exact absurd h2 (by omega)
  · intro h
    exact hu.askedCount (by omega)
  · intro h
    have h2 : (87 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel
        (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5))
        (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText
        p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)
        (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText
        p_big))).ctlLab)).next.pc ≤ 89) := h
    exact absurd h2 (by omega)
  · show ∀ x ∈ u.ref.noncesSeen, ∀ cell, u.ref.cells x.1.1 = some cell →
      x.1.2 < cell.gen ∨ cell.state ≠ .live ∨
        (x.1 = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧ (((((u.ctl 0).atJoin (elaborateText
            p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl
            0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText
            p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin
            (elaborateText p_big))).ctlLab)).next.pc = 12 ∨ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6
            (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin
            (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText
            p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin
            (elaborateText p_big))).ctlLab)).next.pc = 13))
    exact noncesStrict_convert hu.noncesStrict (by omega) (by omega)
  · show ∀ x ∈ u.ref.keysUsed, ∀ cell, u.ref.cells x.1 = some cell →
      x.2 < cell.gen ∨ cell.state ≠ .live ∨
        (x = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧ (((((u.ctl 0).atJoin (elaborateText
            p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl
            0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText
            p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin
            (elaborateText p_big))).ctlLab)).next.pc = 12 ∨ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6
            (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin
            (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText
            p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin
            (elaborateText p_big))).ctlLab)).next.pc = 13 ∨ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6
            (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin
            (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText
            p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin
            (elaborateText p_big))).ctlLab)).next.pc = 97))
    exact keysUsedStrict_convert hu.keysUsedStrict (by omega) (by omega)
  · show ∀ x ∈ u.ref.keysOnce, ∀ cell, u.ref.cells x.1 = some cell →
      x.2 < cell.gen ∨ cell.state ≠ .live ∨
        (x = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set
            6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin
            (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText
            p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin
            (elaborateText p_big))).ctlLab)).next.pc = 97)
    exact keysOnceStrict_convert hu.keysOnceStrict (by omega) (by omega)
  · intro h
    have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel
        (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5))
        (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ≤ 99) := h
    exact hu.ticketLocks.1 (by omega)
  · intro h
    have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel
        (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5))
        (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ≤ 99) := h
    exact hu.ticketLocks.2.1 (by omega)
  · intro h
    have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel
        (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5))
        (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc = 100) := h
    exact absurd h2 (by omega)
  · intro h
    have h2 : (101 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel
        (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5))
        (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc) := h
    exact absurd h2 (by omega)
  · intro h
    have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
        (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel
        (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5))
        (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc = 101) := h
    exact absurd h2 (by omega)
  · intro h
    exact hu.ticketLocks.2.2.2.2.2 (by omega)
end Gabbro.Core.Goal.M1
