module
public import Core.Trusted.Proofs.K3.M1.Big.SegA2
import Mathlib.Tactic.IntervalCases
@[expose] public section
namespace Gabbro.Core.Goal.M1
open Gabbro.Core.Ref
open Gabbro.Core.Goal
/-- Act classification at program counter `6` of `p_big`: the add. -/
theorem act_branch6 {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d cell w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : (u.ctl 0).pc = 6)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  rw [pBig_code_eq hM] at hinstr hexec
  rw [hpc] at hinstr
  have hs : pBigS[3]? = some (.arith .add (.num 6) (.num 5) (.num 5)) := by
    rw [pBigS_branch (show (3 : Nat) < 4 by omega)]
    simp only [pBigBranchSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
  have hi : (elaborateText p_big).instr 6 = some (.arith .add 6 5 5) := by
    have hh := pBig_instr_at hM hs
    simp only [pBig_code_eq hM, elaborateStmt, elaborateOperand] at hh
    exact hh
  rw [hi] at hinstr
  simp only [Option.some.injEq] at hinstr
  subst hinstr
  cases hexec
  have hpcnew : (((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
      (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel
      (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5))
      (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next).pc = (u.ctl 0).pc + 1 := rfl
  have hlab : (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin
      (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab) = 0 := by
    have h1r : (((u.ctl 0).atJoin (elaborateText p_big))).lab 5 = 0 := (hu.labs 0 5).1
    have h2r : ((((u.ctl 0).atJoin (elaborateText p_big)))).ctlLab = 0 :=
      ctlLab_eq_zero_of_all_zero
        (fun e he => (hu.labs 0 0).2.2.2 e (atJoin_ctl_subset he))
    rw [h1r, h2r, joinLabel_zero_zero, joinLabel_zero_zero]
  refine ⟨?_, fun st hst => by cases hst⟩
  refine inv_setStep hu rfl rfl hlab ?_ ?_
  · show (u.ctl 0).pc ≤ (((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl
      0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel
      (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText
      p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next).pc
    omega
  · unfold PBigPhase
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_⟩
      · show ∀ c, u.ref.ended c = decide (c = 0 ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6
          (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin
          (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab
          5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText
          p_big))).ctlLab)).next.pc = 112)
        exact ended_convert hu.ended (by omega) (by omega)
      · refine ⟨?_, ?_, fun c' hc' => ?_⟩
        · show 3 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
            (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel
            (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText
            p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc
          omega
        · show ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
            (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel
            (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText
            p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ≤ 112
          omega
        · change ((upd u.ctl 0 ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl
            0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5))
            (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin
            (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next) c').pc =
            3
          rw [updAtOther _ _ hc']
          exact hu.pcRange.2.2 c' hc'
      · show ∀ c, u.ref.dom c = if c = 0 then (if ((((u.ctl 0).atJoin (elaborateText p_big))).set 6
          (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin
          (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab
          5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText
          p_big))).ctlLab)).next.pc ≤ 106 then 0 else if ((((u.ctl 0).atJoin (elaborateText p_big))).set 6
          (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin
          (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab
          5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText
          p_big))).ctlLab)).next.pc ≤ 107 then 1 else 0) else 0
        exact dom_convert hu.dom (by omega) (by omega)
      · intro h
        have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
            (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel
            (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText
            p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ≤ 7) := h
        show ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
            (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel
            (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText
            p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.reg 0 = 0
        change upd (((u.ctl 0).atJoin (elaborateText p_big)).reg) 6 ((ArithOp.add.eval (((u.ctl 0).atJoin
            (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5))) 0 = 0
        rw [updAtOther _ _ (by omega)]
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
      · refine ⟨?_, ?_, ?_⟩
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
            0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5))
            (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText
            p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl
            0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText
            p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin
            (elaborateText p_big))).ctlLab)).next.pc ≤ 34 ∨ 41 ≤ ((((u.ctl 0).atJoin (elaborateText
            p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl
            0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText
            p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin
            (elaborateText p_big))).ctlLab)).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6
            (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin
            (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText
            p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin
            (elaborateText p_big))).ctlLab)).next.pc ≤ 43 ∨ 47 ≤ ((((u.ctl 0).atJoin (elaborateText
            p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl
            0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText
            p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin
            (elaborateText p_big))).ctlLab)).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6
            (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin
            (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText
            p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin
            (elaborateText p_big))).ctlLab)).next.pc ≤ 50 ∨ 54 ≤ ((((u.ctl 0).atJoin (elaborateText
            p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl
            0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText
            p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin
            (elaborateText p_big))).ctlLab)).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6
            (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin
            (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText
            p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin
            (elaborateText p_big))).ctlLab)).next.pc ≤ 57 ∨ 61 ≤ ((((u.ctl 0).atJoin (elaborateText
            p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl
            0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText
            p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin
            (elaborateText p_big))).ctlLab)).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6
            (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin
            (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText
            p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin
            (elaborateText p_big))).ctlLab)).next.pc ≤ 63 ∨ 67 ≤ ((((u.ctl 0).atJoin (elaborateText
            p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl
            0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText
            p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin
            (elaborateText p_big))).ctlLab)).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6
            (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin
            (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText
            p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin
            (elaborateText p_big))).ctlLab)).next.pc ≤ 69 ∨ 83 ≤ ((((u.ctl 0).atJoin (elaborateText
            p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl
            0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText
            p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin
            (elaborateText p_big))).ctlLab)).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6
            (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin
            (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText
            p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin
            (elaborateText p_big))).ctlLab)).next.pc ≤ 88 ∨ 96 ≤ ((((u.ctl 0).atJoin (elaborateText
            p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl
            0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText
            p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin
            (elaborateText p_big))).ctlLab)).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6
            (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin
            (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText
            p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin
            (elaborateText p_big))).ctlLab)).next.pc ≤ 97) := h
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
            0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5))
            (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText
            p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl
            0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText
            p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin
            (elaborateText p_big))).ctlLab)).next.pc ≤ 33 ∨ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6
            (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin
            (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText
            p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin
            (elaborateText p_big))).ctlLab)).next.pc = 42 ∨ 48 ≤ ((((u.ctl 0).atJoin (elaborateText
            p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl
            0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText
            p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin
            (elaborateText p_big))).ctlLab)).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6
            (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin
            (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText
            p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin
            (elaborateText p_big))).ctlLab)).next.pc ≤ 49 ∨ 55 ≤ ((((u.ctl 0).atJoin (elaborateText
            p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl
            0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText
            p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin
            (elaborateText p_big))).ctlLab)).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6
            (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin
            (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText
            p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin
            (elaborateText p_big))).ctlLab)).next.pc ≤ 56 ∨ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6
            (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin
            (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText
            p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin
            (elaborateText p_big))).ctlLab)).next.pc = 62 ∨ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6
            (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin
            (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText
            p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin
            (elaborateText p_big))).ctlLab)).next.pc = 68 ∨ 84 ≤ ((((u.ctl 0).atJoin (elaborateText
            p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl
            0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText
            p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin
            (elaborateText p_big))).ctlLab)).next.pc ∧ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6
            (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin
            (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText
            p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin
            (elaborateText p_big))).ctlLab)).next.pc ≤ 86) := h
          exact absurd h2 (by omega)
        · intro h
          change (((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval
            (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg
            5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin
            (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc = 73 ∨
            ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
            (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel
            (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText
            p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc = 77) at h
            exact absurd h (by omega)
      · intro h
        have h2 : (((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
            (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel
            (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText
            p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc = 4 ∨ ((((u.ctl
            0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText
            p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl
            0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5))
            (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc = 105) := h
        exact absurd h (by omega)
      · intro h
        change (((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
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
          (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ≤ 87) at
          h
        exact absurd h2 (by omega)
      · intro h
        change (9 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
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
          (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ≤ 97) at
          h
        exact absurd h2 (by omega)
      · intro h
        change (82 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
          (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel
          (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText
          p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ∧ ((((u.ctl 0).atJoin
          (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)
          (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin
          (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin
          (elaborateText p_big))).ctlLab)).next.pc ≤ 88) at h
        exact absurd h2 (by omega)
      · intro h
        change (10 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
          (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel
          (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText
          p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ∧ ((((u.ctl 0).atJoin
          (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)
          (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin
          (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin
          (elaborateText p_big))).ctlLab)).next.pc ≤ 14) at h
        exact absurd h2 (by omega)
      · intro h
        change (11 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
          (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel
          (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText
          p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ∧ ((((u.ctl 0).atJoin
          (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)
          (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin
          (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin
          (elaborateText p_big))).ctlLab)).next.pc ≤ 15) at h
        exact absurd h2 (by omega)
      · refine ⟨?_, ?_, ?_, ?_⟩
        · intro h
          change (10 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
              (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel
              (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText
              p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ∧ ((((u.ctl
              0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText
              p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl
              0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5))
              (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ≤ 13) at h
          exact absurd h2 (by omega)
        · intro h
          change (11 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
              (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel
              (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText
              p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ∧ ((((u.ctl
              0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText
              p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl
              0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5))
              (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ≤ 13) at h
          exact absurd h2 (by omega)
        · intro h
          change (11 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
              (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel
              (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText
              p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ∧ ((((u.ctl
              0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText
              p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl
              0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5))
              (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ≤ 14) at h
          exact absurd h2 (by omega)
        · intro h
          change (82 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
              (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel
              (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText
              p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ∧ ((((u.ctl
              0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText
              p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl
              0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5))
              (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ≤ 87) at h
          exact absurd h2 (by omega)
      · refine ⟨?_, ?_⟩
        · intro h
          change ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval
            (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg
            5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin
            (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc = 86
            at h
          exact absurd h (by omega)
        · have h2 : ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
            (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel
            (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText
            p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc = 11 := h
            exact absurd h2 (by omega)
      · intro h
        have h2 : (103 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval
          (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5))
          (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin
          (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc) := h
               exact absurd h2 (by omega)
      · intro h
        exact hu.askedCount (by omega)
      · intro h
        have h2 : (87 ≤ ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval
          (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5))
          (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin
          (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ∧
          ((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
          (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel
          (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText
          p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ≤ 89) := h
          exact absurd h2 (by omega)
      · show ∀ x ∈ u.ref.noncesSeen, ∀ cell, u.ref.cells x.1.1 = some cell →
          x.1.2 < cell.gen ∨ cell.state ≠ .live ∨
            (x.1 = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧ (((((u.ctl 0).atJoin (elaborateText
                p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl
                0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin
                (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl
                0).atJoin (elaborateText p_big))).ctlLab)).next.pc = 12 ∨ ((((u.ctl 0).atJoin (elaborateText
                p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl
                0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin
                (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl
                0).atJoin (elaborateText p_big))).ctlLab)).next.pc = 13))
        exact noncesStrict_convert hu.noncesStrict (by omega) (by omega)
      · show ∀ x ∈ u.ref.keysUsed, ∀ cell, u.ref.cells x.1 = some cell →
          x.2 < cell.gen ∨ cell.state ≠ .live ∨
            (x = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧ (((((u.ctl 0).atJoin (elaborateText
                p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl
                0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin
                (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl
                0).atJoin (elaborateText p_big))).ctlLab)).next.pc = 12 ∨ ((((u.ctl 0).atJoin (elaborateText
                p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl
                0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin
                (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl
                0).atJoin (elaborateText p_big))).ctlLab)).next.pc = 13 ∨ ((((u.ctl 0).atJoin (elaborateText
                p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl
                0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin
                (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl
                0).atJoin (elaborateText p_big))).ctlLab)).next.pc = 97))
        exact keysUsedStrict_convert hu.keysUsedStrict (by omega) (by omega)
      · show ∀ x ∈ u.ref.keysOnce, ∀ cell, u.ref.cells x.1 = some cell →
          x.2 < cell.gen ∨ cell.state ≠ .live ∨
            (x = (((u.ctl 0).cap 1).loc, ((u.ctl 0).cap 1).gen) ∧ ((((u.ctl 0).atJoin (elaborateText
                p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl
                0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin
                (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl
                0).atJoin (elaborateText p_big))).ctlLab)).next.pc = 97)
        exact keysOnceStrict_convert hu.keysOnceStrict (by omega) (by omega)
      · show (((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
          (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel
          (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText
          p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ≤ 99 → u.ref.ticket 0 0
          = none) ∧ (((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
          (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel
          (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText
          p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ≤ 99 → u.ref.nextTicket
          0 = u.ref.serving 0) ∧
          (((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
              (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel
              (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText
              p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc = 100 →
              u.ref.ticket 0 0 = some (u.ref.serving 0)) ∧ (101 ≤ ((((u.ctl 0).atJoin (elaborateText
              p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl
              0).atJoin (elaborateText p_big)).reg 5)) (joinLabel (joinLabel (((u.ctl 0).atJoin
              (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText p_big)).lab 5)) (((u.ctl
              0).atJoin (elaborateText p_big))).ctlLab)).next.pc → u.ref.ticket 0 0 = none) ∧
          (((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval (((u.ctl 0).atJoin
              (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg 5)) (joinLabel
              (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin (elaborateText
              p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc = 101 → u.ref.locks
              0 = some (0, 0)) ∧ (((((u.ctl 0).atJoin (elaborateText p_big))).set 6 (ArithOp.add.eval
              (((u.ctl 0).atJoin (elaborateText p_big)).reg 5) (((u.ctl 0).atJoin (elaborateText p_big)).reg
              5)) (joinLabel (joinLabel (((u.ctl 0).atJoin (elaborateText p_big)).lab 5) (((u.ctl 0).atJoin
              (elaborateText p_big)).lab 5)) (((u.ctl 0).atJoin (elaborateText p_big))).ctlLab)).next.pc ≠
              101 → u.ref.locks 0 = none)
        exact ticket_convert hu.ticketLocks (by omega) (by omega) (by omega) (by omega)
/-- Act classification at the branch segment of `p_big`. -/
theorem act_branch {M : CodeModel} (hM : M.elaborate = elaborateText) {h : Hw} {u : CSys}
    {c : Ctx} {i : Instr} {r : Option Step} {l : Ctl} {d cell w : Nat} {rd : Bool}
    {tl : List (Ctx × Nat)} (hu : PBigInv u) (hc0 : c = 0)
    (hpc : 3 ≤ (u.ctl 0).pc ∧ (u.ctl 0).pc ≤ 6)
    (hinstr : (M.code p_big).instr (u.ctl c).pc = some i)
    (hexec : Exec h u.ref c (((u.ctl c).atJoin (M.code p_big))) d tl i r l) :
    PBigInv ⟨Step.apply (applyOpt u.ref r) (.tick c d rd), upd u.ctl c l, upd u.uarch c w,
      u.timeline ++ [(c, (applyOpt u.ref r).dom c, d)]⟩ ∧
    (∀ st, r = some st → PBigForm u.ref st) := by
  subst hc0
  obtain ⟨hpc1, hpc2⟩ := hpc
  interval_cases h : (u.ctl 0).pc
  · exact act_branch3 hM hu rfl h hinstr hexec
  · exact act_branch4 hM hu rfl h hinstr hexec
  · exact act_branch5 hM hu rfl h hinstr hexec
  · exact act_branch6 hM hu rfl h hinstr hexec
end Gabbro.Core.Goal.M1
