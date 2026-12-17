module

public import Core.Trusted.Proofs.K3.M1.PBig.Big.Code
public import Core.Trusted.Proofs.K3.M1.PBig.Big.Inv
public import Core.Trusted.Proofs.K3.M1.PBig.Big.Index3
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-!
  Register and instruction conditions at the low addresses of `p_big` (body offsets
  `0` to `24`): at an allocation the size register holds `0` or `512`, at the branch
  the register is nonzero and the target is two addresses on, and no jump, join,
  lock, preempt or stop stands there. These are the premises the acting-step
  existence lemma of `BigNV/Advance.lean` reads at those addresses.
-/

/-- The instruction conditions of `p_big` at body offsets `0` to `24`. -/
theorem pBig_cond_low {M : CodeModel} (hM : M.elaborate = elaborateText) {u : CSys}
    (hu : PBigInv u) (hpc26 : (u.ctl 0).pc ≤ pBigBase + 24) :
    (∀ k sz lb kd pu ly ex, (M.code p_big).instr (u.ctl 0).pc =
        some (.alloc k sz lb kd pu ly ex) →
      (((u.ctl 0).atJoin (M.code p_big)).reg sz = 0 ∨
        ((u.ctl 0).atJoin (M.code p_big)).reg sz = 512)) ∧
    (∀ k st sz lb kd pu ly ex, (M.code p_big).instr (u.ctl 0).pc =
        some (.allocS k st sz lb kd pu ly ex) →
      (((u.ctl 0).atJoin (M.code p_big)).reg sz = 0 ∨
        ((u.ctl 0).atJoin (M.code p_big)).reg sz = 512)) ∧
    (∀ k st pg lb pu, (M.code p_big).instr (u.ctl 0).pc =
        some (.allocP k st pg lb pu) →
      (((u.ctl 0).atJoin (M.code p_big)).reg pg = 0 ∨
        ((u.ctl 0).atJoin (M.code p_big)).reg pg = 1)) ∧
    (∀ r t, (M.code p_big).instr (u.ctl 0).pc = some (.branch r t) →
      ((u.ctl 0).atJoin (M.code p_big)).reg r ≠ 0 ∧ t = (u.ctl 0).pc + 2 ∧
        (u.ctl 0).pc = pBigBase + 1) ∧
    (∀ lk rk, (M.code p_big).instr (u.ctl 0).pc = some (.lock lk rk) →
      (u.ctl 0).pc = pBigBase + 96) ∧
    (∀ t, (M.code p_big).instr (u.ctl 0).pc ≠ some (.jump t)) ∧
    (∀ r, (M.code p_big).instr (u.ctl 0).pc ≠ some (.join r)) ∧
    (∀ r, (M.code p_big).instr (u.ctl 0).pc ≠ some (.preempt r)) ∧
    ((M.code p_big).instr (u.ctl 0).pc ≠ some .stop) ∧
    ((u.ctl 0).pc = pBigBase + 1 →
      ∃ r t, (M.code p_big).instr (u.ctl 0).pc = some (.branch r t)) := by
  have hb : pBigBase = 6 := pBigBase_eq
  have h1 := hu.pcRange.1
  rw [hb] at h1 hpc26
  interval_cases hpcE : (u.ctl 0).pc
  · have hpcE' : (u.ctl 0).pc = pBigBase + 0 := by omega
    have hs : pBigS[0]? = some (.const (.num 5) 1) := by
      rw [pBigS_branch (show (0 : Nat) < 4 by omega)]
      simp only [pBigBranchSeg, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr (pBigBase + 0) = some (.const 5 1) := by
      have hh := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hh
      exact hh
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
      | (repeat' intro x; rw [hpcE', hi] at x; cases x)
      | (intro h1c; exfalso; omega)
      | (intro h1c; exact ⟨5, 9, by rw [hpcE']; exact hi⟩)
  · have hpcE' : (u.ctl 0).pc = pBigBase + 1 := by omega
    have hs : pBigS[1]? = some (.branch (.num 5) 9) := by
      rw [pBigS_branch (show (1 : Nat) < 4 by omega)]
      simp only [pBigBranchSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr (pBigBase + 1) = some (.branch 5 9) := by
      have hh := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hh
      exact hh
    have hr5 : ((u.ctl 0).atJoin (M.code p_big)).reg 5 = 1 :=
      hu.regVals.2.2.2 (Or.inl hpcE')
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
      | (repeat' intro x; rw [hpcE', hi] at x; cases x)
      | (intro h1c; exfalso; omega)
      | (intro h1c; exact ⟨5, 9, by rw [hpcE']; exact hi⟩)
    refine ⟨by omega, by omega, hpcE'⟩
  · have hpcE' : (u.ctl 0).pc = pBigBase + 2 := by omega
    have hs : pBigS[2]? = some (.arith .div (.num 6) (.num 5) (.num 5)) := by
      rw [pBigS_branch (show (2 : Nat) < 4 by omega)]
      simp only [pBigBranchSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr (pBigBase + 2) = some (.arith .div 6 5 5) := by
      have hh := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hh
      exact hh
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
      | (repeat' intro x; rw [hpcE', hi] at x; cases x)
      | (intro h1c; exfalso; omega)
      | (intro h1c; exact ⟨5, 9, by rw [hpcE']; exact hi⟩)
  · have hpcE' : (u.ctl 0).pc = pBigBase + 3 := by omega
    have hs : pBigS[3]? = some (.arith .add (.num 6) (.num 5) (.num 5)) := by
      rw [pBigS_branch (show (3 : Nat) < 4 by omega)]
      simp only [pBigBranchSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr (pBigBase + 3) = some (.arith .add 6 5 5) := by
      have hh := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hh
      exact hh
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
      | (repeat' intro x; rw [hpcE', hi] at x; cases x)
      | (intro h1c; exfalso; omega)
      | (intro h1c; exact ⟨5, 9, by rw [hpcE']; exact hi⟩)
  · have hpcE' : (u.ctl 0).pc = pBigBase + 4 := by omega
    have hs : pBigS[4]? = some (.const (.num 0) 512) := by
      rw [pBigS_cryptoWrap (show (0 : Nat) < 9 by omega)]
      simp only [pBigCryptoWrapSeg, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr (pBigBase + 4) = some (.const 0 512) := by
      have hh := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hh
      exact hh
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
      | (repeat' intro x; rw [hpcE', hi] at x; cases x)
      | (intro h1c; exfalso; omega)
      | (intro h1c; exact ⟨5, 9, by rw [hpcE']; exact hi⟩)
  · have hpcE' : (u.ctl 0).pc = pBigBase + 5 := by omega
    have hs : pBigS[5]? = some (.alloc (.num 1) (.num 0) 0 1 3 false) := by
      rw [pBigS_cryptoWrap (show (1 : Nat) < 9 by omega)]
      simp only [pBigCryptoWrapSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr (pBigBase + 5) =
        some (.alloc 1 0 0 1 3 (fun _ => some (0, 1)) false) := by
      have hh := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hh
      exact hh
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
      | (repeat' intro x; rw [hpcE', hi] at x; cases x)
      | (intro h1c; exfalso; omega)
      | (intro h1c; exact ⟨5, 9, by rw [hpcE']; exact hi⟩)
    exact Or.inr (hu.reg0.2.1 (by omega))
  · have hpcE' : (u.ctl 0).pc = pBigBase + 6 := by omega
    have hs : pBigS[6]? = some (.alloc (.num 2) (.num 0) 0 2 0 false) := by
      rw [pBigS_cryptoWrap (show (2 : Nat) < 9 by omega)]
      simp only [pBigCryptoWrapSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr (pBigBase + 6) =
        some (.alloc 2 0 0 2 0 (fun _ => some (0, 1)) false) := by
      have hh := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hh
      exact hh
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
      | (repeat' intro x; rw [hpcE', hi] at x; cases x)
      | (intro h1c; exfalso; omega)
      | (intro h1c; exact ⟨5, 9, by rw [hpcE']; exact hi⟩)
    exact Or.inr (hu.reg0.2.1 (by omega))
  · have hpcE' : (u.ctl 0).pc = pBigBase + 7 := by omega
    have hs : pBigS[7]? = some (.alloc (.num 3) (.num 0) 0 0 0 false) := by
      rw [pBigS_cryptoWrap (show (3 : Nat) < 9 by omega)]
      simp only [pBigCryptoWrapSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr (pBigBase + 7) =
        some (.alloc 3 0 0 0 0 (fun _ => some (0, 1)) false) := by
      have hh := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hh
      exact hh
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
      | (repeat' intro x; rw [hpcE', hi] at x; cases x)
      | (intro h1c; exfalso; omega)
      | (intro h1c; exact ⟨5, 9, by rw [hpcE']; exact hi⟩)
    exact Or.inr (hu.reg0.2.1 (by omega))
  · have hpcE' : (u.ctl 0).pc = pBigBase + 8 := by omega
    have hs : pBigS[8]? = some (.crypto (.num 1) (some (.num 2)) 3 none) := by
      rw [pBigS_cryptoWrap (show (4 : Nat) < 9 by omega)]
      simp only [pBigCryptoWrapSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr (pBigBase + 8) = some (.crypto 1 (some 2) 3 none) := by
      have hh := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hh
      exact hh
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
      | (repeat' intro x; rw [hpcE', hi] at x; cases x)
      | (intro h1c; exfalso; omega)
      | (intro h1c; exact ⟨5, 9, by rw [hpcE']; exact hi⟩)
  · have hpcE' : (u.ctl 0).pc = pBigBase + 9 := by omega
    have hs : pBigS[9]? = some (.wrap (.num 1) (.num 3)) := by
      rw [pBigS_cryptoWrap (show (5 : Nat) < 9 by omega)]
      simp only [pBigCryptoWrapSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr (pBigBase + 9) = some (.wrap 1 3) := by
      have hh := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hh
      exact hh
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
      | (repeat' intro x; rw [hpcE', hi] at x; cases x)
      | (intro h1c; exfalso; omega)
      | (intro h1c; exact ⟨5, 9, by rw [hpcE']; exact hi⟩)
  · have hpcE' : (u.ctl 0).pc = pBigBase + 10 := by omega
    have hs : pBigS[10]? = some (.free (.num 1)) := by
      rw [pBigS_cryptoWrap (show (6 : Nat) < 9 by omega)]
      simp only [pBigCryptoWrapSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr (pBigBase + 10) = some (.free 1) := by
      have hh := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hh
      exact hh
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
      | (repeat' intro x; rw [hpcE', hi] at x; cases x)
      | (intro h1c; exfalso; omega)
      | (intro h1c; exact ⟨5, 9, by rw [hpcE']; exact hi⟩)
  · have hpcE' : (u.ctl 0).pc = pBigBase + 11 := by omega
    have hs : pBigS[11]? = some (.free (.num 2)) := by
      rw [pBigS_cryptoWrap (show (7 : Nat) < 9 by omega)]
      simp only [pBigCryptoWrapSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr (pBigBase + 11) = some (.free 2) := by
      have hh := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hh
      exact hh
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
      | (repeat' intro x; rw [hpcE', hi] at x; cases x)
      | (intro h1c; exfalso; omega)
      | (intro h1c; exact ⟨5, 9, by rw [hpcE']; exact hi⟩)
  · have hpcE' : (u.ctl 0).pc = pBigBase + 12 := by omega
    have hs : pBigS[12]? = some (.free (.num 3)) := by
      rw [pBigS_cryptoWrap (show (8 : Nat) < 9 by omega)]
      simp only [pBigCryptoWrapSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr (pBigBase + 12) = some (.free 3) := by
      have hh := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hh
      exact hh
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
      | (repeat' intro x; rw [hpcE', hi] at x; cases x)
      | (intro h1c; exfalso; omega)
      | (intro h1c; exact ⟨5, 9, by rw [hpcE']; exact hi⟩)
  · have hpcE' : (u.ctl 0).pc = pBigBase + 13 := by omega
    have hs : pBigS[13]? = some (.const (.num 0) 512) := by
      rw [pBigS_allocFree1 (show (0 : Nat) < 3 by omega)]
      simp only [pBigAllocFreeSeg, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr (pBigBase + 13) = some (.const 0 512) := by
      have hh := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hh
      exact hh
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
      | (repeat' intro x; rw [hpcE', hi] at x; cases x)
      | (intro h1c; exfalso; omega)
      | (intro h1c; exact ⟨5, 9, by rw [hpcE']; exact hi⟩)
  · have hpcE' : (u.ctl 0).pc = pBigBase + 14 := by omega
    have hs : pBigS[14]? = some (.alloc (.num 1) (.num 0) 0 0 0 false) := by
      rw [pBigS_allocFree1 (show (1 : Nat) < 3 by omega)]
      simp only [pBigAllocFreeSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr (pBigBase + 14) =
        some (.alloc 1 0 0 0 0 (fun _ => some (0, 1)) false) := by
      have hh := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hh
      exact hh
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
      | (repeat' intro x; rw [hpcE', hi] at x; cases x)
      | (intro h1c; exfalso; omega)
      | (intro h1c; exact ⟨5, 9, by rw [hpcE']; exact hi⟩)
    exact Or.inr (hu.reg0.2.1 (by omega))
  · have hpcE' : (u.ctl 0).pc = pBigBase + 15 := by omega
    have hs : pBigS[15]? = some (.free (.num 1)) := by
      rw [pBigS_allocFree1 (show (2 : Nat) < 3 by omega)]
      simp only [pBigAllocFreeSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr (pBigBase + 15) = some (.free 1) := by
      have hh := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hh
      exact hh
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
      | (repeat' intro x; rw [hpcE', hi] at x; cases x)
      | (intro h1c; exfalso; omega)
      | (intro h1c; exact ⟨5, 9, by rw [hpcE']; exact hi⟩)
  · have hpcE' : (u.ctl 0).pc = pBigBase + 16 := by omega
    have hs : pBigS[16]? = some (.const (.num 0) 0) := by
      rw [pBigS_allocFail (show (0 : Nat) < 2 by omega)]
      simp only [pBigAllocFailSeg, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr (pBigBase + 16) = some (.const 0 0) := by
      have hh := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hh
      exact hh
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
      | (repeat' intro x; rw [hpcE', hi] at x; cases x)
      | (intro h1c; exfalso; omega)
      | (intro h1c; exact ⟨5, 9, by rw [hpcE']; exact hi⟩)
  · have hpcE' : (u.ctl 0).pc = pBigBase + 17 := by omega
    have hs : pBigS[17]? = some (.alloc (.num 1) (.num 0) 0 0 0 false) := by
      rw [pBigS_allocFail (show (1 : Nat) < 2 by omega)]
      simp only [pBigAllocFailSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr (pBigBase + 17) =
        some (.alloc 1 0 0 0 0 (fun _ => some (0, 1)) false) := by
      have hh := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hh
      exact hh
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
      | (repeat' intro x; rw [hpcE', hi] at x; cases x)
      | (intro h1c; exfalso; omega)
      | (intro h1c; exact ⟨5, 9, by rw [hpcE']; exact hi⟩)
    exact Or.inl (hu.reg0.1 (by omega))
  · have hpcE' : (u.ctl 0).pc = pBigBase + 18 := by omega
    have hs : pBigS[18]? = some (.const (.num 0) 512) := by
      rw [pBigS_access (show (0 : Nat) < 7 by omega)]
      simp only [pBigAccessSeg, allocPairBody, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr (pBigBase + 18) = some (.const 0 512) := by
      have hh := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hh
      exact hh
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
      | (repeat' intro x; rw [hpcE', hi] at x; cases x)
      | (intro h1c; exfalso; omega)
      | (intro h1c; exact ⟨5, 9, by rw [hpcE']; exact hi⟩)
  · have hpcE' : (u.ctl 0).pc = pBigBase + 19 := by omega
    have hs : pBigS[19]? = some (.alloc (.num 1) (.num 0) 0 0 0 false) := by
      rw [pBigS_access (show (1 : Nat) < 7 by omega)]
      simp only [pBigAccessSeg, allocPairBody, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr (pBigBase + 19) =
        some (.alloc 1 0 0 0 0 (fun _ => some (0, 1)) false) := by
      have hh := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hh
      exact hh
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
      | (repeat' intro x; rw [hpcE', hi] at x; cases x)
      | (intro h1c; exfalso; omega)
      | (intro h1c; exact ⟨5, 9, by rw [hpcE']; exact hi⟩)
    exact Or.inr (hu.reg0.2.1 (by omega))
  · have hpcE' : (u.ctl 0).pc = pBigBase + 20 := by omega
    have hs : pBigS[20]? = some (.const (.num 2) 7) := by
      rw [pBigS_access (show (2 : Nat) < 7 by omega)]
      simp only [pBigAccessSeg, allocPairBody, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr (pBigBase + 20) = some (.const 2 7) := by
      have hh := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hh
      exact hh
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
      | (repeat' intro x; rw [hpcE', hi] at x; cases x)
      | (intro h1c; exfalso; omega)
      | (intro h1c; exact ⟨5, 9, by rw [hpcE']; exact hi⟩)
  · have hpcE' : (u.ctl 0).pc = pBigBase + 21 := by omega
    have hs : pBigS[21]? = some (.const (.num 3) 0) := by
      rw [pBigS_access (show (3 : Nat) < 7 by omega)]
      simp only [pBigAccessSeg, allocPairBody, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr (pBigBase + 21) = some (.const 3 0) := by
      have hh := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hh
      exact hh
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
      | (repeat' intro x; rw [hpcE', hi] at x; cases x)
      | (intro h1c; exfalso; omega)
      | (intro h1c; exact ⟨5, 9, by rw [hpcE']; exact hi⟩)
  · have hpcE' : (u.ctl 0).pc = pBigBase + 22 := by omega
    have hs : pBigS[22]? = some (.store (.num 1) (.num 3) (.num 2) .sc 0 1 none) := by
      rw [pBigS_access (show (4 : Nat) < 7 by omega)]
      simp only [pBigAccessSeg, allocPairBody, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr (pBigBase + 22) = some (.store 1 3 2 .sc 0 1 none) := by
      have hh := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hh
      exact hh
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
      | (repeat' intro x; rw [hpcE', hi] at x; cases x)
      | (intro h1c; exfalso; omega)
      | (intro h1c; exact ⟨5, 9, by rw [hpcE']; exact hi⟩)
  · have hpcE' : (u.ctl 0).pc = pBigBase + 23 := by omega
    have hs : pBigS[23]? = some (.load (.num 3) (.num 1) (.num 3) .sc 0 1) := by
      rw [pBigS_access (show (5 : Nat) < 7 by omega)]
      simp only [pBigAccessSeg, allocPairBody, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr (pBigBase + 23) = some (.load 3 1 3 .sc 0 1) := by
      have hh := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hh
      exact hh
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
      | (repeat' intro x; rw [hpcE', hi] at x; cases x)
      | (intro h1c; exfalso; omega)
      | (intro h1c; exact ⟨5, 9, by rw [hpcE']; exact hi⟩)
  · have hpcE' : (u.ctl 0).pc = pBigBase + 24 := by omega
    have hs : pBigS[24]? = some (.free (.num 1)) := by
      rw [pBigS_access (show (6 : Nat) < 7 by omega)]
      simp only [pBigAccessSeg, allocPairBody, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr (pBigBase + 24) = some (.free 1) := by
      have hh := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hh
      exact hh
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
      | (repeat' intro x; rw [hpcE', hi] at x; cases x)
      | (intro h1c; exfalso; omega)
      | (intro h1c; exact ⟨5, 9, by rw [hpcE']; exact hi⟩)

end Gabbro.Core.Goal.M1
