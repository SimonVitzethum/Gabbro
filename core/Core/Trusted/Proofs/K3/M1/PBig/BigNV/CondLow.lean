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
  Register and instruction conditions at body offsets `0` to `12` of `p_big`: at an allocation the size
  register holds `0` or `512`, at the branch the register is nonzero and the target
  is two addresses on, and no jump, join, lock, preempt or stop stands there. These
  are the premises the acting-step existence lemma of `BigNV/Advance.lean` reads.
-/

/-- The instruction conditions of `p_big` at body offsets `0` to `12`. -/
theorem pBig_cond_low {M : CodeModel} (hM : M.elaborate = elaborateText) {u : CSys}
    (hu : PBigInv u) (hpc13 : (u.ctl 0).pc ≤ pBigBase + 12) :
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
  rw [hb] at h1 hpc13
  interval_cases hpcE : (u.ctl 0).pc
  · have hpcE' : (u.ctl 0).pc = pBigBase + 0 := by omega
    have hs : pBigS[0]? = some (.const (.num 5) 1) := by
      rw [pBigS_branch (show (0 : Nat) < 4 by omega)]
      simp only [pBigBranchSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr 6 = some (.const 5 1) := by
      have hh := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hh
      exact hh
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
      | (intro a b c d e f g h; rw [hi] at h; cases h)
      | (intro a b c d e f g1 g2 h; rw [hi] at h; cases h)
      | (intro a b c d e h; rw [hi] at h; cases h)
      | (intro a b h; rw [hi] at h; cases h)
      | (intro a h; rw [hi] at h; cases h)
      | (intro h; rw [hi] at h; cases h)
      | (intro h1c; exfalso; omega)
      | (intro h1c; exact ⟨5, 9, hi⟩)
  · have hpcE' : (u.ctl 0).pc = pBigBase + 1 := by omega
    have hr5 : ((u.ctl 0).atJoin (M.code p_big)).reg 5 = 1 :=
      hu.regVals.2.2.2 (Or.inl hpcE')
    have hs : pBigS[1]? = some (.branch (.num 5) 9) := by
      rw [pBigS_branch (show (1 : Nat) < 4 by omega)]
      simp only [pBigBranchSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr 7 = some (.branch 5 9) := by
      have hh := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hh
      exact hh
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
      | (intro a b c d e f g h; rw [hi] at h; cases h)
      | (intro a b c d e f g1 g2 h; rw [hi] at h; cases h)
      | (intro a b c d e h; rw [hi] at h; cases h)
      | (intro a b h; rw [hi] at h; cases h)
      | (intro a h; rw [hi] at h; cases h)
      | (intro h; rw [hi] at h; cases h)
      | (intro h1c; exfalso; omega)
      | (intro h1c; exact ⟨5, 9, hi⟩)
    refine ⟨by omega, by omega, by omega⟩
  · have hpcE' : (u.ctl 0).pc = pBigBase + 2 := by omega
    have hs : pBigS[2]? = some (.arith .div (.num 6) (.num 5) (.num 5)) := by
      rw [pBigS_branch (show (2 : Nat) < 4 by omega)]
      simp only [pBigBranchSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr 8 = some (.arith .div 6 5 5) := by
      have hh := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hh
      exact hh
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
      | (intro a b c d e f g h; rw [hi] at h; cases h)
      | (intro a b c d e f g1 g2 h; rw [hi] at h; cases h)
      | (intro a b c d e h; rw [hi] at h; cases h)
      | (intro a b h; rw [hi] at h; cases h)
      | (intro a h; rw [hi] at h; cases h)
      | (intro h; rw [hi] at h; cases h)
      | (intro h1c; exfalso; omega)
      | (intro h1c; exact ⟨5, 9, hi⟩)
  · have hpcE' : (u.ctl 0).pc = pBigBase + 3 := by omega
    have hs : pBigS[3]? = some (.arith .add (.num 6) (.num 5) (.num 5)) := by
      rw [pBigS_branch (show (3 : Nat) < 4 by omega)]
      simp only [pBigBranchSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr 9 = some (.arith .add 6 5 5) := by
      have hh := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hh
      exact hh
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
      | (intro a b c d e f g h; rw [hi] at h; cases h)
      | (intro a b c d e f g1 g2 h; rw [hi] at h; cases h)
      | (intro a b c d e h; rw [hi] at h; cases h)
      | (intro a b h; rw [hi] at h; cases h)
      | (intro a h; rw [hi] at h; cases h)
      | (intro h; rw [hi] at h; cases h)
      | (intro h1c; exfalso; omega)
      | (intro h1c; exact ⟨5, 9, hi⟩)
  · have hpcE' : (u.ctl 0).pc = pBigBase + 4 := by omega
    have hs : pBigS[4]? = some (.const (.num 0) 512) := by
      rw [pBigS_cryptoWrap (show (0 : Nat) < 9 by omega)]
      simp only [pBigCryptoWrapSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr 10 = some (.const 0 512) := by
      have hh := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hh
      exact hh
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
      | (intro a b c d e f g h; rw [hi] at h; cases h)
      | (intro a b c d e f g1 g2 h; rw [hi] at h; cases h)
      | (intro a b c d e h; rw [hi] at h; cases h)
      | (intro a b h; rw [hi] at h; cases h)
      | (intro a h; rw [hi] at h; cases h)
      | (intro h; rw [hi] at h; cases h)
      | (intro h1c; exfalso; omega)
      | (intro h1c; exact ⟨5, 9, hi⟩)
  · have hpcE' : (u.ctl 0).pc = pBigBase + 5 := by omega
    have hs : pBigS[5]? = some (.alloc (.num 1) (.num 0) 0 1 3 false) := by
      rw [pBigS_cryptoWrap (show (1 : Nat) < 9 by omega)]
      simp only [pBigCryptoWrapSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr 11 = some (.alloc 1 0 0 1 3 (fun _ => some (0, 1)) false) := by
      have hh := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hh
      exact hh
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
      | (intro a b c d e f g h; rw [hi] at h; cases h)
      | (intro a b c d e f g1 g2 h; rw [hi] at h; cases h)
      | (intro a b c d e h; rw [hi] at h; cases h)
      | (intro a b h; rw [hi] at h; cases h)
      | (intro a h; rw [hi] at h; cases h)
      | (intro h; rw [hi] at h; cases h)
      | (intro h1c; exfalso; omega)
      | (intro h1c; exact ⟨5, 9, hi⟩)
    exact Or.inr (hu.reg0.2.1 (by omega))
  · have hpcE' : (u.ctl 0).pc = pBigBase + 6 := by omega
    have hs : pBigS[6]? = some (.alloc (.num 2) (.num 0) 0 2 0 false) := by
      rw [pBigS_cryptoWrap (show (2 : Nat) < 9 by omega)]
      simp only [pBigCryptoWrapSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr 12 = some (.alloc 2 0 0 2 0 (fun _ => some (0, 1)) false) := by
      have hh := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hh
      exact hh
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
      | (intro a b c d e f g h; rw [hi] at h; cases h)
      | (intro a b c d e f g1 g2 h; rw [hi] at h; cases h)
      | (intro a b c d e h; rw [hi] at h; cases h)
      | (intro a b h; rw [hi] at h; cases h)
      | (intro a h; rw [hi] at h; cases h)
      | (intro h; rw [hi] at h; cases h)
      | (intro h1c; exfalso; omega)
      | (intro h1c; exact ⟨5, 9, hi⟩)
    exact Or.inr (hu.reg0.2.1 (by omega))
  · have hpcE' : (u.ctl 0).pc = pBigBase + 7 := by omega
    have hs : pBigS[7]? = some (.alloc (.num 3) (.num 0) 0 0 0 false) := by
      rw [pBigS_cryptoWrap (show (3 : Nat) < 9 by omega)]
      simp only [pBigCryptoWrapSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr 13 = some (.alloc 3 0 0 0 0 (fun _ => some (0, 1)) false) := by
      have hh := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hh
      exact hh
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
      | (intro a b c d e f g h; rw [hi] at h; cases h)
      | (intro a b c d e f g1 g2 h; rw [hi] at h; cases h)
      | (intro a b c d e h; rw [hi] at h; cases h)
      | (intro a b h; rw [hi] at h; cases h)
      | (intro a h; rw [hi] at h; cases h)
      | (intro h; rw [hi] at h; cases h)
      | (intro h1c; exfalso; omega)
      | (intro h1c; exact ⟨5, 9, hi⟩)
    exact Or.inr (hu.reg0.2.1 (by omega))
  · have hpcE' : (u.ctl 0).pc = pBigBase + 8 := by omega
    have hs : pBigS[8]? = some (.crypto (.num 1) (some (.num 2)) 3 none) := by
      rw [pBigS_cryptoWrap (show (4 : Nat) < 9 by omega)]
      simp only [pBigCryptoWrapSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr 14 = some (.crypto 1 (some 2) 3 none) := by
      have hh := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hh
      exact hh
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
      | (intro a b c d e f g h; rw [hi] at h; cases h)
      | (intro a b c d e f g1 g2 h; rw [hi] at h; cases h)
      | (intro a b c d e h; rw [hi] at h; cases h)
      | (intro a b h; rw [hi] at h; cases h)
      | (intro a h; rw [hi] at h; cases h)
      | (intro h; rw [hi] at h; cases h)
      | (intro h1c; exfalso; omega)
      | (intro h1c; exact ⟨5, 9, hi⟩)
  · have hpcE' : (u.ctl 0).pc = pBigBase + 9 := by omega
    have hs : pBigS[9]? = some (.wrap (.num 1) (.num 3)) := by
      rw [pBigS_cryptoWrap (show (5 : Nat) < 9 by omega)]
      simp only [pBigCryptoWrapSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr 15 = some (.wrap 1 3) := by
      have hh := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hh
      exact hh
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
      | (intro a b c d e f g h; rw [hi] at h; cases h)
      | (intro a b c d e f g1 g2 h; rw [hi] at h; cases h)
      | (intro a b c d e h; rw [hi] at h; cases h)
      | (intro a b h; rw [hi] at h; cases h)
      | (intro a h; rw [hi] at h; cases h)
      | (intro h; rw [hi] at h; cases h)
      | (intro h1c; exfalso; omega)
      | (intro h1c; exact ⟨5, 9, hi⟩)
  · have hpcE' : (u.ctl 0).pc = pBigBase + 10 := by omega
    have hs : pBigS[10]? = some (.free (.num 1)) := by
      rw [pBigS_cryptoWrap (show (6 : Nat) < 9 by omega)]
      simp only [pBigCryptoWrapSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr 16 = some (.free 1) := by
      have hh := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hh
      exact hh
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
      | (intro a b c d e f g h; rw [hi] at h; cases h)
      | (intro a b c d e f g1 g2 h; rw [hi] at h; cases h)
      | (intro a b c d e h; rw [hi] at h; cases h)
      | (intro a b h; rw [hi] at h; cases h)
      | (intro a h; rw [hi] at h; cases h)
      | (intro h; rw [hi] at h; cases h)
      | (intro h1c; exfalso; omega)
      | (intro h1c; exact ⟨5, 9, hi⟩)
  · have hpcE' : (u.ctl 0).pc = pBigBase + 11 := by omega
    have hs : pBigS[11]? = some (.free (.num 2)) := by
      rw [pBigS_cryptoWrap (show (7 : Nat) < 9 by omega)]
      simp only [pBigCryptoWrapSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr 17 = some (.free 2) := by
      have hh := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hh
      exact hh
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
      | (intro a b c d e f g h; rw [hi] at h; cases h)
      | (intro a b c d e f g1 g2 h; rw [hi] at h; cases h)
      | (intro a b c d e h; rw [hi] at h; cases h)
      | (intro a b h; rw [hi] at h; cases h)
      | (intro a h; rw [hi] at h; cases h)
      | (intro h; rw [hi] at h; cases h)
      | (intro h1c; exfalso; omega)
      | (intro h1c; exact ⟨5, 9, hi⟩)
  · have hpcE' : (u.ctl 0).pc = pBigBase + 12 := by omega
    have hs : pBigS[12]? = some (.free (.num 3)) := by
      rw [pBigS_cryptoWrap (show (8 : Nat) < 9 by omega)]
      simp only [pBigCryptoWrapSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr 18 = some (.free 3) := by
      have hh := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hh
      exact hh
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
      | (intro a b c d e f g h; rw [hi] at h; cases h)
      | (intro a b c d e f g1 g2 h; rw [hi] at h; cases h)
      | (intro a b c d e h; rw [hi] at h; cases h)
      | (intro a b h; rw [hi] at h; cases h)
      | (intro a h; rw [hi] at h; cases h)
      | (intro h; rw [hi] at h; cases h)
      | (intro h1c; exfalso; omega)
      | (intro h1c; exact ⟨5, 9, hi⟩)

end Gabbro.Core.Goal.M1
