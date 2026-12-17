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
  Register and instruction conditions at body offsets `7` to `12` of `p_big`: at an allocation the size
  register holds `0` or `512`, at the branch the register is nonzero and the target
  is two addresses on, and no jump, join, lock, preempt or stop stands there. These
  are the premises the acting-step existence lemma of `BigNV/Advance.lean` reads.
-/

/-- The instruction conditions of `p_big` at body offsets `7` to `12`. -/
theorem pBig_cond_1 {M : CodeModel} (hM : M.elaborate = elaborateText) {u : CSys}
    (hu : PBigInv u) (hpc7 : pBigBase + 7 ≤ (u.ctl 0).pc) (hpc13 : (u.ctl 0).pc ≤ pBigBase + 12) :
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
  have hbase := hu.pcRange.1
  obtain ⟨k, hpcE', hkup, hklow⟩ : ∃ k, (u.ctl 0).pc = pBigBase + k ∧ k ≤ 12 ∧ 7 ≤ k :=
    ⟨(u.ctl 0).pc - pBigBase, by omega, by omega, by omega⟩
  interval_cases k
  ·
    have hs : pBigS[7]? = some (.alloc (.num 3) (.num 0) 0 0 0 false) := by
      rw [pBigS_cryptoWrap (show (3 : Nat) < 9 by omega)]
      simp only [pBigCryptoWrapSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr (pBigBase + 7) = some (.alloc 3 0 0 0 0 (fun _ => some (0, 1)) false) := by
      have hh := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hh
      exact hh
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
      | (intro a b c d e f g h; rw [hpcE', hi] at h; simp only [Option.some.injEq,
          Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
          Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
          Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
          reduceCtorEq] at h)
      | (intro a b c d e f g1 g2 h; rw [hpcE', hi] at h; simp only [Option.some.injEq,
          Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
          Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
          Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
          reduceCtorEq] at h)
      | (intro a b c d e h; rw [hpcE', hi] at h; simp only [Option.some.injEq,
          Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
          Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
          Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
          reduceCtorEq] at h)
      | (intro a b h; rw [hpcE', hi] at h; simp only [Option.some.injEq,
          Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
          Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
          Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
          reduceCtorEq] at h)
      | (intro a h; rw [hpcE', hi] at h; simp only [Option.some.injEq,
          Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
          Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
          Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
          reduceCtorEq] at h)
      | (intro h; rw [hpcE', hi] at h; simp only [Option.some.injEq,
          Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
          Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
          Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
          reduceCtorEq] at h)
      | (intro h1c; exfalso; omega)
      | (intro h1c; exact ⟨5, 9, by rw [hpcE']; exact hi⟩)
    obtain ⟨-, rfl, -⟩ := h
    exact Or.inr (hu.reg0.2.1 (by omega))
  ·
    have hs : pBigS[8]? = some (.crypto (.num 1) (some (.num 2)) 3 none) := by
      rw [pBigS_cryptoWrap (show (4 : Nat) < 9 by omega)]
      simp only [pBigCryptoWrapSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr (pBigBase + 8) = some (.crypto 1 (some 2) 3 none) := by
      have hh := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hh
      exact hh
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
      | (intro a b c d e f g h; rw [hpcE', hi] at h; simp only [Option.some.injEq,
          Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
          Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
          Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
          reduceCtorEq] at h)
      | (intro a b c d e f g1 g2 h; rw [hpcE', hi] at h; simp only [Option.some.injEq,
          Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
          Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
          Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
          reduceCtorEq] at h)
      | (intro a b c d e h; rw [hpcE', hi] at h; simp only [Option.some.injEq,
          Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
          Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
          Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
          reduceCtorEq] at h)
      | (intro a b h; rw [hpcE', hi] at h; simp only [Option.some.injEq,
          Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
          Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
          Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
          reduceCtorEq] at h)
      | (intro a h; rw [hpcE', hi] at h; simp only [Option.some.injEq,
          Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
          Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
          Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
          reduceCtorEq] at h)
      | (intro h; rw [hpcE', hi] at h; simp only [Option.some.injEq,
          Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
          Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
          Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
          reduceCtorEq] at h)
      | (intro h1c; exfalso; omega)
      | (intro h1c; exact ⟨5, 9, by rw [hpcE']; exact hi⟩)
  ·
    have hs : pBigS[9]? = some (.wrap (.num 1) (.num 3)) := by
      rw [pBigS_cryptoWrap (show (5 : Nat) < 9 by omega)]
      simp only [pBigCryptoWrapSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr (pBigBase + 9) = some (.wrap 1 3) := by
      have hh := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hh
      exact hh
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
      | (intro a b c d e f g h; rw [hpcE', hi] at h; simp only [Option.some.injEq,
          Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
          Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
          Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
          reduceCtorEq] at h)
      | (intro a b c d e f g1 g2 h; rw [hpcE', hi] at h; simp only [Option.some.injEq,
          Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
          Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
          Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
          reduceCtorEq] at h)
      | (intro a b c d e h; rw [hpcE', hi] at h; simp only [Option.some.injEq,
          Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
          Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
          Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
          reduceCtorEq] at h)
      | (intro a b h; rw [hpcE', hi] at h; simp only [Option.some.injEq,
          Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
          Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
          Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
          reduceCtorEq] at h)
      | (intro a h; rw [hpcE', hi] at h; simp only [Option.some.injEq,
          Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
          Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
          Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
          reduceCtorEq] at h)
      | (intro h; rw [hpcE', hi] at h; simp only [Option.some.injEq,
          Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
          Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
          Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
          reduceCtorEq] at h)
      | (intro h1c; exfalso; omega)
      | (intro h1c; exact ⟨5, 9, by rw [hpcE']; exact hi⟩)
  ·
    have hs : pBigS[10]? = some (.free (.num 1)) := by
      rw [pBigS_cryptoWrap (show (6 : Nat) < 9 by omega)]
      simp only [pBigCryptoWrapSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr (pBigBase + 10) = some (.free 1) := by
      have hh := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hh
      exact hh
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
      | (intro a b c d e f g h; rw [hpcE', hi] at h; simp only [Option.some.injEq,
          Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
          Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
          Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
          reduceCtorEq] at h)
      | (intro a b c d e f g1 g2 h; rw [hpcE', hi] at h; simp only [Option.some.injEq,
          Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
          Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
          Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
          reduceCtorEq] at h)
      | (intro a b c d e h; rw [hpcE', hi] at h; simp only [Option.some.injEq,
          Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
          Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
          Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
          reduceCtorEq] at h)
      | (intro a b h; rw [hpcE', hi] at h; simp only [Option.some.injEq,
          Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
          Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
          Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
          reduceCtorEq] at h)
      | (intro a h; rw [hpcE', hi] at h; simp only [Option.some.injEq,
          Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
          Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
          Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
          reduceCtorEq] at h)
      | (intro h; rw [hpcE', hi] at h; simp only [Option.some.injEq,
          Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
          Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
          Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
          reduceCtorEq] at h)
      | (intro h1c; exfalso; omega)
      | (intro h1c; exact ⟨5, 9, by rw [hpcE']; exact hi⟩)
  ·
    have hs : pBigS[11]? = some (.free (.num 2)) := by
      rw [pBigS_cryptoWrap (show (7 : Nat) < 9 by omega)]
      simp only [pBigCryptoWrapSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr (pBigBase + 11) = some (.free 2) := by
      have hh := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hh
      exact hh
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
      | (intro a b c d e f g h; rw [hpcE', hi] at h; simp only [Option.some.injEq,
          Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
          Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
          Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
          reduceCtorEq] at h)
      | (intro a b c d e f g1 g2 h; rw [hpcE', hi] at h; simp only [Option.some.injEq,
          Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
          Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
          Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
          reduceCtorEq] at h)
      | (intro a b c d e h; rw [hpcE', hi] at h; simp only [Option.some.injEq,
          Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
          Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
          Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
          reduceCtorEq] at h)
      | (intro a b h; rw [hpcE', hi] at h; simp only [Option.some.injEq,
          Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
          Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
          Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
          reduceCtorEq] at h)
      | (intro a h; rw [hpcE', hi] at h; simp only [Option.some.injEq,
          Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
          Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
          Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
          reduceCtorEq] at h)
      | (intro h; rw [hpcE', hi] at h; simp only [Option.some.injEq,
          Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
          Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
          Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
          reduceCtorEq] at h)
      | (intro h1c; exfalso; omega)
      | (intro h1c; exact ⟨5, 9, by rw [hpcE']; exact hi⟩)
  ·
    have hs : pBigS[12]? = some (.free (.num 3)) := by
      rw [pBigS_cryptoWrap (show (8 : Nat) < 9 by omega)]
      simp only [pBigCryptoWrapSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr (pBigBase + 12) = some (.free 3) := by
      have hh := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hh
      exact hh
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
      | (intro a b c d e f g h; rw [hpcE', hi] at h; simp only [Option.some.injEq,
          Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
          Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
          Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
          reduceCtorEq] at h)
      | (intro a b c d e f g1 g2 h; rw [hpcE', hi] at h; simp only [Option.some.injEq,
          Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
          Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
          Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
          reduceCtorEq] at h)
      | (intro a b c d e h; rw [hpcE', hi] at h; simp only [Option.some.injEq,
          Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
          Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
          Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
          reduceCtorEq] at h)
      | (intro a b h; rw [hpcE', hi] at h; simp only [Option.some.injEq,
          Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
          Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
          Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
          reduceCtorEq] at h)
      | (intro a h; rw [hpcE', hi] at h; simp only [Option.some.injEq,
          Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
          Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
          Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
          reduceCtorEq] at h)
      | (intro h; rw [hpcE', hi] at h; simp only [Option.some.injEq,
          Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
          Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
          Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
          reduceCtorEq] at h)
      | (intro h1c; exfalso; omega)
      | (intro h1c; exact ⟨5, 9, by rw [hpcE']; exact hi⟩)

end Gabbro.Core.Goal.M1
