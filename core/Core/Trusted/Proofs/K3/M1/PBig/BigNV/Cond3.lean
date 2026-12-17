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
  Register and instruction conditions at body offsets `19` to `24` of `p_big`: at an allocation the size
  register holds `0` or `512`, at the branch the register is nonzero and the target
  is two addresses on, and no jump, join, lock, preempt or stop stands there. These
  are the premises the acting-step existence lemma of `BigNV/Advance.lean` reads.
-/

/-- The instruction conditions of `p_big` at body offsets `19` to `24`. -/
theorem pBig_cond_3 {M : CodeModel} (hM : M.elaborate = elaborateText) {u : CSys}
    (hu : PBigInv u) (hpc19 : pBigBase + 19 ≤ (u.ctl 0).pc) (hpc25 : (u.ctl 0).pc ≤ pBigBase + 24) :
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
  obtain ⟨k, hpcE', hkup, hklow⟩ : ∃ k, (u.ctl 0).pc = pBigBase + k ∧ k ≤ 24 ∧ 19 ≤ k :=
    ⟨(u.ctl 0).pc - pBigBase, by omega, by omega, by omega⟩
  interval_cases k
  ·
    have hs : pBigS[19]? = some (.alloc (.num 1) (.num 0) 0 0 0 false) := by
      rw [pBigS_access (show (1 : Nat) < 7 by omega)]
      simp only [pBigAccessSeg, allocPairBody, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr (pBigBase + 19) = some (.alloc 1 0 0 0 0 (fun _ => some (0, 1)) false) := by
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
    have hs : pBigS[20]? = some (.const (.num 2) 7) := by
      rw [pBigS_access (show (2 : Nat) < 7 by omega)]
      simp only [pBigAccessSeg, allocPairBody, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr (pBigBase + 20) = some (.const 2 7) := by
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
    have hs : pBigS[21]? = some (.const (.num 3) 0) := by
      rw [pBigS_access (show (3 : Nat) < 7 by omega)]
      simp only [pBigAccessSeg, allocPairBody, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr (pBigBase + 21) = some (.const 3 0) := by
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
    have hs : pBigS[22]? = some (.store (.num 1) (.num 3) (.num 2) .sc 0 1 none) := by
      rw [pBigS_access (show (4 : Nat) < 7 by omega)]
      simp only [pBigAccessSeg, allocPairBody, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr (pBigBase + 22) = some (.store 1 3 2 .sc 0 1 none) := by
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
    have hs : pBigS[23]? = some (.load (.num 3) (.num 1) (.num 3) .sc 0 1) := by
      rw [pBigS_access (show (5 : Nat) < 7 by omega)]
      simp only [pBigAccessSeg, allocPairBody, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr (pBigBase + 23) = some (.load 3 1 3 .sc 0 1) := by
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
    have hs : pBigS[24]? = some (.free (.num 1)) := by
      rw [pBigS_access (show (6 : Nat) < 7 by omega)]
      simp only [pBigAccessSeg, allocPairBody, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr (pBigBase + 24) = some (.free 1) := by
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
