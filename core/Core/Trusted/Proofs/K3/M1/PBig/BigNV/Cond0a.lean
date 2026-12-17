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
  Register and instruction conditions at body offsets `0` to `3` of `p_big`: at an allocation the size
  register holds `0` or `512`, at the branch the register is nonzero and the target
  is two addresses on, and no jump, join, lock, preempt or stop stands there. These
  are the premises the acting-step existence lemma of `BigNV/Advance.lean` reads.
-/

/-- The instruction conditions of `p_big` at body offsets `0` to `3`. -/
theorem pBig_cond_0a {M : CodeModel} (hM : M.elaborate = elaborateText) {u : CSys}
    (hu : PBigInv u) (hpc4 : (u.ctl 0).pc ≤ pBigBase + 3) :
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
  obtain ⟨k, hpcE', hkup, hklow⟩ : ∃ k, (u.ctl 0).pc = pBigBase + k ∧ k ≤ 3 ∧ 0 ≤ k :=
    ⟨(u.ctl 0).pc - pBigBase, by omega, by omega, by omega⟩
  interval_cases k
  ·
    have hs : pBigS[0]? = some (.const (.num 5) 1) := by
      rw [pBigS_branch (show (0 : Nat) < 4 by omega)]
      simp only [pBigBranchSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr (pBigBase + 0) = some (.const 5 1) := by
      have hh := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hh
      exact hh
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b c d e f g h
      rw [hpcE', hi] at h
      simp only [Option.some.injEq,
      Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
      Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
      Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
      reduceCtorEq] at h <;> first
        | (obtain ⟨-, rfl, -⟩ := h
           exact Or.inr (hu.reg0.2.1 (by omega)))
        | (obtain ⟨-, rfl, -⟩ := h
           exact Or.inl (hu.reg0.1 (by omega)))
    · intro a b c d e f g1 g2 h
      rw [hpcE', hi] at h
      simp only [Option.some.injEq,
      Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
      Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
      Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
      reduceCtorEq] at h
    · intro a b c d e h
      rw [hpcE', hi] at h
      simp only [Option.some.injEq,
      Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
      Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
      Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
      reduceCtorEq] at h
    · intro a b h
      rw [hpcE', hi] at h
      simp only [Option.some.injEq,
      Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
      Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
      Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
      reduceCtorEq] at h <;> first
        | (obtain ⟨rfl, rfl⟩ := h
           refine ⟨by omega, by omega, by omega⟩)
    · intro a b h
      rw [hpcE', hi] at h
      simp only [Option.some.injEq,
      Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
      Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
      Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
      reduceCtorEq] at h
    · intro a h
      rw [hpcE', hi] at h
      simp only [Option.some.injEq,
      Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
      Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
      Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
      reduceCtorEq] at h
    · intro a h
      rw [hpcE', hi] at h
      simp only [Option.some.injEq,
      Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
      Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
      Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
      reduceCtorEq] at h
    · intro a h
      rw [hpcE', hi] at h
      simp only [Option.some.injEq,
      Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
      Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
      Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
      reduceCtorEq] at h
    · intro h
      rw [hpcE', hi] at h
      simp only [Option.some.injEq,
      Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
      Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
      Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
      reduceCtorEq] at h
    · intro h1c
      first
        | exact ⟨5, 9, by rw [hpcE']; exact hi⟩
        | (exfalso; omega)
  ·
    have hr5 : ((u.ctl 0).atJoin (M.code p_big)).reg 5 = 1 :=
      hu.regVals.2.2.2 (Or.inl hpcE')
    have hs : pBigS[1]? = some (.branch (.num 5) 9) := by
      rw [pBigS_branch (show (1 : Nat) < 4 by omega)]
      simp only [pBigBranchSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr (pBigBase + 1) = some (.branch 5 9) := by
      have hh := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hh
      exact hh
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b c d e f g h
      rw [hpcE', hi] at h
      simp only [Option.some.injEq,
      Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
      Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
      Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
      reduceCtorEq] at h <;> first
        | (obtain ⟨-, rfl, -⟩ := h
           exact Or.inr (hu.reg0.2.1 (by omega)))
        | (obtain ⟨-, rfl, -⟩ := h
           exact Or.inl (hu.reg0.1 (by omega)))
    · intro a b c d e f g1 g2 h
      rw [hpcE', hi] at h
      simp only [Option.some.injEq,
      Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
      Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
      Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
      reduceCtorEq] at h
    · intro a b c d e h
      rw [hpcE', hi] at h
      simp only [Option.some.injEq,
      Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
      Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
      Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
      reduceCtorEq] at h
    · intro a b h
      rw [hpcE', hi] at h
      simp only [Option.some.injEq,
      Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
      Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
      Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
      reduceCtorEq] at h <;> first
        | (obtain ⟨rfl, rfl⟩ := h
           refine ⟨by omega, by omega, by omega⟩)
    · intro a b h
      rw [hpcE', hi] at h
      simp only [Option.some.injEq,
      Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
      Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
      Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
      reduceCtorEq] at h
    · intro a h
      rw [hpcE', hi] at h
      simp only [Option.some.injEq,
      Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
      Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
      Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
      reduceCtorEq] at h
    · intro a h
      rw [hpcE', hi] at h
      simp only [Option.some.injEq,
      Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
      Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
      Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
      reduceCtorEq] at h
    · intro a h
      rw [hpcE', hi] at h
      simp only [Option.some.injEq,
      Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
      Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
      Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
      reduceCtorEq] at h
    · intro h
      rw [hpcE', hi] at h
      simp only [Option.some.injEq,
      Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
      Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
      Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
      reduceCtorEq] at h
    · intro h1c
      first
        | exact ⟨5, 9, by rw [hpcE']; exact hi⟩
        | (exfalso; omega)
  ·
    have hs : pBigS[2]? = some (.arith .div (.num 6) (.num 5) (.num 5)) := by
      rw [pBigS_branch (show (2 : Nat) < 4 by omega)]
      simp only [pBigBranchSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr (pBigBase + 2) = some (.arith .div 6 5 5) := by
      have hh := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hh
      exact hh
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b c d e f g h
      rw [hpcE', hi] at h
      simp only [Option.some.injEq,
      Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
      Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
      Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
      reduceCtorEq] at h <;> first
        | (obtain ⟨-, rfl, -⟩ := h
           exact Or.inr (hu.reg0.2.1 (by omega)))
        | (obtain ⟨-, rfl, -⟩ := h
           exact Or.inl (hu.reg0.1 (by omega)))
    · intro a b c d e f g1 g2 h
      rw [hpcE', hi] at h
      simp only [Option.some.injEq,
      Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
      Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
      Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
      reduceCtorEq] at h
    · intro a b c d e h
      rw [hpcE', hi] at h
      simp only [Option.some.injEq,
      Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
      Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
      Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
      reduceCtorEq] at h
    · intro a b h
      rw [hpcE', hi] at h
      simp only [Option.some.injEq,
      Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
      Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
      Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
      reduceCtorEq] at h <;> first
        | (obtain ⟨rfl, rfl⟩ := h
           refine ⟨by omega, by omega, by omega⟩)
    · intro a b h
      rw [hpcE', hi] at h
      simp only [Option.some.injEq,
      Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
      Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
      Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
      reduceCtorEq] at h
    · intro a h
      rw [hpcE', hi] at h
      simp only [Option.some.injEq,
      Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
      Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
      Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
      reduceCtorEq] at h
    · intro a h
      rw [hpcE', hi] at h
      simp only [Option.some.injEq,
      Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
      Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
      Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
      reduceCtorEq] at h
    · intro a h
      rw [hpcE', hi] at h
      simp only [Option.some.injEq,
      Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
      Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
      Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
      reduceCtorEq] at h
    · intro h
      rw [hpcE', hi] at h
      simp only [Option.some.injEq,
      Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
      Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
      Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
      reduceCtorEq] at h
    · intro h1c
      first
        | exact ⟨5, 9, by rw [hpcE']; exact hi⟩
        | (exfalso; omega)
  ·
    have hs : pBigS[3]? = some (.arith .add (.num 6) (.num 5) (.num 5)) := by
      rw [pBigS_branch (show (3 : Nat) < 4 by omega)]
      simp only [pBigBranchSeg, List.getElem?_cons_succ, List.getElem?_cons_zero]
    have hi : (M.code p_big).instr (pBigBase + 3) = some (.arith .add 6 5 5) := by
      have hh := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hh
      exact hh
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a b c d e f g h
      rw [hpcE', hi] at h
      simp only [Option.some.injEq,
      Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
      Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
      Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
      reduceCtorEq] at h <;> first
        | (obtain ⟨-, rfl, -⟩ := h
           exact Or.inr (hu.reg0.2.1 (by omega)))
        | (obtain ⟨-, rfl, -⟩ := h
           exact Or.inl (hu.reg0.1 (by omega)))
    · intro a b c d e f g1 g2 h
      rw [hpcE', hi] at h
      simp only [Option.some.injEq,
      Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
      Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
      Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
      reduceCtorEq] at h
    · intro a b c d e h
      rw [hpcE', hi] at h
      simp only [Option.some.injEq,
      Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
      Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
      Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
      reduceCtorEq] at h
    · intro a b h
      rw [hpcE', hi] at h
      simp only [Option.some.injEq,
      Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
      Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
      Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
      reduceCtorEq] at h <;> first
        | (obtain ⟨rfl, rfl⟩ := h
           refine ⟨by omega, by omega, by omega⟩)
    · intro a b h
      rw [hpcE', hi] at h
      simp only [Option.some.injEq,
      Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
      Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
      Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
      reduceCtorEq] at h
    · intro a h
      rw [hpcE', hi] at h
      simp only [Option.some.injEq,
      Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
      Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
      Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
      reduceCtorEq] at h
    · intro a h
      rw [hpcE', hi] at h
      simp only [Option.some.injEq,
      Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
      Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
      Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
      reduceCtorEq] at h
    · intro a h
      rw [hpcE', hi] at h
      simp only [Option.some.injEq,
      Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
      Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
      Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
      reduceCtorEq] at h
    · intro h
      rw [hpcE', hi] at h
      simp only [Option.some.injEq,
      Instr.alloc.injEq, Instr.allocS.injEq, Instr.allocP.injEq,
      Instr.branch.injEq, Instr.lock.injEq, Instr.jump.injEq,
      Instr.join.injEq, Instr.preempt.injEq, Instr.stop.injEq,
      reduceCtorEq] at h
    · intro h1c
      first
        | exact ⟨5, 9, by rw [hpcE']; exact hi⟩
        | (exfalso; omega)

end Gabbro.Core.Goal.M1
