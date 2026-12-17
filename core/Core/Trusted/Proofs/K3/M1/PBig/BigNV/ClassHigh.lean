module

public import Core.Trusted.Proofs.K3.M1.PBig.Big.Code
public import Core.Trusted.Proofs.K3.M1.PBig.Big.Index3
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-- The instruction classification of `p_big` at body offsets from `94`. -/
theorem pBig_class_high {M : CodeModel} (hM : M.elaborate = elaborateText) {pc : Nat}
    {i : Instr} (hi : (M.code p_big).instr pc = some i)
    (hpcrange : pBigBase ≤ pc ∧ pc ≤ pBigBase + 147)
    (hpc94 : pBigBase + 94 ≤ pc) :
    (∀ k sz lb kd pu ly ex, i = .alloc k sz lb kd pu ly ex → sz = 0) ∧
    (∀ k st sz lb kd pu ly ex, i = .allocS k st sz lb kd pu ly ex → sz = 0) ∧
    (∀ k st pg lb pu, i = .allocP k st pg lb pu →
      pg = 3 ∧ (pc = pBigBase + 95 ∨ pc = pBigBase + 101)) ∧
    (∀ lk rk, i = .lock lk rk → pc = pBigBase + 135) ∧
    (∀ r, i ≠ .join r) ∧
    (∀ r, i ≠ .preempt r) ∧
    (i = .stop → pc = pBigBase + 147) ∧
    (∀ r tg, i = .branch r tg →
      (pc = pBigBase + 1 ∧ r = 5 ∧ tg = pc + 2) ∨
      ((pc = pBigBase + 6 ∨ pc = pBigBase + 9 ∨ pc = pBigBase + 12 ∨
        pc = pBigBase + 24 ∨ pc = pBigBase + 31 ∨ pc = pBigBase + 40 ∨
        pc = pBigBase + 49 ∨ pc = pBigBase + 54 ∨ pc = pBigBase + 62 ∨
        pc = pBigBase + 71 ∨ pc = pBigBase + 80 ∨ pc = pBigBase + 88 ∨
        pc = pBigBase + 109 ∨ pc = pBigBase + 112 ∨ pc = pBigBase + 129) ∧
        r = 8 ∧ tg = pc + 2) ∨
      ((pc = pBigBase + 96 ∨ pc = pBigBase + 102) ∧ r = 9 ∧ tg = pc + 2)) ∧
    (∀ tg, i = .jump tg →
      (pc = pBigBase + 19 ∧ tg = pBigBase + 22) ∨
      (pc = pBigBase + 121 ∧ tg = pBigBase + 123) ∨
      (pc = pBigBase + 7 ∨ pc = pBigBase + 10 ∨ pc = pBigBase + 13 ∨
        pc = pBigBase + 25 ∨ pc = pBigBase + 32 ∨ pc = pBigBase + 41 ∨
        pc = pBigBase + 50 ∨ pc = pBigBase + 55 ∨ pc = pBigBase + 63 ∨
        pc = pBigBase + 72 ∨ pc = pBigBase + 81 ∨ pc = pBigBase + 89 ∨
        pc = pBigBase + 97 ∨ pc = pBigBase + 103 ∨ pc = pBigBase + 110 ∨
        pc = pBigBase + 113 ∨ pc = pBigBase + 130)) ∧
    ((pc = pBigBase + 5 ∨ pc = pBigBase + 8 ∨ pc = pBigBase + 11 ∨
      pc = pBigBase + 23 ∨ pc = pBigBase + 28 ∨ pc = pBigBase + 30 ∨
      pc = pBigBase + 39 ∨ pc = pBigBase + 48 ∨ pc = pBigBase + 53 ∨
      pc = pBigBase + 61 ∨ pc = pBigBase + 70 ∨ pc = pBigBase + 79 ∨
      pc = pBigBase + 87 ∨ pc = pBigBase + 108 ∨ pc = pBigBase + 111 ∨
      pc = pBigBase + 128) →
      ∃ k st sz lb kd pu ly ex, i = .allocS k st sz lb kd pu ly ex ∧
        st = 8 ∧ sz = 0) ∧
    ((pc = pBigBase + 95 ∨ pc = pBigBase + 101) →
      ∃ k st pg lb pu, i = .allocP k st pg lb pu ∧ st = 9 ∧ pg = 3) := by
  have hkpc0 : pc = pBigBase + (pc - pBigBase) := by omega
  have hb : pBigBase = 11 := pBigBase_eq
  obtain ⟨s0, hs0⟩ : ∃ s0, pBigS[pc - pBigBase]? = some s0 := by
    have hne : pBigS[pc - pBigBase]? ≠ none := by
      intro hh
      rw [List.getElem?_eq_none_iff, pBigS_length] at hh
      omega
    obtain ⟨s0, hs0⟩ := Option.ne_none_iff_exists.mp hne
    exact ⟨s0, hs0.symm⟩
  have hi2 := pBig_instr_at hM hs0
  rw [show pBigBase + (pc - pBigBase) = pc by omega] at hi2
  obtain ⟨k, hkpc⟩ : ∃ k, pc = pBigBase + k ∧ k < 148 := ⟨pc - pBigBase, by omega, by omega⟩
  rw [show pc - pBigBase = k by omega] at hs0
  by_cases hr94 : k < 100
  · obtain ⟨kk, rfl⟩ : ∃ kk, k = 94 + kk := ⟨k - 94, by omega⟩
    rw [pBigS_grant (show kk < 6 by omega)] at hs0
    have hkk94 : kk < 6 := by omega
    interval_cases kk <;>
      simp only [pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAllocFailSeg, pBigAccessSeg,
        pBigSwapSeg, pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg, pBigProtectSeg, pBigRevokeSeg,
        pBigGrantSeg, pBigShareSeg, pBigCtEqSeg, pBigReleasedSeg, pBigHashSeg, pBigMacSeg,
        pBigFenceSeg, pBigLockSeg, pBigMarkSeg, pBigAssertSeg, pBigSwitchSeg, pBigAuthSeg,
        pBigTailSeg, allocPairBody, allocOpBody, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hs0 <;>
      subst hs0 <;> simp only [elaborateStmt, elaborateOperand] at hi2 <;> rw [hi] at hi2 <;>
      simp only [Option.some.injEq] at hi2 <;> subst hi2 <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
      | (intro k sz lb kd pu ly ex he; cases he <;> rfl)
      | (intro k st sz lb kd pu ly ex he; cases he <;> rfl)
      | (intro k st pg lb pu he; cases he <;> exact ⟨rfl, by omega⟩)
      | (intro lk rk he; cases he <;> omega) | (intro r he; cases he <;> omega)
      | (intro r he; cases he <;> omega)
      | (intro he; cases he <;> omega)
      | (intro r tg he; cases he <;> (first
          | exact Or.inl ⟨by omega, rfl, by omega⟩ | exact Or.inr (Or.inl ⟨by omega, rfl, by omega⟩)
          | exact Or.inr (Or.inr ⟨by omega, rfl, by omega⟩)))
      | (intro tg he; cases he <;> (first
          | exact Or.inl ⟨by omega, by omega⟩ | exact Or.inr (Or.inl ⟨by omega, by omega⟩)
          | exact Or.inr (Or.inr (by omega))))
      | (intro hpc; first
          | exact ⟨_, 8, 0, _, _, _, (fun _ => some (0, 1)), false, rfl, rfl, rfl⟩
          | (exfalso; omega))
      | (intro hpc; first
          | exact ⟨1, 9, 3, 0, 0, rfl, rfl, rfl⟩
          | (exfalso; omega))
  by_cases hr100 : k < 107
  · obtain ⟨kk, rfl⟩ : ∃ kk, k = 100 + kk := ⟨k - 100, by omega⟩
    rw [pBigS_share (show kk < 7 by omega)] at hs0
    have hkk100 : kk < 7 := by omega
    interval_cases kk <;>
      simp only [pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAllocFailSeg, pBigAccessSeg,
        pBigSwapSeg, pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg, pBigProtectSeg, pBigRevokeSeg,
        pBigGrantSeg, pBigShareSeg, pBigCtEqSeg, pBigReleasedSeg, pBigHashSeg, pBigMacSeg,
        pBigFenceSeg, pBigLockSeg, pBigMarkSeg, pBigAssertSeg, pBigSwitchSeg, pBigAuthSeg,
        pBigTailSeg, allocPairBody, allocOpBody, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hs0 <;>
      subst hs0 <;> simp only [elaborateStmt, elaborateOperand] at hi2 <;> rw [hi] at hi2 <;>
      simp only [Option.some.injEq] at hi2 <;> subst hi2 <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
      | (intro k sz lb kd pu ly ex he; cases he <;> rfl)
      | (intro k st sz lb kd pu ly ex he; cases he <;> rfl)
      | (intro k st pg lb pu he; cases he <;> exact ⟨rfl, by omega⟩)
      | (intro lk rk he; cases he <;> omega) | (intro r he; cases he <;> omega)
      | (intro r he; cases he <;> omega)
      | (intro he; cases he <;> omega)
      | (intro r tg he; cases he <;> (first
          | exact Or.inl ⟨by omega, rfl, by omega⟩ | exact Or.inr (Or.inl ⟨by omega, rfl, by omega⟩)
          | exact Or.inr (Or.inr ⟨by omega, rfl, by omega⟩)))
      | (intro tg he; cases he <;> (first
          | exact Or.inl ⟨by omega, by omega⟩ | exact Or.inr (Or.inl ⟨by omega, by omega⟩)
          | exact Or.inr (Or.inr (by omega))))
      | (intro hpc; first
          | exact ⟨_, 8, 0, _, _, _, (fun _ => some (0, 1)), false, rfl, rfl, rfl⟩
          | (exfalso; omega))
      | (intro hpc; first
          | exact ⟨1, 9, 3, 0, 0, rfl, rfl, rfl⟩
          | (exfalso; omega))
  by_cases hr107 : k < 123
  · obtain ⟨kk, rfl⟩ : ∃ kk, k = 107 + kk := ⟨k - 107, by omega⟩
    rw [pBigS_ctEq (show kk < 16 by omega)] at hs0
    have hkk107 : kk < 16 := by omega
    interval_cases kk <;>
      simp only [pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAllocFailSeg, pBigAccessSeg,
        pBigSwapSeg, pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg, pBigProtectSeg, pBigRevokeSeg,
        pBigGrantSeg, pBigShareSeg, pBigCtEqSeg, pBigReleasedSeg, pBigHashSeg, pBigMacSeg,
        pBigFenceSeg, pBigLockSeg, pBigMarkSeg, pBigAssertSeg, pBigSwitchSeg, pBigAuthSeg,
        pBigTailSeg, allocPairBody, allocOpBody, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hs0 <;>
      subst hs0 <;> simp only [elaborateStmt, elaborateOperand] at hi2 <;> rw [hi] at hi2 <;>
      simp only [Option.some.injEq] at hi2 <;> subst hi2 <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
      | (intro k sz lb kd pu ly ex he; cases he <;> rfl)
      | (intro k st sz lb kd pu ly ex he; cases he <;> rfl)
      | (intro k st pg lb pu he; cases he <;> exact ⟨rfl, by omega⟩)
      | (intro lk rk he; cases he <;> omega) | (intro r he; cases he <;> omega)
      | (intro r he; cases he <;> omega)
      | (intro he; cases he <;> omega)
      | (intro r tg he; cases he <;> (first
          | exact Or.inl ⟨by omega, rfl, by omega⟩ | exact Or.inr (Or.inl ⟨by omega, rfl, by omega⟩)
          | exact Or.inr (Or.inr ⟨by omega, rfl, by omega⟩)))
      | (intro tg he; cases he <;> (first
          | exact Or.inl ⟨by omega, by omega⟩ | exact Or.inr (Or.inl ⟨by omega, by omega⟩)
          | exact Or.inr (Or.inr (by omega))))
      | (intro hpc; first
          | exact ⟨_, 8, 0, _, _, _, (fun _ => some (0, 1)), false, rfl, rfl, rfl⟩
          | (exfalso; omega))
      | (intro hpc; first
          | exact ⟨1, 9, 3, 0, 0, rfl, rfl, rfl⟩
          | (exfalso; omega))
  by_cases hr123 : k < 124
  · obtain ⟨kk, rfl⟩ : ∃ kk, k = 123 + kk := ⟨k - 123, by omega⟩
    rw [pBigS_released (show kk < 1 by omega)] at hs0
    have hkk123 : kk < 1 := by omega
    interval_cases kk <;>
      simp only [pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAllocFailSeg, pBigAccessSeg,
        pBigSwapSeg, pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg, pBigProtectSeg, pBigRevokeSeg,
        pBigGrantSeg, pBigShareSeg, pBigCtEqSeg, pBigReleasedSeg, pBigHashSeg, pBigMacSeg,
        pBigFenceSeg, pBigLockSeg, pBigMarkSeg, pBigAssertSeg, pBigSwitchSeg, pBigAuthSeg,
        pBigTailSeg, allocPairBody, allocOpBody, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hs0 <;>
      subst hs0 <;> simp only [elaborateStmt, elaborateOperand] at hi2 <;> rw [hi] at hi2 <;>
      simp only [Option.some.injEq] at hi2 <;> subst hi2 <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
      | (intro k sz lb kd pu ly ex he; cases he <;> rfl)
      | (intro k st sz lb kd pu ly ex he; cases he <;> rfl)
      | (intro k st pg lb pu he; cases he <;> exact ⟨rfl, by omega⟩)
      | (intro lk rk he; cases he <;> omega) | (intro r he; cases he <;> omega)
      | (intro r he; cases he <;> omega)
      | (intro he; cases he <;> omega)
      | (intro r tg he; cases he <;> (first
          | exact Or.inl ⟨by omega, rfl, by omega⟩ | exact Or.inr (Or.inl ⟨by omega, rfl, by omega⟩)
          | exact Or.inr (Or.inr ⟨by omega, rfl, by omega⟩)))
      | (intro tg he; cases he <;> (first
          | exact Or.inl ⟨by omega, by omega⟩ | exact Or.inr (Or.inl ⟨by omega, by omega⟩)
          | exact Or.inr (Or.inr (by omega))))
      | (intro hpc; first
          | exact ⟨_, 8, 0, _, _, _, (fun _ => some (0, 1)), false, rfl, rfl, rfl⟩
          | (exfalso; omega))
      | (intro hpc; first
          | exact ⟨1, 9, 3, 0, 0, rfl, rfl, rfl⟩
          | (exfalso; omega))
  by_cases hr124 : k < 127
  · obtain ⟨kk, rfl⟩ : ∃ kk, k = 124 + kk := ⟨k - 124, by omega⟩
    rw [pBigS_hash (show kk < 3 by omega)] at hs0
    have hkk124 : kk < 3 := by omega
    interval_cases kk <;>
      simp only [pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAllocFailSeg, pBigAccessSeg,
        pBigSwapSeg, pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg, pBigProtectSeg, pBigRevokeSeg,
        pBigGrantSeg, pBigShareSeg, pBigCtEqSeg, pBigReleasedSeg, pBigHashSeg, pBigMacSeg,
        pBigFenceSeg, pBigLockSeg, pBigMarkSeg, pBigAssertSeg, pBigSwitchSeg, pBigAuthSeg,
        pBigTailSeg, allocPairBody, allocOpBody, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hs0 <;>
      subst hs0 <;> simp only [elaborateStmt, elaborateOperand] at hi2 <;> rw [hi] at hi2 <;>
      simp only [Option.some.injEq] at hi2 <;> subst hi2 <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
      | (intro k sz lb kd pu ly ex he; cases he <;> rfl)
      | (intro k st sz lb kd pu ly ex he; cases he <;> rfl)
      | (intro k st pg lb pu he; cases he <;> exact ⟨rfl, by omega⟩)
      | (intro lk rk he; cases he <;> omega) | (intro r he; cases he <;> omega)
      | (intro r he; cases he <;> omega)
      | (intro he; cases he <;> omega)
      | (intro r tg he; cases he <;> (first
          | exact Or.inl ⟨by omega, rfl, by omega⟩ | exact Or.inr (Or.inl ⟨by omega, rfl, by omega⟩)
          | exact Or.inr (Or.inr ⟨by omega, rfl, by omega⟩)))
      | (intro tg he; cases he <;> (first
          | exact Or.inl ⟨by omega, by omega⟩ | exact Or.inr (Or.inl ⟨by omega, by omega⟩)
          | exact Or.inr (Or.inr (by omega))))
      | (intro hpc; first
          | exact ⟨_, 8, 0, _, _, _, (fun _ => some (0, 1)), false, rfl, rfl, rfl⟩
          | (exfalso; omega))
      | (intro hpc; first
          | exact ⟨1, 9, 3, 0, 0, rfl, rfl, rfl⟩
          | (exfalso; omega))
  by_cases hr127 : k < 134
  · obtain ⟨kk, rfl⟩ : ∃ kk, k = 127 + kk := ⟨k - 127, by omega⟩
    rw [pBigS_mac (show kk < 7 by omega)] at hs0
    have hkk127 : kk < 7 := by omega
    interval_cases kk <;>
      simp only [pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAllocFailSeg, pBigAccessSeg,
        pBigSwapSeg, pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg, pBigProtectSeg, pBigRevokeSeg,
        pBigGrantSeg, pBigShareSeg, pBigCtEqSeg, pBigReleasedSeg, pBigHashSeg, pBigMacSeg,
        pBigFenceSeg, pBigLockSeg, pBigMarkSeg, pBigAssertSeg, pBigSwitchSeg, pBigAuthSeg,
        pBigTailSeg, allocPairBody, allocOpBody, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hs0 <;>
      subst hs0 <;> simp only [elaborateStmt, elaborateOperand] at hi2 <;> rw [hi] at hi2 <;>
      simp only [Option.some.injEq] at hi2 <;> subst hi2 <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
      | (intro k sz lb kd pu ly ex he; cases he <;> rfl)
      | (intro k st sz lb kd pu ly ex he; cases he <;> rfl)
      | (intro k st pg lb pu he; cases he <;> exact ⟨rfl, by omega⟩)
      | (intro lk rk he; cases he <;> omega) | (intro r he; cases he <;> omega)
      | (intro r he; cases he <;> omega)
      | (intro he; cases he <;> omega)
      | (intro r tg he; cases he <;> (first
          | exact Or.inl ⟨by omega, rfl, by omega⟩ | exact Or.inr (Or.inl ⟨by omega, rfl, by omega⟩)
          | exact Or.inr (Or.inr ⟨by omega, rfl, by omega⟩)))
      | (intro tg he; cases he <;> (first
          | exact Or.inl ⟨by omega, by omega⟩ | exact Or.inr (Or.inl ⟨by omega, by omega⟩)
          | exact Or.inr (Or.inr (by omega))))
      | (intro hpc; first
          | exact ⟨_, 8, 0, _, _, _, (fun _ => some (0, 1)), false, rfl, rfl, rfl⟩
          | (exfalso; omega))
      | (intro hpc; first
          | exact ⟨1, 9, 3, 0, 0, rfl, rfl, rfl⟩
          | (exfalso; omega))
  by_cases hr134 : k < 135
  · obtain ⟨kk, rfl⟩ : ∃ kk, k = 134 + kk := ⟨k - 134, by omega⟩
    rw [pBigS_fence (show kk < 1 by omega)] at hs0
    have hkk134 : kk < 1 := by omega
    interval_cases kk <;>
      simp only [pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAllocFailSeg, pBigAccessSeg,
        pBigSwapSeg, pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg, pBigProtectSeg, pBigRevokeSeg,
        pBigGrantSeg, pBigShareSeg, pBigCtEqSeg, pBigReleasedSeg, pBigHashSeg, pBigMacSeg,
        pBigFenceSeg, pBigLockSeg, pBigMarkSeg, pBigAssertSeg, pBigSwitchSeg, pBigAuthSeg,
        pBigTailSeg, allocPairBody, allocOpBody, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hs0 <;>
      subst hs0 <;> simp only [elaborateStmt, elaborateOperand] at hi2 <;> rw [hi] at hi2 <;>
      simp only [Option.some.injEq] at hi2 <;> subst hi2 <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
      | (intro k sz lb kd pu ly ex he; cases he <;> rfl)
      | (intro k st sz lb kd pu ly ex he; cases he <;> rfl)
      | (intro k st pg lb pu he; cases he <;> exact ⟨rfl, by omega⟩)
      | (intro lk rk he; cases he <;> omega) | (intro r he; cases he <;> omega)
      | (intro r he; cases he <;> omega)
      | (intro he; cases he <;> omega)
      | (intro r tg he; cases he <;> (first
          | exact Or.inl ⟨by omega, rfl, by omega⟩ | exact Or.inr (Or.inl ⟨by omega, rfl, by omega⟩)
          | exact Or.inr (Or.inr ⟨by omega, rfl, by omega⟩)))
      | (intro tg he; cases he <;> (first
          | exact Or.inl ⟨by omega, by omega⟩ | exact Or.inr (Or.inl ⟨by omega, by omega⟩)
          | exact Or.inr (Or.inr (by omega))))
      | (intro hpc; first
          | exact ⟨_, 8, 0, _, _, _, (fun _ => some (0, 1)), false, rfl, rfl, rfl⟩
          | (exfalso; omega))
      | (intro hpc; first
          | exact ⟨1, 9, 3, 0, 0, rfl, rfl, rfl⟩
          | (exfalso; omega))
  by_cases hr135 : k < 137
  · obtain ⟨kk, rfl⟩ : ∃ kk, k = 135 + kk := ⟨k - 135, by omega⟩
    rw [pBigS_lock (show kk < 2 by omega)] at hs0
    have hkk135 : kk < 2 := by omega
    interval_cases kk <;>
      simp only [pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAllocFailSeg, pBigAccessSeg,
        pBigSwapSeg, pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg, pBigProtectSeg, pBigRevokeSeg,
        pBigGrantSeg, pBigShareSeg, pBigCtEqSeg, pBigReleasedSeg, pBigHashSeg, pBigMacSeg,
        pBigFenceSeg, pBigLockSeg, pBigMarkSeg, pBigAssertSeg, pBigSwitchSeg, pBigAuthSeg,
        pBigTailSeg, allocPairBody, allocOpBody, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hs0 <;>
      subst hs0 <;> simp only [elaborateStmt, elaborateOperand] at hi2 <;> rw [hi] at hi2 <;>
      simp only [Option.some.injEq] at hi2 <;> subst hi2 <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
      | (intro k sz lb kd pu ly ex he; cases he <;> rfl)
      | (intro k st sz lb kd pu ly ex he; cases he <;> rfl)
      | (intro k st pg lb pu he; cases he <;> exact ⟨rfl, by omega⟩)
      | (intro lk rk he; cases he <;> omega) | (intro r he; cases he <;> omega)
      | (intro r he; cases he <;> omega)
      | (intro he; cases he <;> omega)
      | (intro r tg he; cases he <;> (first
          | exact Or.inl ⟨by omega, rfl, by omega⟩ | exact Or.inr (Or.inl ⟨by omega, rfl, by omega⟩)
          | exact Or.inr (Or.inr ⟨by omega, rfl, by omega⟩)))
      | (intro tg he; cases he <;> (first
          | exact Or.inl ⟨by omega, by omega⟩ | exact Or.inr (Or.inl ⟨by omega, by omega⟩)
          | exact Or.inr (Or.inr (by omega))))
      | (intro hpc; first
          | exact ⟨_, 8, 0, _, _, _, (fun _ => some (0, 1)), false, rfl, rfl, rfl⟩
          | (exfalso; omega))
      | (intro hpc; first
          | exact ⟨1, 9, 3, 0, 0, rfl, rfl, rfl⟩
          | (exfalso; omega))
  by_cases hr137 : k < 139
  · obtain ⟨kk, rfl⟩ : ∃ kk, k = 137 + kk := ⟨k - 137, by omega⟩
    rw [pBigS_mark (show kk < 2 by omega)] at hs0
    have hkk137 : kk < 2 := by omega
    interval_cases kk <;>
      simp only [pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAllocFailSeg, pBigAccessSeg,
        pBigSwapSeg, pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg, pBigProtectSeg, pBigRevokeSeg,
        pBigGrantSeg, pBigShareSeg, pBigCtEqSeg, pBigReleasedSeg, pBigHashSeg, pBigMacSeg,
        pBigFenceSeg, pBigLockSeg, pBigMarkSeg, pBigAssertSeg, pBigSwitchSeg, pBigAuthSeg,
        pBigTailSeg, allocPairBody, allocOpBody, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hs0 <;>
      subst hs0 <;> simp only [elaborateStmt, elaborateOperand] at hi2 <;> rw [hi] at hi2 <;>
      simp only [Option.some.injEq] at hi2 <;> subst hi2 <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
      | (intro k sz lb kd pu ly ex he; cases he <;> rfl)
      | (intro k st sz lb kd pu ly ex he; cases he <;> rfl)
      | (intro k st pg lb pu he; cases he <;> exact ⟨rfl, by omega⟩)
      | (intro lk rk he; cases he <;> omega) | (intro r he; cases he <;> omega)
      | (intro r he; cases he <;> omega)
      | (intro he; cases he <;> omega)
      | (intro r tg he; cases he <;> (first
          | exact Or.inl ⟨by omega, rfl, by omega⟩ | exact Or.inr (Or.inl ⟨by omega, rfl, by omega⟩)
          | exact Or.inr (Or.inr ⟨by omega, rfl, by omega⟩)))
      | (intro tg he; cases he <;> (first
          | exact Or.inl ⟨by omega, by omega⟩ | exact Or.inr (Or.inl ⟨by omega, by omega⟩)
          | exact Or.inr (Or.inr (by omega))))
      | (intro hpc; first
          | exact ⟨_, 8, 0, _, _, _, (fun _ => some (0, 1)), false, rfl, rfl, rfl⟩
          | (exfalso; omega))
      | (intro hpc; first
          | exact ⟨1, 9, 3, 0, 0, rfl, rfl, rfl⟩
          | (exfalso; omega))
  by_cases hr139 : k < 141
  · obtain ⟨kk, rfl⟩ : ∃ kk, k = 139 + kk := ⟨k - 139, by omega⟩
    rw [pBigS_assert (show kk < 2 by omega)] at hs0
    have hkk139 : kk < 2 := by omega
    interval_cases kk <;>
      simp only [pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAllocFailSeg, pBigAccessSeg,
        pBigSwapSeg, pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg, pBigProtectSeg, pBigRevokeSeg,
        pBigGrantSeg, pBigShareSeg, pBigCtEqSeg, pBigReleasedSeg, pBigHashSeg, pBigMacSeg,
        pBigFenceSeg, pBigLockSeg, pBigMarkSeg, pBigAssertSeg, pBigSwitchSeg, pBigAuthSeg,
        pBigTailSeg, allocPairBody, allocOpBody, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hs0 <;>
      subst hs0 <;> simp only [elaborateStmt, elaborateOperand] at hi2 <;> rw [hi] at hi2 <;>
      simp only [Option.some.injEq] at hi2 <;> subst hi2 <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
      | (intro k sz lb kd pu ly ex he; cases he <;> rfl)
      | (intro k st sz lb kd pu ly ex he; cases he <;> rfl)
      | (intro k st pg lb pu he; cases he <;> exact ⟨rfl, by omega⟩)
      | (intro lk rk he; cases he <;> omega) | (intro r he; cases he <;> omega)
      | (intro r he; cases he <;> omega)
      | (intro he; cases he <;> omega)
      | (intro r tg he; cases he <;> (first
          | exact Or.inl ⟨by omega, rfl, by omega⟩ | exact Or.inr (Or.inl ⟨by omega, rfl, by omega⟩)
          | exact Or.inr (Or.inr ⟨by omega, rfl, by omega⟩)))
      | (intro tg he; cases he <;> (first
          | exact Or.inl ⟨by omega, by omega⟩ | exact Or.inr (Or.inl ⟨by omega, by omega⟩)
          | exact Or.inr (Or.inr (by omega))))
      | (intro hpc; first
          | exact ⟨_, 8, 0, _, _, _, (fun _ => some (0, 1)), false, rfl, rfl, rfl⟩
          | (exfalso; omega))
      | (intro hpc; first
          | exact ⟨1, 9, 3, 0, 0, rfl, rfl, rfl⟩
          | (exfalso; omega))
  by_cases hr141 : k < 143
  · obtain ⟨kk, rfl⟩ : ∃ kk, k = 141 + kk := ⟨k - 141, by omega⟩
    rw [pBigS_switch (show kk < 2 by omega)] at hs0
    have hkk141 : kk < 2 := by omega
    interval_cases kk <;>
      simp only [pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAllocFailSeg, pBigAccessSeg,
        pBigSwapSeg, pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg, pBigProtectSeg, pBigRevokeSeg,
        pBigGrantSeg, pBigShareSeg, pBigCtEqSeg, pBigReleasedSeg, pBigHashSeg, pBigMacSeg,
        pBigFenceSeg, pBigLockSeg, pBigMarkSeg, pBigAssertSeg, pBigSwitchSeg, pBigAuthSeg,
        pBigTailSeg, allocPairBody, allocOpBody, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hs0 <;>
      subst hs0 <;> simp only [elaborateStmt, elaborateOperand] at hi2 <;> rw [hi] at hi2 <;>
      simp only [Option.some.injEq] at hi2 <;> subst hi2 <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
      | (intro k sz lb kd pu ly ex he; cases he <;> rfl)
      | (intro k st sz lb kd pu ly ex he; cases he <;> rfl)
      | (intro k st pg lb pu he; cases he <;> exact ⟨rfl, by omega⟩)
      | (intro lk rk he; cases he <;> omega) | (intro r he; cases he <;> omega)
      | (intro r he; cases he <;> omega)
      | (intro he; cases he <;> omega)
      | (intro r tg he; cases he <;> (first
          | exact Or.inl ⟨by omega, rfl, by omega⟩ | exact Or.inr (Or.inl ⟨by omega, rfl, by omega⟩)
          | exact Or.inr (Or.inr ⟨by omega, rfl, by omega⟩)))
      | (intro tg he; cases he <;> (first
          | exact Or.inl ⟨by omega, by omega⟩ | exact Or.inr (Or.inl ⟨by omega, by omega⟩)
          | exact Or.inr (Or.inr (by omega))))
      | (intro hpc; first
          | exact ⟨_, 8, 0, _, _, _, (fun _ => some (0, 1)), false, rfl, rfl, rfl⟩
          | (exfalso; omega))
      | (intro hpc; first
          | exact ⟨1, 9, 3, 0, 0, rfl, rfl, rfl⟩
          | (exfalso; omega))
  by_cases hr143 : k < 147
  · obtain ⟨kk, rfl⟩ : ∃ kk, k = 143 + kk := ⟨k - 143, by omega⟩
    rw [pBigS_auth (show kk < 4 by omega)] at hs0
    have hkk143 : kk < 4 := by omega
    interval_cases kk <;>
      simp only [pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAllocFailSeg, pBigAccessSeg,
        pBigSwapSeg, pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg, pBigProtectSeg, pBigRevokeSeg,
        pBigGrantSeg, pBigShareSeg, pBigCtEqSeg, pBigReleasedSeg, pBigHashSeg, pBigMacSeg,
        pBigFenceSeg, pBigLockSeg, pBigMarkSeg, pBigAssertSeg, pBigSwitchSeg, pBigAuthSeg,
        pBigTailSeg, allocPairBody, allocOpBody, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hs0 <;>
      subst hs0 <;> simp only [elaborateStmt, elaborateOperand] at hi2 <;> rw [hi] at hi2 <;>
      simp only [Option.some.injEq] at hi2 <;> subst hi2 <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
      | (intro k sz lb kd pu ly ex he; cases he <;> rfl)
      | (intro k st sz lb kd pu ly ex he; cases he <;> rfl)
      | (intro k st pg lb pu he; cases he <;> exact ⟨rfl, by omega⟩)
      | (intro lk rk he; cases he <;> omega) | (intro r he; cases he <;> omega)
      | (intro r he; cases he <;> omega)
      | (intro he; cases he <;> omega)
      | (intro r tg he; cases he <;> (first
          | exact Or.inl ⟨by omega, rfl, by omega⟩ | exact Or.inr (Or.inl ⟨by omega, rfl, by omega⟩)
          | exact Or.inr (Or.inr ⟨by omega, rfl, by omega⟩)))
      | (intro tg he; cases he <;> (first
          | exact Or.inl ⟨by omega, by omega⟩ | exact Or.inr (Or.inl ⟨by omega, by omega⟩)
          | exact Or.inr (Or.inr (by omega))))
      | (intro hpc; first
          | exact ⟨_, 8, 0, _, _, _, (fun _ => some (0, 1)), false, rfl, rfl, rfl⟩
          | (exfalso; omega))
      | (intro hpc; first
          | exact ⟨1, 9, 3, 0, 0, rfl, rfl, rfl⟩
          | (exfalso; omega))
  · obtain ⟨kk, rfl⟩ : ∃ kk, k = 147 + kk := ⟨k - 147, by omega⟩
    rw [pBigS_tail (show kk < 1 by omega)] at hs0
    have hkk147 : kk < 1 := by omega
    interval_cases kk <;>
      simp only [pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAllocFailSeg, pBigAccessSeg,
        pBigSwapSeg, pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg, pBigProtectSeg, pBigRevokeSeg,
        pBigGrantSeg, pBigShareSeg, pBigCtEqSeg, pBigReleasedSeg, pBigHashSeg, pBigMacSeg,
        pBigFenceSeg, pBigLockSeg, pBigMarkSeg, pBigAssertSeg, pBigSwitchSeg, pBigAuthSeg,
        pBigTailSeg, allocPairBody, allocOpBody, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hs0 <;>
      subst hs0 <;> simp only [elaborateStmt, elaborateOperand] at hi2 <;> rw [hi] at hi2 <;>
      simp only [Option.some.injEq] at hi2 <;> subst hi2 <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
      | (intro k sz lb kd pu ly ex he; cases he <;> rfl)
      | (intro k st sz lb kd pu ly ex he; cases he <;> rfl)
      | (intro k st pg lb pu he; cases he <;> exact ⟨rfl, by omega⟩)
      | (intro lk rk he; cases he <;> omega) | (intro r he; cases he <;> omega)
      | (intro r he; cases he <;> omega)
      | (intro he; cases he <;> omega)
      | (intro r tg he; cases he <;> (first
          | exact Or.inl ⟨by omega, rfl, by omega⟩ | exact Or.inr (Or.inl ⟨by omega, rfl, by omega⟩)
          | exact Or.inr (Or.inr ⟨by omega, rfl, by omega⟩)))
      | (intro tg he; cases he <;> (first
          | exact Or.inl ⟨by omega, by omega⟩ | exact Or.inr (Or.inl ⟨by omega, by omega⟩)
          | exact Or.inr (Or.inr (by omega))))
      | (intro hpc; first
          | exact ⟨_, 8, 0, _, _, _, (fun _ => some (0, 1)), false, rfl, rfl, rfl⟩
          | (exfalso; omega))
      | (intro hpc; first
          | exact ⟨1, 9, 3, 0, 0, rfl, rfl, rfl⟩
          | (exfalso; omega))

end Gabbro.Core.Goal.M1
