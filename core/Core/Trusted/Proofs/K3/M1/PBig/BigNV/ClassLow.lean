module

public import Core.Trusted.Proofs.K3.M1.PBig.Big.Code
public import Core.Trusted.Proofs.K3.M1.PBig.Big.Index3
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-- The instruction classification of `p_big` at body offsets below `94`. -/
theorem pBig_class_low {M : CodeModel} (hM : M.elaborate = elaborateText) {pc : Nat}
    {i : Instr} (hi : (M.code p_big).instr pc = some i)
    (hpcrange : pBigBase ≤ pc ∧ pc ≤ pBigBase + 147)
    (hpc93 : pc ≤ pBigBase + 93) :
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
  by_cases hr0 : k < 4
  · obtain ⟨kk, hkk⟩ : ∃ kk, k = 0 + kk := ⟨k - 0, by omega⟩
    subst hkk
    rw [pBigS_branch (show kk < 4 by omega)] at hs0
    have hkk0 : kk < 4 := by omega
    interval_cases kk <;>
      simp only [pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAllocFailSeg,
        pBigAccessSeg, pBigSwapSeg, pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg,
        pBigProtectSeg, pBigRevokeSeg, pBigGrantSeg, pBigShareSeg, pBigCtEqSeg,
        pBigReleasedSeg, pBigHashSeg, pBigMacSeg, pBigFenceSeg, pBigLockSeg,
        pBigMarkSeg, pBigAssertSeg, pBigSwitchSeg, pBigAuthSeg, pBigTailSeg,
        allocPairBody, allocOpBody, List.getElem?_cons_succ, List.getElem?_cons_zero,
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
  by_cases hr4 : k < 22
  · obtain ⟨kk, hkk⟩ : ∃ kk, k = 4 + kk := ⟨k - 4, by omega⟩
    subst hkk
    rw [pBigS_cryptoWrap (show kk < 18 by omega)] at hs0
    have hkk4 : kk < 18 := by omega
    interval_cases kk <;>
      simp only [pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAllocFailSeg,
        pBigAccessSeg, pBigSwapSeg, pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg,
        pBigProtectSeg, pBigRevokeSeg, pBigGrantSeg, pBigShareSeg, pBigCtEqSeg,
        pBigReleasedSeg, pBigHashSeg, pBigMacSeg, pBigFenceSeg, pBigLockSeg,
        pBigMarkSeg, pBigAssertSeg, pBigSwitchSeg, pBigAuthSeg, pBigTailSeg,
        allocPairBody, allocOpBody, List.getElem?_cons_succ, List.getElem?_cons_zero,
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
  by_cases hr22 : k < 27
  · obtain ⟨kk, hkk⟩ : ∃ kk, k = 22 + kk := ⟨k - 22, by omega⟩
    subst hkk
    rw [pBigS_allocFree1 (show kk < 5 by omega)] at hs0
    have hkk22 : kk < 5 := by omega
    interval_cases kk <;>
      simp only [pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAllocFailSeg,
        pBigAccessSeg, pBigSwapSeg, pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg,
        pBigProtectSeg, pBigRevokeSeg, pBigGrantSeg, pBigShareSeg, pBigCtEqSeg,
        pBigReleasedSeg, pBigHashSeg, pBigMacSeg, pBigFenceSeg, pBigLockSeg,
        pBigMarkSeg, pBigAssertSeg, pBigSwitchSeg, pBigAuthSeg, pBigTailSeg,
        allocPairBody, allocOpBody, List.getElem?_cons_succ, List.getElem?_cons_zero,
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
  by_cases hr27 : k < 29
  · obtain ⟨kk, hkk⟩ : ∃ kk, k = 27 + kk := ⟨k - 27, by omega⟩
    subst hkk
    rw [pBigS_allocFail (show kk < 2 by omega)] at hs0
    have hkk27 : kk < 2 := by omega
    interval_cases kk <;>
      simp only [pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAllocFailSeg,
        pBigAccessSeg, pBigSwapSeg, pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg,
        pBigProtectSeg, pBigRevokeSeg, pBigGrantSeg, pBigShareSeg, pBigCtEqSeg,
        pBigReleasedSeg, pBigHashSeg, pBigMacSeg, pBigFenceSeg, pBigLockSeg,
        pBigMarkSeg, pBigAssertSeg, pBigSwitchSeg, pBigAuthSeg, pBigTailSeg,
        allocPairBody, allocOpBody, List.getElem?_cons_succ, List.getElem?_cons_zero,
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
  by_cases hr29 : k < 38
  · obtain ⟨kk, hkk⟩ : ∃ kk, k = 29 + kk := ⟨k - 29, by omega⟩
    subst hkk
    rw [pBigS_access (show kk < 9 by omega)] at hs0
    have hkk29 : kk < 9 := by omega
    interval_cases kk <;>
      simp only [pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAllocFailSeg,
        pBigAccessSeg, pBigSwapSeg, pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg,
        pBigProtectSeg, pBigRevokeSeg, pBigGrantSeg, pBigShareSeg, pBigCtEqSeg,
        pBigReleasedSeg, pBigHashSeg, pBigMacSeg, pBigFenceSeg, pBigLockSeg,
        pBigMarkSeg, pBigAssertSeg, pBigSwitchSeg, pBigAuthSeg, pBigTailSeg,
        allocPairBody, allocOpBody, List.getElem?_cons_succ, List.getElem?_cons_zero,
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
  by_cases hr38 : k < 47
  · obtain ⟨kk, hkk⟩ : ∃ kk, k = 38 + kk := ⟨k - 38, by omega⟩
    subst hkk
    rw [pBigS_swap (show kk < 9 by omega)] at hs0
    have hkk38 : kk < 9 := by omega
    interval_cases kk <;>
      simp only [pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAllocFailSeg,
        pBigAccessSeg, pBigSwapSeg, pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg,
        pBigProtectSeg, pBigRevokeSeg, pBigGrantSeg, pBigShareSeg, pBigCtEqSeg,
        pBigReleasedSeg, pBigHashSeg, pBigMacSeg, pBigFenceSeg, pBigLockSeg,
        pBigMarkSeg, pBigAssertSeg, pBigSwitchSeg, pBigAuthSeg, pBigTailSeg,
        allocPairBody, allocOpBody, List.getElem?_cons_succ, List.getElem?_cons_zero,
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
  by_cases hr47 : k < 52
  · obtain ⟨kk, hkk⟩ : ∃ kk, k = 47 + kk := ⟨k - 47, by omega⟩
    subst hkk
    rw [pBigS_allocFree2 (show kk < 5 by omega)] at hs0
    have hkk47 : kk < 5 := by omega
    interval_cases kk <;>
      simp only [pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAllocFailSeg,
        pBigAccessSeg, pBigSwapSeg, pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg,
        pBigProtectSeg, pBigRevokeSeg, pBigGrantSeg, pBigShareSeg, pBigCtEqSeg,
        pBigReleasedSeg, pBigHashSeg, pBigMacSeg, pBigFenceSeg, pBigLockSeg,
        pBigMarkSeg, pBigAssertSeg, pBigSwitchSeg, pBigAuthSeg, pBigTailSeg,
        allocPairBody, allocOpBody, List.getElem?_cons_succ, List.getElem?_cons_zero,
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
  by_cases hr52 : k < 60
  · obtain ⟨kk, hkk⟩ : ∃ kk, k = 52 + kk := ⟨k - 52, by omega⟩
    subst hkk
    rw [pBigS_quarantine (show kk < 8 by omega)] at hs0
    have hkk52 : kk < 8 := by omega
    interval_cases kk <;>
      simp only [pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAllocFailSeg,
        pBigAccessSeg, pBigSwapSeg, pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg,
        pBigProtectSeg, pBigRevokeSeg, pBigGrantSeg, pBigShareSeg, pBigCtEqSeg,
        pBigReleasedSeg, pBigHashSeg, pBigMacSeg, pBigFenceSeg, pBigLockSeg,
        pBigMarkSeg, pBigAssertSeg, pBigSwitchSeg, pBigAuthSeg, pBigTailSeg,
        allocPairBody, allocOpBody, List.getElem?_cons_succ, List.getElem?_cons_zero,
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
  by_cases hr60 : k < 69
  · obtain ⟨kk, hkk⟩ : ∃ kk, k = 60 + kk := ⟨k - 60, by omega⟩
    subst hkk
    rw [pBigS_erase (show kk < 9 by omega)] at hs0
    have hkk60 : kk < 9 := by omega
    interval_cases kk <;>
      simp only [pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAllocFailSeg,
        pBigAccessSeg, pBigSwapSeg, pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg,
        pBigProtectSeg, pBigRevokeSeg, pBigGrantSeg, pBigShareSeg, pBigCtEqSeg,
        pBigReleasedSeg, pBigHashSeg, pBigMacSeg, pBigFenceSeg, pBigLockSeg,
        pBigMarkSeg, pBigAssertSeg, pBigSwitchSeg, pBigAuthSeg, pBigTailSeg,
        allocPairBody, allocOpBody, List.getElem?_cons_succ, List.getElem?_cons_zero,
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
  by_cases hr69 : k < 78
  · obtain ⟨kk, hkk⟩ : ∃ kk, k = 69 + kk := ⟨k - 69, by omega⟩
    subst hkk
    rw [pBigS_persist (show kk < 9 by omega)] at hs0
    have hkk69 : kk < 9 := by omega
    interval_cases kk <;>
      simp only [pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAllocFailSeg,
        pBigAccessSeg, pBigSwapSeg, pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg,
        pBigProtectSeg, pBigRevokeSeg, pBigGrantSeg, pBigShareSeg, pBigCtEqSeg,
        pBigReleasedSeg, pBigHashSeg, pBigMacSeg, pBigFenceSeg, pBigLockSeg,
        pBigMarkSeg, pBigAssertSeg, pBigSwitchSeg, pBigAuthSeg, pBigTailSeg,
        allocPairBody, allocOpBody, List.getElem?_cons_succ, List.getElem?_cons_zero,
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
  by_cases hr78 : k < 86
  · obtain ⟨kk, hkk⟩ : ∃ kk, k = 78 + kk := ⟨k - 78, by omega⟩
    subst hkk
    rw [pBigS_protect (show kk < 8 by omega)] at hs0
    have hkk78 : kk < 8 := by omega
    interval_cases kk <;>
      simp only [pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAllocFailSeg,
        pBigAccessSeg, pBigSwapSeg, pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg,
        pBigProtectSeg, pBigRevokeSeg, pBigGrantSeg, pBigShareSeg, pBigCtEqSeg,
        pBigReleasedSeg, pBigHashSeg, pBigMacSeg, pBigFenceSeg, pBigLockSeg,
        pBigMarkSeg, pBigAssertSeg, pBigSwitchSeg, pBigAuthSeg, pBigTailSeg,
        allocPairBody, allocOpBody, List.getElem?_cons_succ, List.getElem?_cons_zero,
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
  by_cases hr86 : k < 94
  · obtain ⟨kk, hkk⟩ : ∃ kk, k = 86 + kk := ⟨k - 86, by omega⟩
    subst hkk
    rw [pBigS_revoke (show kk < 8 by omega)] at hs0
    have hkk86 : kk < 8 := by omega
    interval_cases kk <;>
      simp only [pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAllocFailSeg,
        pBigAccessSeg, pBigSwapSeg, pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg,
        pBigProtectSeg, pBigRevokeSeg, pBigGrantSeg, pBigShareSeg, pBigCtEqSeg,
        pBigReleasedSeg, pBigHashSeg, pBigMacSeg, pBigFenceSeg, pBigLockSeg,
        pBigMarkSeg, pBigAssertSeg, pBigSwitchSeg, pBigAuthSeg, pBigTailSeg,
        allocPairBody, allocOpBody, List.getElem?_cons_succ, List.getElem?_cons_zero,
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
  exfalso
  omega

end Gabbro.Core.Goal.M1
