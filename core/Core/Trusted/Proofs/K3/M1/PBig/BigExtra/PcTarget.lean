module

public import Core.Trusted.Proofs.K3.M1.PBig.Big.Index3
public import Core.Trusted.Proofs.K3.M1.PBig.Big.Code
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-- Every jump or branch target in the body of `p_big` is at most
    `pBigBase + 142`. -/
theorem pBigS_target_le {s : Stmt} (hs : s ∈ pBigS) {t : Nat}
    (ht : s = .jump t ∨ ∃ r, s = .branch r t) : t ≤ pBigBase + 142 := by
  obtain ⟨idx, hidx, hsidx⟩ := List.mem_iff_getElem.mp hs
  have hs0 : pBigS[idx]? = some s := by
    rw [List.getElem?_eq_getElem hidx, hsidx]
  have hlt : idx < 148 := by
    have h2 := hidx
    rw [pBigS_length] at h2
    exact h2
  by_cases hr0 : idx < 4
  · obtain ⟨kk, hkk⟩ : ∃ kk, idx = 0 + kk := ⟨idx - 0, by omega⟩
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
      (try simp only [Option.some.injEq] at hs0) <;> subst hs0 <;>
      rcases ht with ht | ⟨r, ht⟩ <;> cases ht <;> omega
  by_cases hr4 : idx < 22
  · obtain ⟨kk, hkk⟩ : ∃ kk, idx = 4 + kk := ⟨idx - 4, by omega⟩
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
      (try simp only [Option.some.injEq] at hs0) <;> subst hs0 <;>
      rcases ht with ht | ⟨r, ht⟩ <;> cases ht <;> omega
  by_cases hr22 : idx < 27
  · obtain ⟨kk, hkk⟩ : ∃ kk, idx = 22 + kk := ⟨idx - 22, by omega⟩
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
      (try simp only [Option.some.injEq] at hs0) <;> subst hs0 <;>
      rcases ht with ht | ⟨r, ht⟩ <;> cases ht <;> omega
  by_cases hr27 : idx < 29
  · obtain ⟨kk, hkk⟩ : ∃ kk, idx = 27 + kk := ⟨idx - 27, by omega⟩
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
      (try simp only [Option.some.injEq] at hs0) <;> subst hs0 <;>
      rcases ht with ht | ⟨r, ht⟩ <;> cases ht <;> omega
  by_cases hr29 : idx < 38
  · obtain ⟨kk, hkk⟩ : ∃ kk, idx = 29 + kk := ⟨idx - 29, by omega⟩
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
      (try simp only [Option.some.injEq] at hs0) <;> subst hs0 <;>
      rcases ht with ht | ⟨r, ht⟩ <;> cases ht <;> omega
  by_cases hr38 : idx < 47
  · obtain ⟨kk, hkk⟩ : ∃ kk, idx = 38 + kk := ⟨idx - 38, by omega⟩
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
      (try simp only [Option.some.injEq] at hs0) <;> subst hs0 <;>
      rcases ht with ht | ⟨r, ht⟩ <;> cases ht <;> omega
  by_cases hr47 : idx < 52
  · obtain ⟨kk, hkk⟩ : ∃ kk, idx = 47 + kk := ⟨idx - 47, by omega⟩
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
      (try simp only [Option.some.injEq] at hs0) <;> subst hs0 <;>
      rcases ht with ht | ⟨r, ht⟩ <;> cases ht <;> omega
  by_cases hr52 : idx < 60
  · obtain ⟨kk, hkk⟩ : ∃ kk, idx = 52 + kk := ⟨idx - 52, by omega⟩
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
      (try simp only [Option.some.injEq] at hs0) <;> subst hs0 <;>
      rcases ht with ht | ⟨r, ht⟩ <;> cases ht <;> omega
  by_cases hr60 : idx < 69
  · obtain ⟨kk, hkk⟩ : ∃ kk, idx = 60 + kk := ⟨idx - 60, by omega⟩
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
      (try simp only [Option.some.injEq] at hs0) <;> subst hs0 <;>
      rcases ht with ht | ⟨r, ht⟩ <;> cases ht <;> omega
  by_cases hr69 : idx < 78
  · obtain ⟨kk, hkk⟩ : ∃ kk, idx = 69 + kk := ⟨idx - 69, by omega⟩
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
      (try simp only [Option.some.injEq] at hs0) <;> subst hs0 <;>
      rcases ht with ht | ⟨r, ht⟩ <;> cases ht <;> omega
  by_cases hr78 : idx < 86
  · obtain ⟨kk, hkk⟩ : ∃ kk, idx = 78 + kk := ⟨idx - 78, by omega⟩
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
      (try simp only [Option.some.injEq] at hs0) <;> subst hs0 <;>
      rcases ht with ht | ⟨r, ht⟩ <;> cases ht <;> omega
  by_cases hr86 : idx < 94
  · obtain ⟨kk, hkk⟩ : ∃ kk, idx = 86 + kk := ⟨idx - 86, by omega⟩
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
      (try simp only [Option.some.injEq] at hs0) <;> subst hs0 <;>
      rcases ht with ht | ⟨r, ht⟩ <;> cases ht <;> omega
  by_cases hr94 : idx < 100
  · obtain ⟨kk, hkk⟩ : ∃ kk, idx = 94 + kk := ⟨idx - 94, by omega⟩
    subst hkk
    rw [pBigS_grant (show kk < 6 by omega)] at hs0
    have hkk94 : kk < 6 := by omega
    interval_cases kk <;>
      simp only [pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAllocFailSeg,
        pBigAccessSeg, pBigSwapSeg, pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg,
        pBigProtectSeg, pBigRevokeSeg, pBigGrantSeg, pBigShareSeg, pBigCtEqSeg,
        pBigReleasedSeg, pBigHashSeg, pBigMacSeg, pBigFenceSeg, pBigLockSeg,
        pBigMarkSeg, pBigAssertSeg, pBigSwitchSeg, pBigAuthSeg, pBigTailSeg,
        allocPairBody, allocOpBody, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hs0 <;>
      (try simp only [Option.some.injEq] at hs0) <;> subst hs0 <;>
      rcases ht with ht | ⟨r, ht⟩ <;> cases ht <;> omega
  by_cases hr100 : idx < 107
  · obtain ⟨kk, hkk⟩ : ∃ kk, idx = 100 + kk := ⟨idx - 100, by omega⟩
    subst hkk
    rw [pBigS_share (show kk < 7 by omega)] at hs0
    have hkk100 : kk < 7 := by omega
    interval_cases kk <;>
      simp only [pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAllocFailSeg,
        pBigAccessSeg, pBigSwapSeg, pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg,
        pBigProtectSeg, pBigRevokeSeg, pBigGrantSeg, pBigShareSeg, pBigCtEqSeg,
        pBigReleasedSeg, pBigHashSeg, pBigMacSeg, pBigFenceSeg, pBigLockSeg,
        pBigMarkSeg, pBigAssertSeg, pBigSwitchSeg, pBigAuthSeg, pBigTailSeg,
        allocPairBody, allocOpBody, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hs0 <;>
      (try simp only [Option.some.injEq] at hs0) <;> subst hs0 <;>
      rcases ht with ht | ⟨r, ht⟩ <;> cases ht <;> omega
  by_cases hr107 : idx < 123
  · obtain ⟨kk, hkk⟩ : ∃ kk, idx = 107 + kk := ⟨idx - 107, by omega⟩
    subst hkk
    rw [pBigS_ctEq (show kk < 16 by omega)] at hs0
    have hkk107 : kk < 16 := by omega
    interval_cases kk <;>
      simp only [pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAllocFailSeg,
        pBigAccessSeg, pBigSwapSeg, pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg,
        pBigProtectSeg, pBigRevokeSeg, pBigGrantSeg, pBigShareSeg, pBigCtEqSeg,
        pBigReleasedSeg, pBigHashSeg, pBigMacSeg, pBigFenceSeg, pBigLockSeg,
        pBigMarkSeg, pBigAssertSeg, pBigSwitchSeg, pBigAuthSeg, pBigTailSeg,
        allocPairBody, allocOpBody, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hs0 <;>
      (try simp only [Option.some.injEq] at hs0) <;> subst hs0 <;>
      rcases ht with ht | ⟨r, ht⟩ <;> cases ht <;> omega
  by_cases hr123 : idx < 124
  · obtain ⟨kk, hkk⟩ : ∃ kk, idx = 123 + kk := ⟨idx - 123, by omega⟩
    subst hkk
    rw [pBigS_released (show kk < 1 by omega)] at hs0
    have hkk123 : kk < 1 := by omega
    interval_cases kk <;>
      simp only [pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAllocFailSeg,
        pBigAccessSeg, pBigSwapSeg, pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg,
        pBigProtectSeg, pBigRevokeSeg, pBigGrantSeg, pBigShareSeg, pBigCtEqSeg,
        pBigReleasedSeg, pBigHashSeg, pBigMacSeg, pBigFenceSeg, pBigLockSeg,
        pBigMarkSeg, pBigAssertSeg, pBigSwitchSeg, pBigAuthSeg, pBigTailSeg,
        allocPairBody, allocOpBody, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hs0 <;>
      (try simp only [Option.some.injEq] at hs0) <;> subst hs0 <;>
      rcases ht with ht | ⟨r, ht⟩ <;> cases ht <;> omega
  by_cases hr124 : idx < 127
  · obtain ⟨kk, hkk⟩ : ∃ kk, idx = 124 + kk := ⟨idx - 124, by omega⟩
    subst hkk
    rw [pBigS_hash (show kk < 3 by omega)] at hs0
    have hkk124 : kk < 3 := by omega
    interval_cases kk <;>
      simp only [pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAllocFailSeg,
        pBigAccessSeg, pBigSwapSeg, pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg,
        pBigProtectSeg, pBigRevokeSeg, pBigGrantSeg, pBigShareSeg, pBigCtEqSeg,
        pBigReleasedSeg, pBigHashSeg, pBigMacSeg, pBigFenceSeg, pBigLockSeg,
        pBigMarkSeg, pBigAssertSeg, pBigSwitchSeg, pBigAuthSeg, pBigTailSeg,
        allocPairBody, allocOpBody, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hs0 <;>
      (try simp only [Option.some.injEq] at hs0) <;> subst hs0 <;>
      rcases ht with ht | ⟨r, ht⟩ <;> cases ht <;> omega
  by_cases hr127 : idx < 134
  · obtain ⟨kk, hkk⟩ : ∃ kk, idx = 127 + kk := ⟨idx - 127, by omega⟩
    subst hkk
    rw [pBigS_mac (show kk < 7 by omega)] at hs0
    have hkk127 : kk < 7 := by omega
    interval_cases kk <;>
      simp only [pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAllocFailSeg,
        pBigAccessSeg, pBigSwapSeg, pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg,
        pBigProtectSeg, pBigRevokeSeg, pBigGrantSeg, pBigShareSeg, pBigCtEqSeg,
        pBigReleasedSeg, pBigHashSeg, pBigMacSeg, pBigFenceSeg, pBigLockSeg,
        pBigMarkSeg, pBigAssertSeg, pBigSwitchSeg, pBigAuthSeg, pBigTailSeg,
        allocPairBody, allocOpBody, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hs0 <;>
      (try simp only [Option.some.injEq] at hs0) <;> subst hs0 <;>
      rcases ht with ht | ⟨r, ht⟩ <;> cases ht <;> omega
  by_cases hr134 : idx < 135
  · obtain ⟨kk, hkk⟩ : ∃ kk, idx = 134 + kk := ⟨idx - 134, by omega⟩
    subst hkk
    rw [pBigS_fence (show kk < 1 by omega)] at hs0
    have hkk134 : kk < 1 := by omega
    interval_cases kk <;>
      simp only [pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAllocFailSeg,
        pBigAccessSeg, pBigSwapSeg, pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg,
        pBigProtectSeg, pBigRevokeSeg, pBigGrantSeg, pBigShareSeg, pBigCtEqSeg,
        pBigReleasedSeg, pBigHashSeg, pBigMacSeg, pBigFenceSeg, pBigLockSeg,
        pBigMarkSeg, pBigAssertSeg, pBigSwitchSeg, pBigAuthSeg, pBigTailSeg,
        allocPairBody, allocOpBody, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hs0 <;>
      (try simp only [Option.some.injEq] at hs0) <;> subst hs0 <;>
      rcases ht with ht | ⟨r, ht⟩ <;> cases ht <;> omega
  by_cases hr135 : idx < 137
  · obtain ⟨kk, hkk⟩ : ∃ kk, idx = 135 + kk := ⟨idx - 135, by omega⟩
    subst hkk
    rw [pBigS_lock (show kk < 2 by omega)] at hs0
    have hkk135 : kk < 2 := by omega
    interval_cases kk <;>
      simp only [pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAllocFailSeg,
        pBigAccessSeg, pBigSwapSeg, pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg,
        pBigProtectSeg, pBigRevokeSeg, pBigGrantSeg, pBigShareSeg, pBigCtEqSeg,
        pBigReleasedSeg, pBigHashSeg, pBigMacSeg, pBigFenceSeg, pBigLockSeg,
        pBigMarkSeg, pBigAssertSeg, pBigSwitchSeg, pBigAuthSeg, pBigTailSeg,
        allocPairBody, allocOpBody, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hs0 <;>
      (try simp only [Option.some.injEq] at hs0) <;> subst hs0 <;>
      rcases ht with ht | ⟨r, ht⟩ <;> cases ht <;> omega
  by_cases hr137 : idx < 139
  · obtain ⟨kk, hkk⟩ : ∃ kk, idx = 137 + kk := ⟨idx - 137, by omega⟩
    subst hkk
    rw [pBigS_mark (show kk < 2 by omega)] at hs0
    have hkk137 : kk < 2 := by omega
    interval_cases kk <;>
      simp only [pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAllocFailSeg,
        pBigAccessSeg, pBigSwapSeg, pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg,
        pBigProtectSeg, pBigRevokeSeg, pBigGrantSeg, pBigShareSeg, pBigCtEqSeg,
        pBigReleasedSeg, pBigHashSeg, pBigMacSeg, pBigFenceSeg, pBigLockSeg,
        pBigMarkSeg, pBigAssertSeg, pBigSwitchSeg, pBigAuthSeg, pBigTailSeg,
        allocPairBody, allocOpBody, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hs0 <;>
      (try simp only [Option.some.injEq] at hs0) <;> subst hs0 <;>
      rcases ht with ht | ⟨r, ht⟩ <;> cases ht <;> omega
  by_cases hr139 : idx < 141
  · obtain ⟨kk, hkk⟩ : ∃ kk, idx = 139 + kk := ⟨idx - 139, by omega⟩
    subst hkk
    rw [pBigS_assert (show kk < 2 by omega)] at hs0
    have hkk139 : kk < 2 := by omega
    interval_cases kk <;>
      simp only [pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAllocFailSeg,
        pBigAccessSeg, pBigSwapSeg, pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg,
        pBigProtectSeg, pBigRevokeSeg, pBigGrantSeg, pBigShareSeg, pBigCtEqSeg,
        pBigReleasedSeg, pBigHashSeg, pBigMacSeg, pBigFenceSeg, pBigLockSeg,
        pBigMarkSeg, pBigAssertSeg, pBigSwitchSeg, pBigAuthSeg, pBigTailSeg,
        allocPairBody, allocOpBody, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hs0 <;>
      (try simp only [Option.some.injEq] at hs0) <;> subst hs0 <;>
      rcases ht with ht | ⟨r, ht⟩ <;> cases ht <;> omega
  by_cases hr141 : idx < 143
  · obtain ⟨kk, hkk⟩ : ∃ kk, idx = 141 + kk := ⟨idx - 141, by omega⟩
    subst hkk
    rw [pBigS_switch (show kk < 2 by omega)] at hs0
    have hkk141 : kk < 2 := by omega
    interval_cases kk <;>
      simp only [pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAllocFailSeg,
        pBigAccessSeg, pBigSwapSeg, pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg,
        pBigProtectSeg, pBigRevokeSeg, pBigGrantSeg, pBigShareSeg, pBigCtEqSeg,
        pBigReleasedSeg, pBigHashSeg, pBigMacSeg, pBigFenceSeg, pBigLockSeg,
        pBigMarkSeg, pBigAssertSeg, pBigSwitchSeg, pBigAuthSeg, pBigTailSeg,
        allocPairBody, allocOpBody, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hs0 <;>
      (try simp only [Option.some.injEq] at hs0) <;> subst hs0 <;>
      rcases ht with ht | ⟨r, ht⟩ <;> cases ht <;> omega
  by_cases hr143 : idx < 147
  · obtain ⟨kk, hkk⟩ : ∃ kk, idx = 143 + kk := ⟨idx - 143, by omega⟩
    subst hkk
    rw [pBigS_auth (show kk < 4 by omega)] at hs0
    have hkk143 : kk < 4 := by omega
    interval_cases kk <;>
      simp only [pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAllocFailSeg,
        pBigAccessSeg, pBigSwapSeg, pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg,
        pBigProtectSeg, pBigRevokeSeg, pBigGrantSeg, pBigShareSeg, pBigCtEqSeg,
        pBigReleasedSeg, pBigHashSeg, pBigMacSeg, pBigFenceSeg, pBigLockSeg,
        pBigMarkSeg, pBigAssertSeg, pBigSwitchSeg, pBigAuthSeg, pBigTailSeg,
        allocPairBody, allocOpBody, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hs0 <;>
      (try simp only [Option.some.injEq] at hs0) <;> subst hs0 <;>
      rcases ht with ht | ⟨r, ht⟩ <;> cases ht <;> omega
  by_cases hr147 : idx < 148
  · obtain ⟨kk, hkk⟩ : ∃ kk, idx = 147 + kk := ⟨idx - 147, by omega⟩
    subst hkk
    rw [pBigS_tail (show kk < 1 by omega)] at hs0
    have hkk147 : kk < 1 := by omega
    interval_cases kk <;>
      simp only [pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAllocFailSeg,
        pBigAccessSeg, pBigSwapSeg, pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg,
        pBigProtectSeg, pBigRevokeSeg, pBigGrantSeg, pBigShareSeg, pBigCtEqSeg,
        pBigReleasedSeg, pBigHashSeg, pBigMacSeg, pBigFenceSeg, pBigLockSeg,
        pBigMarkSeg, pBigAssertSeg, pBigSwitchSeg, pBigAuthSeg, pBigTailSeg,
        allocPairBody, allocOpBody, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.some.injEq] at hs0 <;>
      (try simp only [Option.some.injEq] at hs0) <;> subst hs0 <;>
      rcases ht with ht | ⟨r, ht⟩ <;> cases ht <;> omega
  omega

/-- The form at a body address whose elaboration is a jump: a jump form. -/
theorem pBigS_of_jump_instr {M : CodeModel} (hM : M.elaborate = elaborateText)
    {pc t : Nat} (hins : (M.code p_big).instr pc = some (.jump t)) :
    ∃ s, s ∈ pBigS ∧ s = .jump t := by
  obtain ⟨h1, h2⟩ := pBig_instr_range hM hins
  obtain ⟨s0, hs0⟩ : ∃ s0, pBigS[pc - pBigBase]? = some s0 := by
    have hne : pBigS[pc - pBigBase]? ≠ none := by
      intro hh
      rw [List.getElem?_eq_none_iff, pBigS_length] at hh
      omega
    obtain ⟨s0, hs0⟩ := Option.ne_none_iff_exists.mp hne
    exact ⟨s0, hs0.symm⟩
  have hi2 := pBig_instr_at hM hs0
  rw [show pBigBase + (pc - pBigBase) = pc by omega] at hi2
  rw [hi2] at hins
  simp only [Option.some.injEq] at hins
  have hs0mem : s0 ∈ pBigS := List.mem_of_getElem? hs0
  cases s0 <;> simp only [elaborateStmt] at hins <;> cases hins <;>
    exact ⟨_, hs0mem, rfl⟩

/-- The form at a body address whose elaboration is a branch: a branch form. -/
theorem pBigS_of_branch_instr {M : CodeModel} (hM : M.elaborate = elaborateText)
    {pc r t : Nat} (hins : (M.code p_big).instr pc = some (.branch r t)) :
    ∃ s, s ∈ pBigS ∧ ∃ r0, s = .branch r0 t := by
  obtain ⟨h1, h2⟩ := pBig_instr_range hM hins
  obtain ⟨s0, hs0⟩ : ∃ s0, pBigS[pc - pBigBase]? = some s0 := by
    have hne : pBigS[pc - pBigBase]? ≠ none := by
      intro hh
      rw [List.getElem?_eq_none_iff, pBigS_length] at hh
      omega
    obtain ⟨s0, hs0⟩ := Option.ne_none_iff_exists.mp hne
    exact ⟨s0, hs0.symm⟩
  have hi2 := pBig_instr_at hM hs0
  rw [show pBigBase + (pc - pBigBase) = pc by omega] at hi2
  rw [hi2] at hins
  simp only [Option.some.injEq] at hins
  have hs0mem : s0 ∈ pBigS := List.mem_of_getElem? hs0
  cases s0 <;> simp only [elaborateStmt, elaborateOperand] at hins <;> cases hins <;>
    exact ⟨_, hs0mem, _, rfl⟩

/-- Every jump target of `p_big` is at most `pBigBase + 142`. -/
theorem pBig_instr_jump_target_le {M : CodeModel} (hM : M.elaborate = elaborateText)
    {pc t : Nat} (hins : (M.code p_big).instr pc = some (.jump t)) :
    t ≤ pBigBase + 142 := by
  obtain ⟨s, hs, rfl⟩ := pBigS_of_jump_instr hM hins
  exact pBigS_target_le hs (Or.inl rfl)

/-- Every branch target of `p_big` is at most `pBigBase + 142`. -/
theorem pBig_instr_branch_target_le {M : CodeModel} (hM : M.elaborate = elaborateText)
    {pc r t : Nat} (hins : (M.code p_big).instr pc = some (.branch r t)) :
    t ≤ pBigBase + 142 := by
  obtain ⟨s, hs, r0, rfl⟩ := pBigS_of_branch_instr hM hins
  exact pBigS_target_le hs (Or.inr ⟨r0, rfl⟩)

end Gabbro.Core.Goal.M1
