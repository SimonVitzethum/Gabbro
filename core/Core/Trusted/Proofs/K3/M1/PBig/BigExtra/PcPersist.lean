module

public import Core.Trusted.Proofs.K3.M1.PBig.Big.Code
public import Core.Trusted.Proofs.K3.M1.PBig.Big.Index3
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-!
  The persist instruction of `p_big` stands at body offset `76` through
  register `1` (the persist segment), used by the wrap-convergence proof.
-/

/-- The persist instruction of `p_big` stands at `pBigBase + 76` through
    register `1`. -/
theorem pBig_persist_class {M : CodeModel} (hM : M.elaborate = elaborateText)
    {pc : Nat} {k : Nat} (hi : (M.code p_big).instr pc = some (.persist k)) :
    pc = pBigBase + 76 ∧ k = 1 := by
  obtain ⟨h1, h2⟩ := pBig_instr_range hM hi
  obtain ⟨s0, hs0⟩ : ∃ s0, pBigS[pc - pBigBase]? = some s0 := by
    have hne : pBigS[pc - pBigBase]? ≠ none := by
      intro hh
      rw [List.getElem?_eq_none_iff, pBigS_length] at hh
      omega
    obtain ⟨s0, hs0⟩ := Option.ne_none_iff_exists.mp hne
    exact ⟨s0, hs0.symm⟩
  have hi2 := pBig_instr_at hM hs0
  rw [show pBigBase + (pc - pBigBase) = pc by omega] at hi2
  obtain ⟨k0, hkpc⟩ : ∃ k0, pc = pBigBase + k0 ∧ k0 < 148 :=
    ⟨pc - pBigBase, by omega, by omega⟩
  rw [show pc - pBigBase = k0 by omega] at hs0
  by_cases hr0 : k0 < 4
  · obtain ⟨kk, hkk⟩ : ∃ kk, k0 = 0 + kk := ⟨k0 - 0, by omega⟩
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
      (try simp only [Option.some.injEq] at hs0) <;> subst hs0 <;> rw [hi2] at hi <;>
      simp only [Option.some.injEq, elaborateStmt, elaborateOperand] at hi <;>
      injection hi <;> try simp only [elaborateOperand] at * <;> exact ⟨by omega, by omega⟩
  by_cases hr4 : k0 < 22
  · obtain ⟨kk, hkk⟩ : ∃ kk, k0 = 4 + kk := ⟨k0 - 4, by omega⟩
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
      (try simp only [Option.some.injEq] at hs0) <;> subst hs0 <;> rw [hi2] at hi <;>
      simp only [Option.some.injEq, elaborateStmt, elaborateOperand] at hi <;>
      injection hi <;> try simp only [elaborateOperand] at * <;> exact ⟨by omega, by omega⟩
  by_cases hr22 : k0 < 27
  · obtain ⟨kk, hkk⟩ : ∃ kk, k0 = 22 + kk := ⟨k0 - 22, by omega⟩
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
      (try simp only [Option.some.injEq] at hs0) <;> subst hs0 <;> rw [hi2] at hi <;>
      simp only [Option.some.injEq, elaborateStmt, elaborateOperand] at hi <;>
      injection hi <;> try simp only [elaborateOperand] at * <;> exact ⟨by omega, by omega⟩
  by_cases hr27 : k0 < 29
  · obtain ⟨kk, hkk⟩ : ∃ kk, k0 = 27 + kk := ⟨k0 - 27, by omega⟩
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
      (try simp only [Option.some.injEq] at hs0) <;> subst hs0 <;> rw [hi2] at hi <;>
      simp only [Option.some.injEq, elaborateStmt, elaborateOperand] at hi <;>
      injection hi <;> try simp only [elaborateOperand] at * <;> exact ⟨by omega, by omega⟩
  by_cases hr29 : k0 < 38
  · obtain ⟨kk, hkk⟩ : ∃ kk, k0 = 29 + kk := ⟨k0 - 29, by omega⟩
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
      (try simp only [Option.some.injEq] at hs0) <;> subst hs0 <;> rw [hi2] at hi <;>
      simp only [Option.some.injEq, elaborateStmt, elaborateOperand] at hi <;>
      injection hi <;> try simp only [elaborateOperand] at * <;> exact ⟨by omega, by omega⟩
  by_cases hr38 : k0 < 47
  · obtain ⟨kk, hkk⟩ : ∃ kk, k0 = 38 + kk := ⟨k0 - 38, by omega⟩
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
      (try simp only [Option.some.injEq] at hs0) <;> subst hs0 <;> rw [hi2] at hi <;>
      simp only [Option.some.injEq, elaborateStmt, elaborateOperand] at hi <;>
      injection hi <;> try simp only [elaborateOperand] at * <;> exact ⟨by omega, by omega⟩
  by_cases hr47 : k0 < 52
  · obtain ⟨kk, hkk⟩ : ∃ kk, k0 = 47 + kk := ⟨k0 - 47, by omega⟩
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
      (try simp only [Option.some.injEq] at hs0) <;> subst hs0 <;> rw [hi2] at hi <;>
      simp only [Option.some.injEq, elaborateStmt, elaborateOperand] at hi <;>
      injection hi <;> try simp only [elaborateOperand] at * <;> exact ⟨by omega, by omega⟩
  by_cases hr52 : k0 < 60
  · obtain ⟨kk, hkk⟩ : ∃ kk, k0 = 52 + kk := ⟨k0 - 52, by omega⟩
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
      (try simp only [Option.some.injEq] at hs0) <;> subst hs0 <;> rw [hi2] at hi <;>
      simp only [Option.some.injEq, elaborateStmt, elaborateOperand] at hi <;>
      injection hi <;> try simp only [elaborateOperand] at * <;> exact ⟨by omega, by omega⟩
  by_cases hr60 : k0 < 69
  · obtain ⟨kk, hkk⟩ : ∃ kk, k0 = 60 + kk := ⟨k0 - 60, by omega⟩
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
      (try simp only [Option.some.injEq] at hs0) <;> subst hs0 <;> rw [hi2] at hi <;>
      simp only [Option.some.injEq, elaborateStmt, elaborateOperand] at hi <;>
      injection hi <;> try simp only [elaborateOperand] at * <;> exact ⟨by omega, by omega⟩
  by_cases hr69 : k0 < 78
  · obtain ⟨kk, hkk⟩ : ∃ kk, k0 = 69 + kk := ⟨k0 - 69, by omega⟩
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
      (try simp only [Option.some.injEq] at hs0) <;> subst hs0 <;> rw [hi2] at hi <;>
      simp only [Option.some.injEq, elaborateStmt, elaborateOperand] at hi <;>
      injection hi <;> try simp only [elaborateOperand] at * <;> exact ⟨by omega, by omega⟩
  by_cases hr78 : k0 < 86
  · obtain ⟨kk, hkk⟩ : ∃ kk, k0 = 78 + kk := ⟨k0 - 78, by omega⟩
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
      (try simp only [Option.some.injEq] at hs0) <;> subst hs0 <;> rw [hi2] at hi <;>
      simp only [Option.some.injEq, elaborateStmt, elaborateOperand] at hi <;>
      injection hi <;> try simp only [elaborateOperand] at * <;> exact ⟨by omega, by omega⟩
  by_cases hr86 : k0 < 94
  · obtain ⟨kk, hkk⟩ : ∃ kk, k0 = 86 + kk := ⟨k0 - 86, by omega⟩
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
      (try simp only [Option.some.injEq] at hs0) <;> subst hs0 <;> rw [hi2] at hi <;>
      simp only [Option.some.injEq, elaborateStmt, elaborateOperand] at hi <;>
      injection hi <;> try simp only [elaborateOperand] at * <;> exact ⟨by omega, by omega⟩
  by_cases hr94 : k0 < 100
  · obtain ⟨kk, hkk⟩ : ∃ kk, k0 = 94 + kk := ⟨k0 - 94, by omega⟩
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
      (try simp only [Option.some.injEq] at hs0) <;> subst hs0 <;> rw [hi2] at hi <;>
      simp only [Option.some.injEq, elaborateStmt, elaborateOperand] at hi <;>
      injection hi <;> try simp only [elaborateOperand] at * <;> exact ⟨by omega, by omega⟩
  by_cases hr100 : k0 < 107
  · obtain ⟨kk, hkk⟩ : ∃ kk, k0 = 100 + kk := ⟨k0 - 100, by omega⟩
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
      (try simp only [Option.some.injEq] at hs0) <;> subst hs0 <;> rw [hi2] at hi <;>
      simp only [Option.some.injEq, elaborateStmt, elaborateOperand] at hi <;>
      injection hi <;> try simp only [elaborateOperand] at * <;> exact ⟨by omega, by omega⟩
  by_cases hr107 : k0 < 123
  · obtain ⟨kk, hkk⟩ : ∃ kk, k0 = 107 + kk := ⟨k0 - 107, by omega⟩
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
      (try simp only [Option.some.injEq] at hs0) <;> subst hs0 <;> rw [hi2] at hi <;>
      simp only [Option.some.injEq, elaborateStmt, elaborateOperand] at hi <;>
      injection hi <;> try simp only [elaborateOperand] at * <;> exact ⟨by omega, by omega⟩
  by_cases hr123 : k0 < 124
  · obtain ⟨kk, hkk⟩ : ∃ kk, k0 = 123 + kk := ⟨k0 - 123, by omega⟩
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
      (try simp only [Option.some.injEq] at hs0) <;> subst hs0 <;> rw [hi2] at hi <;>
      simp only [Option.some.injEq, elaborateStmt, elaborateOperand] at hi <;>
      injection hi <;> try simp only [elaborateOperand] at * <;> exact ⟨by omega, by omega⟩
  by_cases hr124 : k0 < 127
  · obtain ⟨kk, hkk⟩ : ∃ kk, k0 = 124 + kk := ⟨k0 - 124, by omega⟩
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
      (try simp only [Option.some.injEq] at hs0) <;> subst hs0 <;> rw [hi2] at hi <;>
      simp only [Option.some.injEq, elaborateStmt, elaborateOperand] at hi <;>
      injection hi <;> try simp only [elaborateOperand] at * <;> exact ⟨by omega, by omega⟩
  by_cases hr127 : k0 < 134
  · obtain ⟨kk, hkk⟩ : ∃ kk, k0 = 127 + kk := ⟨k0 - 127, by omega⟩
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
      (try simp only [Option.some.injEq] at hs0) <;> subst hs0 <;> rw [hi2] at hi <;>
      simp only [Option.some.injEq, elaborateStmt, elaborateOperand] at hi <;>
      injection hi <;> try simp only [elaborateOperand] at * <;> exact ⟨by omega, by omega⟩
  by_cases hr134 : k0 < 135
  · obtain ⟨kk, hkk⟩ : ∃ kk, k0 = 134 + kk := ⟨k0 - 134, by omega⟩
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
      (try simp only [Option.some.injEq] at hs0) <;> subst hs0 <;> rw [hi2] at hi <;>
      simp only [Option.some.injEq, elaborateStmt, elaborateOperand] at hi <;>
      injection hi <;> try simp only [elaborateOperand] at * <;> exact ⟨by omega, by omega⟩
  by_cases hr135 : k0 < 137
  · obtain ⟨kk, hkk⟩ : ∃ kk, k0 = 135 + kk := ⟨k0 - 135, by omega⟩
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
      (try simp only [Option.some.injEq] at hs0) <;> subst hs0 <;> rw [hi2] at hi <;>
      simp only [Option.some.injEq, elaborateStmt, elaborateOperand] at hi <;>
      injection hi <;> try simp only [elaborateOperand] at * <;> exact ⟨by omega, by omega⟩
  by_cases hr137 : k0 < 139
  · obtain ⟨kk, hkk⟩ : ∃ kk, k0 = 137 + kk := ⟨k0 - 137, by omega⟩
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
      (try simp only [Option.some.injEq] at hs0) <;> subst hs0 <;> rw [hi2] at hi <;>
      simp only [Option.some.injEq, elaborateStmt, elaborateOperand] at hi <;>
      injection hi <;> try simp only [elaborateOperand] at * <;> exact ⟨by omega, by omega⟩
  by_cases hr139 : k0 < 141
  · obtain ⟨kk, hkk⟩ : ∃ kk, k0 = 139 + kk := ⟨k0 - 139, by omega⟩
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
      (try simp only [Option.some.injEq] at hs0) <;> subst hs0 <;> rw [hi2] at hi <;>
      simp only [Option.some.injEq, elaborateStmt, elaborateOperand] at hi <;>
      injection hi <;> try simp only [elaborateOperand] at * <;> exact ⟨by omega, by omega⟩
  by_cases hr141 : k0 < 143
  · obtain ⟨kk, hkk⟩ : ∃ kk, k0 = 141 + kk := ⟨k0 - 141, by omega⟩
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
      (try simp only [Option.some.injEq] at hs0) <;> subst hs0 <;> rw [hi2] at hi <;>
      simp only [Option.some.injEq, elaborateStmt, elaborateOperand] at hi <;>
      injection hi <;> try simp only [elaborateOperand] at * <;> exact ⟨by omega, by omega⟩
  by_cases hr143 : k0 < 147
  · obtain ⟨kk, hkk⟩ : ∃ kk, k0 = 143 + kk := ⟨k0 - 143, by omega⟩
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
      (try simp only [Option.some.injEq] at hs0) <;> subst hs0 <;> rw [hi2] at hi <;>
      simp only [Option.some.injEq, elaborateStmt, elaborateOperand] at hi <;>
      injection hi <;> try simp only [elaborateOperand] at * <;> exact ⟨by omega, by omega⟩
  by_cases hr147 : k0 < 148
  · obtain ⟨kk, hkk⟩ : ∃ kk, k0 = 147 + kk := ⟨k0 - 147, by omega⟩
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
      (try simp only [Option.some.injEq] at hs0) <;> subst hs0 <;> rw [hi2] at hi <;>
      simp only [Option.some.injEq, elaborateStmt, elaborateOperand] at hi <;>
      injection hi <;> try simp only [elaborateOperand] at * <;> exact ⟨by omega, by omega⟩
  omega

end Gabbro.Core.Goal.M1
