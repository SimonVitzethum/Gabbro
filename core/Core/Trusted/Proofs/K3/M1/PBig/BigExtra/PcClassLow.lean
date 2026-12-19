module

public import Core.Trusted.Proofs.K3.M1.PBig.Big.Code
public import Core.Trusted.Proofs.K3.M1.PBig.Big.Index3
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-!
  Program-counter classification of the instructions whose residual facts
  are program-counter sensitive, body offsets below `94`: stores only at
  their allocation-pair positions (register `1`, except the second
  compare-segment store through register `4`), the load and swap of the
  access segments, the cryptographic and wrap instructions, and every free
  instruction with its handle register.
-/

/-- Instruction classification of `p_big` at body offsets below `94` for the
    instructions whose residual facts are program-counter sensitive. -/
theorem pBig_class_extra_low {M : CodeModel} (hM : M.elaborate = elaborateText) {pc : Nat}
    {i : Instr} (hi : (M.code p_big).instr pc = some i)
    (hpcrange : pBigBase ≤ pc ∧ pc ≤ pBigBase + 147)
    (hpc93 : pc ≤ pBigBase + 93) :
    (∀ k off v o ty w a, i = .store k off v o ty w a →
      (pc = pBigBase + 117 ∧ k = 4) ∨
      ((pc = pBigBase + 35 ∨ pc = pBigBase + 44 ∨ pc = pBigBase + 58 ∨
        pc = pBigBase + 66 ∨ pc = pBigBase + 75 ∨ pc = pBigBase + 84 ∨
        pc = pBigBase + 92 ∨ pc = pBigBase + 116) ∧ k = 1)) ∧
    (∀ r k off o ty w, i = .load r k off o ty w → pc = pBigBase + 36 ∧ k = 1) ∧
    (∀ r k off v o ty w, i = .swap r k off v o ty w → pc = pBigBase + 45 ∧ k = 1) ∧
    (∀ r key data pu, i = .mac r key data pu → pc = pBigBase + 132 ∧ key = 1) ∧
    (∀ key dest, i = .wrap key dest → pc = pBigBase + 15 ∧ key = 1 ∧ dest = 3) ∧
    (∀ r a b, i = .ctEq r a b → pc = pBigBase + 118 ∧ a = 1 ∧ b = 4) ∧
    (∀ l, i = .unlock l → pc = pBigBase + 136 ∧ l = 0) ∧
    (∀ q, i = .ask q → pc = pBigBase + 143 ∧ q = 0) ∧
    (∀ p, i = .require p → pc = pBigBase + 138 ∧ p = 0) ∧
    (∀ d, i = .switchDomain d →
      (pc = pBigBase + 141 ∧ d = 1) ∨ (pc = pBigBase + 142 ∧ d = 0)) ∧
    (∀ k, i = .free k →
      ((pc = pBigBase + 16 ∨ pc = pBigBase + 21 ∨ pc = pBigBase + 26 ∨
        pc = pBigBase + 37 ∨ pc = pBigBase + 46 ∨ pc = pBigBase + 51 ∨
        pc = pBigBase + 68 ∨ pc = pBigBase + 77 ∨ pc = pBigBase + 119 ∨
        pc = pBigBase + 122 ∨ pc = pBigBase + 133) ∧ k = 1) ∨
      (pc = pBigBase + 17 ∧ k = 2) ∨ (pc = pBigBase + 18 ∧ k = 3) ∨
      (pc = pBigBase + 20 ∧ k = 2) ∨ (pc = pBigBase + 120 ∧ k = 4)) := by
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

        | (intro k off v o ty w a he; cases he <;> first
        | exact Or.inl (And.intro (by omega) rfl)
        | exact Or.inr (And.intro (by omega) rfl))
      | (intro r k off o ty w he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro r k off v o ty w he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro r key data pu he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro key dest he; cases he <;> exact ⟨by omega, rfl, rfl⟩)
      | (intro r a b he; cases he <;> exact ⟨by omega, rfl, rfl⟩)
      | (intro l he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro q he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro p he; cases he <;> exact ⟨by omega, rfl⟩)

        | (intro d he; cases he <;> first
        | exact Or.inl (And.intro (by omega) rfl)
        | exact Or.inr (And.intro (by omega) rfl))

        | (intro k he; cases he <;> first
        | exact Or.inl (And.intro (by omega) rfl)
        | exact Or.inr (Or.inl (And.intro (by omega) rfl))
        | exact Or.inr (Or.inr (Or.inl (And.intro (by omega) rfl)))
        | exact Or.inr (Or.inr (Or.inr (Or.inl (And.intro (by omega) rfl))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (And.intro (by omega) rfl)))))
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

        | (intro k off v o ty w a he; cases he <;> first
        | exact Or.inl (And.intro (by omega) rfl)
        | exact Or.inr (And.intro (by omega) rfl))
      | (intro r k off o ty w he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro r k off v o ty w he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro r key data pu he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro key dest he; cases he <;> exact ⟨by omega, rfl, rfl⟩)
      | (intro r a b he; cases he <;> exact ⟨by omega, rfl, rfl⟩)
      | (intro l he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro q he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro p he; cases he <;> exact ⟨by omega, rfl⟩)

        | (intro d he; cases he <;> first
        | exact Or.inl (And.intro (by omega) rfl)
        | exact Or.inr (And.intro (by omega) rfl))

        | (intro k he; cases he <;> first
        | exact Or.inl (And.intro (by omega) rfl)
        | exact Or.inr (Or.inl (And.intro (by omega) rfl))
        | exact Or.inr (Or.inr (Or.inl (And.intro (by omega) rfl)))
        | exact Or.inr (Or.inr (Or.inr (Or.inl (And.intro (by omega) rfl))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (And.intro (by omega) rfl)))))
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

        | (intro k off v o ty w a he; cases he <;> first
        | exact Or.inl (And.intro (by omega) rfl)
        | exact Or.inr (And.intro (by omega) rfl))
      | (intro r k off o ty w he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro r k off v o ty w he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro r key data pu he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro key dest he; cases he <;> exact ⟨by omega, rfl, rfl⟩)
      | (intro r a b he; cases he <;> exact ⟨by omega, rfl, rfl⟩)
      | (intro l he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro q he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro p he; cases he <;> exact ⟨by omega, rfl⟩)

        | (intro d he; cases he <;> first
        | exact Or.inl (And.intro (by omega) rfl)
        | exact Or.inr (And.intro (by omega) rfl))

        | (intro k he; cases he <;> first
        | exact Or.inl (And.intro (by omega) rfl)
        | exact Or.inr (Or.inl (And.intro (by omega) rfl))
        | exact Or.inr (Or.inr (Or.inl (And.intro (by omega) rfl)))
        | exact Or.inr (Or.inr (Or.inr (Or.inl (And.intro (by omega) rfl))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (And.intro (by omega) rfl)))))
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

        | (intro k off v o ty w a he; cases he <;> first
        | exact Or.inl (And.intro (by omega) rfl)
        | exact Or.inr (And.intro (by omega) rfl))
      | (intro r k off o ty w he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro r k off v o ty w he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro r key data pu he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro key dest he; cases he <;> exact ⟨by omega, rfl, rfl⟩)
      | (intro r a b he; cases he <;> exact ⟨by omega, rfl, rfl⟩)
      | (intro l he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro q he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro p he; cases he <;> exact ⟨by omega, rfl⟩)

        | (intro d he; cases he <;> first
        | exact Or.inl (And.intro (by omega) rfl)
        | exact Or.inr (And.intro (by omega) rfl))

        | (intro k he; cases he <;> first
        | exact Or.inl (And.intro (by omega) rfl)
        | exact Or.inr (Or.inl (And.intro (by omega) rfl))
        | exact Or.inr (Or.inr (Or.inl (And.intro (by omega) rfl)))
        | exact Or.inr (Or.inr (Or.inr (Or.inl (And.intro (by omega) rfl))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (And.intro (by omega) rfl)))))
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

        | (intro k off v o ty w a he; cases he <;> first
        | exact Or.inl (And.intro (by omega) rfl)
        | exact Or.inr (And.intro (by omega) rfl))
      | (intro r k off o ty w he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro r k off v o ty w he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro r key data pu he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro key dest he; cases he <;> exact ⟨by omega, rfl, rfl⟩)
      | (intro r a b he; cases he <;> exact ⟨by omega, rfl, rfl⟩)
      | (intro l he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro q he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro p he; cases he <;> exact ⟨by omega, rfl⟩)

        | (intro d he; cases he <;> first
        | exact Or.inl (And.intro (by omega) rfl)
        | exact Or.inr (And.intro (by omega) rfl))

        | (intro k he; cases he <;> first
        | exact Or.inl (And.intro (by omega) rfl)
        | exact Or.inr (Or.inl (And.intro (by omega) rfl))
        | exact Or.inr (Or.inr (Or.inl (And.intro (by omega) rfl)))
        | exact Or.inr (Or.inr (Or.inr (Or.inl (And.intro (by omega) rfl))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (And.intro (by omega) rfl)))))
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

        | (intro k off v o ty w a he; cases he <;> first
        | exact Or.inl (And.intro (by omega) rfl)
        | exact Or.inr (And.intro (by omega) rfl))
      | (intro r k off o ty w he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro r k off v o ty w he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro r key data pu he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro key dest he; cases he <;> exact ⟨by omega, rfl, rfl⟩)
      | (intro r a b he; cases he <;> exact ⟨by omega, rfl, rfl⟩)
      | (intro l he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro q he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro p he; cases he <;> exact ⟨by omega, rfl⟩)

        | (intro d he; cases he <;> first
        | exact Or.inl (And.intro (by omega) rfl)
        | exact Or.inr (And.intro (by omega) rfl))

        | (intro k he; cases he <;> first
        | exact Or.inl (And.intro (by omega) rfl)
        | exact Or.inr (Or.inl (And.intro (by omega) rfl))
        | exact Or.inr (Or.inr (Or.inl (And.intro (by omega) rfl)))
        | exact Or.inr (Or.inr (Or.inr (Or.inl (And.intro (by omega) rfl))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (And.intro (by omega) rfl)))))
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

        | (intro k off v o ty w a he; cases he <;> first
        | exact Or.inl (And.intro (by omega) rfl)
        | exact Or.inr (And.intro (by omega) rfl))
      | (intro r k off o ty w he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro r k off v o ty w he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro r key data pu he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro key dest he; cases he <;> exact ⟨by omega, rfl, rfl⟩)
      | (intro r a b he; cases he <;> exact ⟨by omega, rfl, rfl⟩)
      | (intro l he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro q he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro p he; cases he <;> exact ⟨by omega, rfl⟩)

        | (intro d he; cases he <;> first
        | exact Or.inl (And.intro (by omega) rfl)
        | exact Or.inr (And.intro (by omega) rfl))

        | (intro k he; cases he <;> first
        | exact Or.inl (And.intro (by omega) rfl)
        | exact Or.inr (Or.inl (And.intro (by omega) rfl))
        | exact Or.inr (Or.inr (Or.inl (And.intro (by omega) rfl)))
        | exact Or.inr (Or.inr (Or.inr (Or.inl (And.intro (by omega) rfl))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (And.intro (by omega) rfl)))))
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

        | (intro k off v o ty w a he; cases he <;> first
        | exact Or.inl (And.intro (by omega) rfl)
        | exact Or.inr (And.intro (by omega) rfl))
      | (intro r k off o ty w he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro r k off v o ty w he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro r key data pu he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro key dest he; cases he <;> exact ⟨by omega, rfl, rfl⟩)
      | (intro r a b he; cases he <;> exact ⟨by omega, rfl, rfl⟩)
      | (intro l he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro q he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro p he; cases he <;> exact ⟨by omega, rfl⟩)

        | (intro d he; cases he <;> first
        | exact Or.inl (And.intro (by omega) rfl)
        | exact Or.inr (And.intro (by omega) rfl))

        | (intro k he; cases he <;> first
        | exact Or.inl (And.intro (by omega) rfl)
        | exact Or.inr (Or.inl (And.intro (by omega) rfl))
        | exact Or.inr (Or.inr (Or.inl (And.intro (by omega) rfl)))
        | exact Or.inr (Or.inr (Or.inr (Or.inl (And.intro (by omega) rfl))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (And.intro (by omega) rfl)))))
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

        | (intro k off v o ty w a he; cases he <;> first
        | exact Or.inl (And.intro (by omega) rfl)
        | exact Or.inr (And.intro (by omega) rfl))
      | (intro r k off o ty w he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro r k off v o ty w he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro r key data pu he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro key dest he; cases he <;> exact ⟨by omega, rfl, rfl⟩)
      | (intro r a b he; cases he <;> exact ⟨by omega, rfl, rfl⟩)
      | (intro l he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro q he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro p he; cases he <;> exact ⟨by omega, rfl⟩)

        | (intro d he; cases he <;> first
        | exact Or.inl (And.intro (by omega) rfl)
        | exact Or.inr (And.intro (by omega) rfl))

        | (intro k he; cases he <;> first
        | exact Or.inl (And.intro (by omega) rfl)
        | exact Or.inr (Or.inl (And.intro (by omega) rfl))
        | exact Or.inr (Or.inr (Or.inl (And.intro (by omega) rfl)))
        | exact Or.inr (Or.inr (Or.inr (Or.inl (And.intro (by omega) rfl))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (And.intro (by omega) rfl)))))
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

        | (intro k off v o ty w a he; cases he <;> first
        | exact Or.inl (And.intro (by omega) rfl)
        | exact Or.inr (And.intro (by omega) rfl))
      | (intro r k off o ty w he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro r k off v o ty w he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro r key data pu he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro key dest he; cases he <;> exact ⟨by omega, rfl, rfl⟩)
      | (intro r a b he; cases he <;> exact ⟨by omega, rfl, rfl⟩)
      | (intro l he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro q he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro p he; cases he <;> exact ⟨by omega, rfl⟩)

        | (intro d he; cases he <;> first
        | exact Or.inl (And.intro (by omega) rfl)
        | exact Or.inr (And.intro (by omega) rfl))

        | (intro k he; cases he <;> first
        | exact Or.inl (And.intro (by omega) rfl)
        | exact Or.inr (Or.inl (And.intro (by omega) rfl))
        | exact Or.inr (Or.inr (Or.inl (And.intro (by omega) rfl)))
        | exact Or.inr (Or.inr (Or.inr (Or.inl (And.intro (by omega) rfl))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (And.intro (by omega) rfl)))))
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

        | (intro k off v o ty w a he; cases he <;> first
        | exact Or.inl (And.intro (by omega) rfl)
        | exact Or.inr (And.intro (by omega) rfl))
      | (intro r k off o ty w he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro r k off v o ty w he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro r key data pu he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro key dest he; cases he <;> exact ⟨by omega, rfl, rfl⟩)
      | (intro r a b he; cases he <;> exact ⟨by omega, rfl, rfl⟩)
      | (intro l he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro q he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro p he; cases he <;> exact ⟨by omega, rfl⟩)

        | (intro d he; cases he <;> first
        | exact Or.inl (And.intro (by omega) rfl)
        | exact Or.inr (And.intro (by omega) rfl))

        | (intro k he; cases he <;> first
        | exact Or.inl (And.intro (by omega) rfl)
        | exact Or.inr (Or.inl (And.intro (by omega) rfl))
        | exact Or.inr (Or.inr (Or.inl (And.intro (by omega) rfl)))
        | exact Or.inr (Or.inr (Or.inr (Or.inl (And.intro (by omega) rfl))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (And.intro (by omega) rfl)))))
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

        | (intro k off v o ty w a he; cases he <;> first
        | exact Or.inl (And.intro (by omega) rfl)
        | exact Or.inr (And.intro (by omega) rfl))
      | (intro r k off o ty w he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro r k off v o ty w he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro r key data pu he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro key dest he; cases he <;> exact ⟨by omega, rfl, rfl⟩)
      | (intro r a b he; cases he <;> exact ⟨by omega, rfl, rfl⟩)
      | (intro l he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro q he; cases he <;> exact ⟨by omega, rfl⟩)
      | (intro p he; cases he <;> exact ⟨by omega, rfl⟩)

        | (intro d he; cases he <;> first
        | exact Or.inl (And.intro (by omega) rfl)
        | exact Or.inr (And.intro (by omega) rfl))

        | (intro k he; cases he <;> first
        | exact Or.inl (And.intro (by omega) rfl)
        | exact Or.inr (Or.inl (And.intro (by omega) rfl))
        | exact Or.inr (Or.inr (Or.inl (And.intro (by omega) rfl)))
        | exact Or.inr (Or.inr (Or.inr (Or.inl (And.intro (by omega) rfl))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (And.intro (by omega) rfl)))))
  omega

end Gabbro.Core.Goal.M1
