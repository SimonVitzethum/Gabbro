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
  are program-counter sensitive, body offsets from `94` on: the two stores
  and the comparison of the compare segment, the message authentication
  code, the unlock, the requirement, both domain switches, the question,
  and every free instruction with its handle register.
-/

/-- Instruction classification of `p_big` at body offsets from `94` on for
    the instructions whose residual facts are program-counter sensitive. -/
theorem pBig_class_extra_high {M : CodeModel} (hM : M.elaborate = elaborateText) {pc : Nat}
    {i : Instr} (hi : (M.code p_big).instr pc = some i)
    (hpcrange : pBigBase ≤ pc ∧ pc ≤ pBigBase + 147)
    (hpc94 : pBigBase + 94 ≤ pc) :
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
  by_cases hr94 : k < 100
  · obtain ⟨kk, hkk⟩ : ∃ kk, k = 94 + kk := ⟨k - 94, by omega⟩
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
  by_cases hr100 : k < 107
  · obtain ⟨kk, hkk⟩ : ∃ kk, k = 100 + kk := ⟨k - 100, by omega⟩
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
  by_cases hr107 : k < 123
  · obtain ⟨kk, hkk⟩ : ∃ kk, k = 107 + kk := ⟨k - 107, by omega⟩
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
  by_cases hr123 : k < 124
  · obtain ⟨kk, hkk⟩ : ∃ kk, k = 123 + kk := ⟨k - 123, by omega⟩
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
  by_cases hr124 : k < 127
  · obtain ⟨kk, hkk⟩ : ∃ kk, k = 124 + kk := ⟨k - 124, by omega⟩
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
  by_cases hr127 : k < 134
  · obtain ⟨kk, hkk⟩ : ∃ kk, k = 127 + kk := ⟨k - 127, by omega⟩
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
  by_cases hr134 : k < 135
  · obtain ⟨kk, hkk⟩ : ∃ kk, k = 134 + kk := ⟨k - 134, by omega⟩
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
  by_cases hr135 : k < 137
  · obtain ⟨kk, hkk⟩ : ∃ kk, k = 135 + kk := ⟨k - 135, by omega⟩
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
  by_cases hr137 : k < 139
  · obtain ⟨kk, hkk⟩ : ∃ kk, k = 137 + kk := ⟨k - 137, by omega⟩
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
  by_cases hr139 : k < 141
  · obtain ⟨kk, hkk⟩ : ∃ kk, k = 139 + kk := ⟨k - 139, by omega⟩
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
  by_cases hr141 : k < 143
  · obtain ⟨kk, hkk⟩ : ∃ kk, k = 141 + kk := ⟨k - 141, by omega⟩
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
  by_cases hr143 : k < 147
  · obtain ⟨kk, hkk⟩ : ∃ kk, k = 143 + kk := ⟨k - 143, by omega⟩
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
  by_cases hr147 : k < 148
  · obtain ⟨kk, hkk⟩ : ∃ kk, k = 147 + kk := ⟨k - 147, by omega⟩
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
