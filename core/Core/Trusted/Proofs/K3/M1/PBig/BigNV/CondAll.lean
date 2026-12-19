module

public import Core.Trusted.Proofs.K3.M1.PBig.Big.Inv
public import Core.Trusted.Proofs.K3.M1.PBig.BigNV.ClassLow
public import Core.Trusted.Proofs.K3.M1.PBig.BigNV.ClassHigh
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Goal

/-!
  The instruction classification and register conditions of `p_big` over the whole
  text: at every body address the instruction shape is read off the segment index
  lemmas (`ClassLow`/`ClassHigh`), and the conditions the acting-step existence
  lemma of `BigNV/Advance.lean` reads follow from the invariant: allocation size
  registers hold `0` or `512`, page registers at the page allocations hold `1`,
  and no lock, join, preempt or stop stands at any address but its own segment.
-/

/-- Some instruction stands at the program counter of an invariant state at body
    offset at most `147` of `p_big`. -/
theorem pBig_instr_some {M : CodeModel} (hM : M.elaborate = elaborateText) {u : CSys}
    (hu : PBigInv u) (hpc147 : (u.ctl 0).pc ≤ pBigBase + 147) :
    ∃ i, (M.code p_big).instr (u.ctl 0).pc = some i := by
  have h1 := hu.pcRange.1
  have hm : (u.ctl 0).pc - pBigBase < 148 := by omega
  have hne : pBigS[(u.ctl 0).pc - pBigBase]? ≠ none := by
    intro hh
    rw [List.getElem?_eq_none_iff, pBigS_length] at hh
    omega
  obtain ⟨s0, hs⟩ := Option.ne_none_iff_exists.mp hne
  have hi := pBig_instr_at hM hs.symm
  rw [show pBigBase + ((u.ctl 0).pc - pBigBase) = (u.ctl 0).pc by omega] at hi
  exact ⟨_, hi⟩

/-- The instruction classification of `p_big`: operand facts of the allocations
    (size register `0`, page register `3` at the two page allocations), the lock
    address, the branch shapes (every branch targets the address two on, on
    register `5` at the first branch, `8` at the checked-allocation branches and
    `9` at the page-allocation branches), the jump targets that lie on the
    success path, and the checked-allocation addresses with their status
    register. -/
theorem pBig_instr_class {M : CodeModel} (hM : M.elaborate = elaborateText) {pc : Nat}
    {i : Instr} (hi : (M.code p_big).instr pc = some i)
    (hpcrange : pBigBase ≤ pc ∧ pc ≤ pBigBase + 147) :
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
      ∃ k st pg lb pu, i = .allocP k st pg lb pu ∧ st = 9 ∧ pg = 3) ∧
    ((pc = pBigBase + 1 ∨ pc = pBigBase + 6 ∨ pc = pBigBase + 9 ∨
      pc = pBigBase + 12 ∨ pc = pBigBase + 24 ∨ pc = pBigBase + 31 ∨
      pc = pBigBase + 40 ∨ pc = pBigBase + 49 ∨ pc = pBigBase + 54 ∨
      pc = pBigBase + 62 ∨ pc = pBigBase + 71 ∨ pc = pBigBase + 80 ∨
      pc = pBigBase + 88 ∨ pc = pBigBase + 96 ∨ pc = pBigBase + 102 ∨
      pc = pBigBase + 109 ∨ pc = pBigBase + 112 ∨ pc = pBigBase + 129) →
      ∃ r tg, i = .branch r tg ∧ tg = pc + 2 ∧ (r = 5 ∨ r = 8 ∨ r = 9)) := by
  have hb : pBigBase = 12 := pBigBase_eq
  have h12 :     ((pc = pBigBase + 1 ∨ pc = pBigBase + 6 ∨ pc = pBigBase + 9 ∨
      pc = pBigBase + 12 ∨ pc = pBigBase + 24 ∨ pc = pBigBase + 31 ∨
      pc = pBigBase + 40 ∨ pc = pBigBase + 49 ∨ pc = pBigBase + 54 ∨
      pc = pBigBase + 62 ∨ pc = pBigBase + 71 ∨ pc = pBigBase + 80 ∨
      pc = pBigBase + 88 ∨ pc = pBigBase + 96 ∨ pc = pBigBase + 102 ∨
      pc = pBigBase + 109 ∨ pc = pBigBase + 112 ∨ pc = pBigBase + 129) →
      ∃ r tg, i = .branch r tg ∧ tg = pc + 2 ∧ (r = 5 ∨ r = 8 ∨ r = 9)) := by
    intro hpc

    rcases hpc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · have hs : pBigS[1]? = some (.branch (.num 5) (pBigBase + 3)) := by
        rw [pBigS_branch (show (1 : Nat) < 4 by omega)]
        simp only [pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAccessSeg, pBigSwapSeg,
          pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg, pBigProtectSeg, pBigRevokeSeg,
          pBigGrantSeg, pBigShareSeg, pBigCtEqSeg, pBigMacSeg, allocPairBody, allocOpBody,
          List.getElem?_cons_succ, List.getElem?_cons_zero]
      have hi2 := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hi2
      rw [hi] at hi2
      simp only [Option.some.injEq] at hi2
      exact ⟨5, pBigBase + 3, hi2, by omega, Or.inl rfl⟩
    · have hs : pBigS[6]? = some (.branch (.num 8) (pBigBase + 8)) := by
        rw [pBigS_cryptoWrap (show (2 : Nat) < 18 by omega)]
        simp only [pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAccessSeg, pBigSwapSeg,
          pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg, pBigProtectSeg, pBigRevokeSeg,
          pBigGrantSeg, pBigShareSeg, pBigCtEqSeg, pBigMacSeg, allocPairBody, allocOpBody,
          List.getElem?_cons_succ, List.getElem?_cons_zero]
      have hi2 := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hi2
      rw [hi] at hi2
      simp only [Option.some.injEq] at hi2
      exact ⟨8, _, hi2, by omega, Or.inr (Or.inl rfl)⟩
    · have hs : pBigS[9]? = some (.branch (.num 8) (pBigBase + 11)) := by
        rw [pBigS_cryptoWrap (show (5 : Nat) < 18 by omega)]
        simp only [pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAccessSeg, pBigSwapSeg,
          pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg, pBigProtectSeg, pBigRevokeSeg,
          pBigGrantSeg, pBigShareSeg, pBigCtEqSeg, pBigMacSeg, allocPairBody, allocOpBody,
          List.getElem?_cons_succ, List.getElem?_cons_zero]
      have hi2 := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hi2
      rw [hi] at hi2
      simp only [Option.some.injEq] at hi2
      exact ⟨8, _, hi2, by omega, Or.inr (Or.inl rfl)⟩
    · have hs : pBigS[12]? = some (.branch (.num 8) (pBigBase + 14)) := by
        rw [pBigS_cryptoWrap (show (8 : Nat) < 18 by omega)]
        simp only [pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAccessSeg, pBigSwapSeg,
          pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg, pBigProtectSeg, pBigRevokeSeg,
          pBigGrantSeg, pBigShareSeg, pBigCtEqSeg, pBigMacSeg, allocPairBody, allocOpBody,
          List.getElem?_cons_succ, List.getElem?_cons_zero]
      have hi2 := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hi2
      rw [hi] at hi2
      simp only [Option.some.injEq] at hi2
      exact ⟨8, _, hi2, by omega, Or.inr (Or.inl rfl)⟩
    · have hs : pBigS[24]? = some (.branch (.num 8) (pBigBase + 26)) := by
        rw [pBigS_allocFree1 (show (2 : Nat) < 5 by omega)]
        simp only [pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAccessSeg, pBigSwapSeg,
          pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg, pBigProtectSeg, pBigRevokeSeg,
          pBigGrantSeg, pBigShareSeg, pBigCtEqSeg, pBigMacSeg, allocPairBody, allocOpBody,
          List.getElem?_cons_succ, List.getElem?_cons_zero]
      have hi2 := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hi2
      rw [hi] at hi2
      simp only [Option.some.injEq] at hi2
      exact ⟨8, _, hi2, by omega, Or.inr (Or.inl rfl)⟩
    · have hs : pBigS[31]? = some (.branch (.num 8) (pBigBase + 33)) := by
        rw [pBigS_access (show (2 : Nat) < 9 by omega)]
        simp only [pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAccessSeg, pBigSwapSeg,
          pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg, pBigProtectSeg, pBigRevokeSeg,
          pBigGrantSeg, pBigShareSeg, pBigCtEqSeg, pBigMacSeg, allocPairBody, allocOpBody,
          List.getElem?_cons_succ, List.getElem?_cons_zero]
      have hi2 := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hi2
      rw [hi] at hi2
      simp only [Option.some.injEq] at hi2
      exact ⟨8, _, hi2, by omega, Or.inr (Or.inl rfl)⟩
    · have hs : pBigS[40]? = some (.branch (.num 8) (pBigBase + 42)) := by
        rw [pBigS_swap (show (2 : Nat) < 9 by omega)]
        simp only [pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAccessSeg, pBigSwapSeg,
          pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg, pBigProtectSeg, pBigRevokeSeg,
          pBigGrantSeg, pBigShareSeg, pBigCtEqSeg, pBigMacSeg, allocPairBody, allocOpBody,
          List.getElem?_cons_succ, List.getElem?_cons_zero]
      have hi2 := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hi2
      rw [hi] at hi2
      simp only [Option.some.injEq] at hi2
      exact ⟨8, _, hi2, by omega, Or.inr (Or.inl rfl)⟩
    · have hs : pBigS[49]? = some (.branch (.num 8) (pBigBase + 51)) := by
        rw [pBigS_allocFree2 (show (2 : Nat) < 5 by omega)]
        simp only [pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAccessSeg, pBigSwapSeg,
          pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg, pBigProtectSeg, pBigRevokeSeg,
          pBigGrantSeg, pBigShareSeg, pBigCtEqSeg, pBigMacSeg, allocPairBody, allocOpBody,
          List.getElem?_cons_succ, List.getElem?_cons_zero]
      have hi2 := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hi2
      rw [hi] at hi2
      simp only [Option.some.injEq] at hi2
      exact ⟨8, _, hi2, by omega, Or.inr (Or.inl rfl)⟩
    · have hs : pBigS[54]? = some (.branch (.num 8) (pBigBase + 56)) := by
        rw [pBigS_quarantine (show (2 : Nat) < 8 by omega)]
        simp only [pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAccessSeg, pBigSwapSeg,
          pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg, pBigProtectSeg, pBigRevokeSeg,
          pBigGrantSeg, pBigShareSeg, pBigCtEqSeg, pBigMacSeg, allocPairBody, allocOpBody,
          List.getElem?_cons_succ, List.getElem?_cons_zero]
      have hi2 := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hi2
      rw [hi] at hi2
      simp only [Option.some.injEq] at hi2
      exact ⟨8, _, hi2, by omega, Or.inr (Or.inl rfl)⟩
    · have hs : pBigS[62]? = some (.branch (.num 8) (pBigBase + 64)) := by
        rw [pBigS_erase (show (2 : Nat) < 9 by omega)]
        simp only [pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAccessSeg, pBigSwapSeg,
          pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg, pBigProtectSeg, pBigRevokeSeg,
          pBigGrantSeg, pBigShareSeg, pBigCtEqSeg, pBigMacSeg, allocPairBody, allocOpBody,
          List.getElem?_cons_succ, List.getElem?_cons_zero]
      have hi2 := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hi2
      rw [hi] at hi2
      simp only [Option.some.injEq] at hi2
      exact ⟨8, _, hi2, by omega, Or.inr (Or.inl rfl)⟩
    · have hs : pBigS[71]? = some (.branch (.num 8) (pBigBase + 73)) := by
        rw [pBigS_persist (show (2 : Nat) < 9 by omega)]
        simp only [pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAccessSeg, pBigSwapSeg,
          pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg, pBigProtectSeg, pBigRevokeSeg,
          pBigGrantSeg, pBigShareSeg, pBigCtEqSeg, pBigMacSeg, allocPairBody, allocOpBody,
          List.getElem?_cons_succ, List.getElem?_cons_zero]
      have hi2 := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hi2
      rw [hi] at hi2
      simp only [Option.some.injEq] at hi2
      exact ⟨8, _, hi2, by omega, Or.inr (Or.inl rfl)⟩
    · have hs : pBigS[80]? = some (.branch (.num 8) (pBigBase + 82)) := by
        rw [pBigS_protect (show (2 : Nat) < 8 by omega)]
        simp only [pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAccessSeg, pBigSwapSeg,
          pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg, pBigProtectSeg, pBigRevokeSeg,
          pBigGrantSeg, pBigShareSeg, pBigCtEqSeg, pBigMacSeg, allocPairBody, allocOpBody,
          List.getElem?_cons_succ, List.getElem?_cons_zero]
      have hi2 := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hi2
      rw [hi] at hi2
      simp only [Option.some.injEq] at hi2
      exact ⟨8, _, hi2, by omega, Or.inr (Or.inl rfl)⟩
    · have hs : pBigS[88]? = some (.branch (.num 8) (pBigBase + 90)) := by
        rw [pBigS_revoke (show (2 : Nat) < 8 by omega)]
        simp only [pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAccessSeg, pBigSwapSeg,
          pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg, pBigProtectSeg, pBigRevokeSeg,
          pBigGrantSeg, pBigShareSeg, pBigCtEqSeg, pBigMacSeg, allocPairBody, allocOpBody,
          List.getElem?_cons_succ, List.getElem?_cons_zero]
      have hi2 := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hi2
      rw [hi] at hi2
      simp only [Option.some.injEq] at hi2
      exact ⟨8, _, hi2, by omega, Or.inr (Or.inl rfl)⟩
    · have hs : pBigS[96]? = some (.branch (.num 9) (pBigBase + 98)) := by
        rw [pBigS_grant (show (2 : Nat) < 6 by omega)]
        simp only [pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAccessSeg, pBigSwapSeg,
          pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg, pBigProtectSeg, pBigRevokeSeg,
          pBigGrantSeg, pBigShareSeg, pBigCtEqSeg, pBigMacSeg, allocPairBody, allocOpBody,
          List.getElem?_cons_succ, List.getElem?_cons_zero]
      have hi2 := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hi2
      rw [hi] at hi2
      simp only [Option.some.injEq] at hi2
      exact ⟨9, _, hi2, by omega, Or.inr (Or.inr rfl)⟩
    · have hs : pBigS[102]? = some (.branch (.num 9) (pBigBase + 104)) := by
        rw [pBigS_share (show (2 : Nat) < 7 by omega)]
        simp only [pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAccessSeg, pBigSwapSeg,
          pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg, pBigProtectSeg, pBigRevokeSeg,
          pBigGrantSeg, pBigShareSeg, pBigCtEqSeg, pBigMacSeg, allocPairBody, allocOpBody,
          List.getElem?_cons_succ, List.getElem?_cons_zero]
      have hi2 := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hi2
      rw [hi] at hi2
      simp only [Option.some.injEq] at hi2
      exact ⟨9, _, hi2, by omega, Or.inr (Or.inr rfl)⟩
    · have hs : pBigS[109]? = some (.branch (.num 8) (pBigBase + 111)) := by
        rw [pBigS_ctEq (show (2 : Nat) < 16 by omega)]
        simp only [pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAccessSeg, pBigSwapSeg,
          pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg, pBigProtectSeg, pBigRevokeSeg,
          pBigGrantSeg, pBigShareSeg, pBigCtEqSeg, pBigMacSeg, allocPairBody, allocOpBody,
          List.getElem?_cons_succ, List.getElem?_cons_zero]
      have hi2 := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hi2
      rw [hi] at hi2
      simp only [Option.some.injEq] at hi2
      exact ⟨8, _, hi2, by omega, Or.inr (Or.inl rfl)⟩
    · have hs : pBigS[112]? = some (.branch (.num 8) (pBigBase + 114)) := by
        rw [pBigS_ctEq (show (5 : Nat) < 16 by omega)]
        simp only [pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAccessSeg, pBigSwapSeg,
          pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg, pBigProtectSeg, pBigRevokeSeg,
          pBigGrantSeg, pBigShareSeg, pBigCtEqSeg, pBigMacSeg, allocPairBody, allocOpBody,
          List.getElem?_cons_succ, List.getElem?_cons_zero]
      have hi2 := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hi2
      rw [hi] at hi2
      simp only [Option.some.injEq] at hi2
      exact ⟨8, _, hi2, by omega, Or.inr (Or.inl rfl)⟩
    · have hs : pBigS[129]? = some (.branch (.num 8) (pBigBase + 131)) := by
        rw [pBigS_mac (show (2 : Nat) < 7 by omega)]
        simp only [pBigBranchSeg, pBigCryptoWrapSeg, pBigAllocFreeSeg, pBigAccessSeg, pBigSwapSeg,
          pBigQuarantineSeg, pBigEraseSeg, pBigPersistSeg, pBigProtectSeg, pBigRevokeSeg,
          pBigGrantSeg, pBigShareSeg, pBigCtEqSeg, pBigMacSeg, allocPairBody, allocOpBody,
          List.getElem?_cons_succ, List.getElem?_cons_zero]
      have hi2 := pBig_instr_at hM hs
      simp only [elaborateStmt, elaborateOperand] at hi2
      rw [hi] at hi2
      simp only [Option.some.injEq] at hi2
      exact ⟨8, _, hi2, by omega, Or.inr (Or.inl rfl)⟩


  by_cases hlow : pc ≤ pBigBase + 93
  · obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ :=
      pBig_class_low hM hi hpcrange hlow
    exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, h12⟩
  · obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ :=
      pBig_class_high hM hi hpcrange (by omega)
    exact ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, h12⟩

/-- The instruction conditions of `p_big` at every body address but the lock
    address `135` and the stop address: allocation size registers hold `0` or
    `512`, page registers hold `0` or `1`, and no lock, join, preempt or stop
    stands there. These are the premises the acting-step existence lemma of
    `BigNV/Advance.lean` reads. -/
theorem pBig_cond_all {M : CodeModel} (hM : M.elaborate = elaborateText) {u : CSys}
    (hu : PBigInv u) (hpc146 : (u.ctl 0).pc ≤ pBigBase + 146)
    (hpc135 : (u.ctl 0).pc ≠ pBigBase + 135) {i : Instr}
    (hi : (M.code p_big).instr (u.ctl 0).pc = some i) :
    (∀ k sz lb kd pu ly ex, i = .alloc k sz lb kd pu ly ex →
      ((u.ctl 0).atJoin (M.code p_big)).reg sz = 0 ∨
        ((u.ctl 0).atJoin (M.code p_big)).reg sz = 512) ∧
    (∀ k st sz lb kd pu ly ex, i = .allocS k st sz lb kd pu ly ex →
      ((u.ctl 0).atJoin (M.code p_big)).reg sz = 0 ∨
        ((u.ctl 0).atJoin (M.code p_big)).reg sz = 512) ∧
    (∀ k st pg lb pu, i = .allocP k st pg lb pu →
      ((u.ctl 0).atJoin (M.code p_big)).reg pg = 0 ∨
        ((u.ctl 0).atJoin (M.code p_big)).reg pg = 1) ∧
    (∀ lk rk, i ≠ .lock lk rk) ∧
    (∀ r, i ≠ .join r) ∧
    (∀ r, i ≠ .preempt r) ∧
    (i ≠ .stop) := by
  have hclass := pBig_instr_class hM hi ⟨hu.pcRange.1, by omega⟩
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, -, -, -, -, -⟩ := hclass
  have hreg0 : ((u.ctl 0).atJoin (M.code p_big)).reg 0 = 0 ∨
      ((u.ctl 0).atJoin (M.code p_big)).reg 0 = 512 := by
    by_cases h1 : (u.ctl 0).pc ≤ pBigBase + 4
    · exact Or.inl (hu.reg0.1 (Or.inl h1))
    by_cases h2 : (u.ctl 0).pc = pBigBase + 28 ∨ (u.ctl 0).pc = pBigBase + 29
    · exact Or.inl (hu.reg0.1 (Or.inr h2))
    by_cases h3 : pBigBase + 142 ≤ (u.ctl 0).pc
    · exact Or.inl (hu.reg0.2.2 h3)
    · exact Or.inr (hu.reg0.2.1 (by omega))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k sz lb kd pu ly ex he
    have hsz := c1 k sz lb kd pu ly ex he
    subst hsz
    exact hreg0
  · intro k st sz lb kd pu ly ex he
    have hsz := c2 k st sz lb kd pu ly ex he
    subst hsz
    exact hreg0
  · intro k st pg lb pu he
    obtain ⟨hpg, hpc95⟩ := c3 k st pg lb pu he
    subst hpg
    exact Or.inr (hu.regVals.2.2.1 (by omega))
  · intro lk rk he
    exact hpc135 (c4 lk rk he)
  · intro r he
    exact c5 r he
  · intro r he
    exact c6 r he
  · intro he
    have h147 := c7 he
    omega

end Gabbro.Core.Goal.M1
