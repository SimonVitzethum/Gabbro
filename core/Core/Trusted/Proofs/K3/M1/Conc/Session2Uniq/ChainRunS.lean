module

public import Core.Trusted.Proofs.K3.M1.Conc.Session2Uniq.ChainRankS
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session2

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The system runs of the block schedule on S (assignment K3-W5 r4, NV:161),
  `p_sessC` to `p_sessB` direction: at a `p_sessC` step its trace grows, and
  the schedule deliveries from `p_sessC` deliver, are in order, and cover
  every `p_sessB` receipt.
-/

/-- At a `p_sessC` step of the schedule, its trace grows and `p_sessB` stays. -/
theorem chainTrs_succ_C {hwC hwB : S.SHw} {t : Nat} (hC : chainStepC t = true) :
    chainTrs hwC hwB (t + 1) 0 = chainTrs hwC hwB t 0 ++ [cStepAt hwC (chainC t)] ∧
    chainTrs hwC hwB (t + 1) 1 = chainTrs hwC hwB t 1 := by
  have hC1 : chainC (t + 1) = chainC t + 1 := by
    rw [chainC_succ, if_pos hC]
  have hB1 : chainB (t + 1) = chainB t := by
    rw [chainB_succ, if_pos hC, Nat.add_zero]
  constructor
  · simp only [chainTrs, ↓reduceIte, hC1]
    exact cPref_succ _ _
  · simp only [chainTrs, show ¬ ((1 : Nat) = 0) by omega, ↓reduceIte, hB1]

/-- At a `p_sessB` step of the schedule, its trace grows and `p_sessC` stays. -/
theorem chainTrs_succ_B {hwC hwB : S.SHw} {t : Nat} (hC : chainStepC t = false) :
    chainTrs hwC hwB (t + 1) 1 = chainTrs hwC hwB t 1 ++ [bStepAt hwB (chainB t)] ∧
    chainTrs hwC hwB (t + 1) 0 = chainTrs hwC hwB t 0 := by
  have hf : ¬ (chainStepC t = true) := by
    rw [hC]
    exact Bool.false_ne_true
  have hB1 : chainB (t + 1) = chainB t + 1 := by
    rw [chainB_succ, if_neg hf]
  have hC1 : chainC (t + 1) = chainC t := by
    rw [chainC_succ, if_neg hf, Nat.add_zero]
  constructor
  · simp only [chainTrs, show ¬ ((1 : Nat) = 0) by omega, ↓reduceIte, hB1]
    exact bPref_succ _ _
  · simp only [chainTrs, ↓reduceIte, hC1]

/-- Deliveries from `p_sessC` arrive at `p_sessB`. -/
theorem chainDlvC_recvs {M : CodeModel} {hwC hwB : S.SHw} {t i j v : Nat}
    (hd : chainDlvC (chainB t) i = some j)
    (hs : S.SendsOn (M.simage p_sessC) (cPref hwC (chainC t)) i 0 v) :
    S.RecvsOn (M.simage p_sessB) (bPref hwB (chainB t)) j 0 v := by
  rcases sendsOn_cPref hs with ⟨rfl, -, rfl⟩ | ⟨rr, rfl, -, rfl⟩
  · by_cases hb : 5 ≤ chainB t
    · simp only [chainDlvC, hb, ↓reduceIte] at hd
      injection hd with hj
      subst hj
      exact recvsOn_bPref4 (rr := 0) hb
    · simp only [chainDlvC, hb, ↓reduceIte] at hd
      cases hd
  · have h17le : 17 ≤ 6 + 13 * rr + 11 := by
      rw [form17]
      exact Nat.le_add_right _ _
    have hi5 : ¬ (6 + 13 * rr + 11 = 5) := by
      intro h5
      rw [h5] at h17le
      exact (by decide : ¬ (17 : Nat) ≤ 5) h17le
    have hmod : (6 + 13 * rr + 11 - 17) % 13 = 0 := by
      have e : 6 + 13 * rr + 11 - 17 = 13 * rr := by
        rw [form17, Nat.add_sub_cancel_left]
      rw [e, Nat.mul_mod_right]
    by_cases hb : 6 + 13 * rr + 11 + 1 ≤ chainB t
    · simp only [chainDlvC, hi5, h17le, hmod, hb, and_true, true_and,
        ↓reduceIte] at hd
      injection hd with hj
      subst hj
      have hlt : 13 * (rr + 1) + 4 < chainB t := by
        rw [form17B, ← form17]
        exact hb
      rw [form17, ← form17B]
      exact recvsOn_bPref4 hlt
    · simp only [chainDlvC, hi5, h17le, hmod, hb, and_true, true_and,
        ↓reduceIte] at hd
      cases hd

/-- Deliveries from `p_sessC` are in order. -/
theorem chainDlvC_inorder {M : CodeModel} {hwC hwB : S.SHw} {t i i' j' v v' : Nat}
    (hii' : i < i')
    (hs : S.SendsOn (M.simage p_sessC) (cPref hwC (chainC t)) i 0 v)
    (hs' : S.SendsOn (M.simage p_sessC) (cPref hwC (chainC t)) i' 0 v')
    (hd : chainDlvC (chainB t) i' = some j') :
    ∃ j, chainDlvC (chainB t) i = some j ∧ j < j' := by
  rcases sendsOn_cPref hs with ⟨rfl, -, rfl⟩ | ⟨a, rfl, -, rfl⟩ <;>
    rcases sendsOn_cPref hs' with ⟨rfl, -, rfl⟩ | ⟨b, rfl, -, rfl⟩
  · exact (Nat.lt_irrefl 5 hii').elim
  · have h17le : 17 ≤ 6 + 13 * b + 11 := by
      rw [form17]
      exact Nat.le_add_right _ _
    have hi5 : ¬ (6 + 13 * b + 11 = 5) := by
      intro h5
      rw [h5] at h17le
      exact (by decide : ¬ (17 : Nat) ≤ 5) h17le
    have hmod : (6 + 13 * b + 11 - 17) % 13 = 0 := by
      have e : 6 + 13 * b + 11 - 17 = 13 * b := by
        rw [form17, Nat.add_sub_cancel_left]
      rw [e, Nat.mul_mod_right]
    by_cases hb : 6 + 13 * b + 11 + 1 ≤ chainB t
    · simp only [chainDlvC, hi5, h17le, hmod, hb, and_true, true_and,
        ↓reduceIte] at hd
      injection hd with hj
      subst hj
      have hb5 : 5 ≤ chainB t :=
        le_trans (le_trans (le_trans (show (5 : Nat) ≤ 17 by decide) h17le) (Nat.le_succ _)) hb
      refine ⟨4, by simp only [chainDlvC, hb5, ↓reduceIte], ?_⟩
      exact Nat.lt_of_lt_of_le (show (4 : Nat) < 17 by decide) h17le
    · simp only [chainDlvC, hi5, h17le, hmod, hb, and_true, true_and,
        ↓reduceIte] at hd
      cases hd
  · have h17le : 17 ≤ 6 + 13 * a + 11 := by
      rw [form17]
      exact Nat.le_add_right _ _
    exact absurd (le_trans h17le (Nat.le_of_lt hii')) (by decide)
  · have h17le : 17 ≤ 6 + 13 * a + 11 := by
      rw [form17]
      exact Nat.le_add_right _ _
    have hi5 : ¬ (6 + 13 * a + 11 = 5) := by
      intro h5
      rw [h5] at h17le
      exact (by decide : ¬ (17 : Nat) ≤ 5) h17le
    have hmod : (6 + 13 * a + 11 - 17) % 13 = 0 := by
      have e : 6 + 13 * a + 11 - 17 = 13 * a := by
        rw [form17, Nat.add_sub_cancel_left]
      rw [e, Nat.mul_mod_right]
    have h17le' : 17 ≤ 6 + 13 * b + 11 := by
      rw [form17]
      exact Nat.le_add_right _ _
    have hi5' : ¬ (6 + 13 * b + 11 = 5) := by
      intro h5
      rw [h5] at h17le'
      exact (by decide : ¬ (17 : Nat) ≤ 5) h17le'
    have hmod' : (6 + 13 * b + 11 - 17) % 13 = 0 := by
      have e : 6 + 13 * b + 11 - 17 = 13 * b := by
        rw [form17, Nat.add_sub_cancel_left]
      rw [e, Nat.mul_mod_right]
    by_cases hb : 6 + 13 * b + 11 + 1 ≤ chainB t
    · simp only [chainDlvC, hi5', h17le', hmod', hb, and_true, true_and,
        ↓reduceIte] at hd
      injection hd with hj
      subst hj
      have hb2 : 6 + 13 * a + 11 + 1 ≤ chainB t :=
        le_trans (Nat.succ_le_of_lt hii') (le_trans (Nat.le_succ _) hb)
      refine ⟨6 + 13 * a + 11,
        by simp only [chainDlvC, hi5, h17le, hmod, hb2, and_true, true_and,
          ↓reduceIte], hii'⟩
    · simp only [chainDlvC, hi5', h17le', hmod', hb, and_true, true_and,
        ↓reduceIte] at hd
      cases hd

/-- Every `p_sessB` receipt in the schedule is a delivered `p_sessC` send. -/
theorem chainDlvC_receipts {M : CodeModel} {hwC hwB : S.SHw} {t j v : Nat}
    (hrec : S.RecvsOn (M.simage p_sessB) (bPref hwB (chainB t)) j 0 v) :
    ∃ i, chainDlvC (chainB t) i = some j ∧
      S.SendsOn (M.simage p_sessC) (cPref hwC (chainC t)) i 0 v := by
  have hrec2 := hrec
  obtain ⟨k, l, s, nn, args, r', ps, hi, hv, hin2, -⟩ := hrec2
  have hjlt : j < chainB t := by
    by_contra hc
    have hnone : (bPref hwB (chainB t))[j]? = none :=
      List.getElem?_eq_none_iff.mpr (by
        rw [bPref_length]
        exact Nat.not_lt.mp hc)
    rw [hnone] at hi
    cases hi
  rcases recvsOn_bPref hrec with ⟨rr, rfl, -, rfl⟩
  cases rr with
  | zero =>
    have hb : 5 ≤ chainB t := hjlt
    have hcc : 5 < chainC t := chainB_to_chainC (s := 0) hb
    refine ⟨5, ?_, sendsOn_cPref5 hcc⟩
    simp only [chainDlvC, hb, ↓reduceIte]
  | succ rr =>
    have h17le : 17 ≤ 6 + 13 * rr + 11 := by
      rw [form17]
      exact Nat.le_add_right _ _
    have hi5 : ¬ (6 + 13 * rr + 11 = 5) := by
      intro h5
      rw [h5] at h17le
      exact (by decide : ¬ (17 : Nat) ≤ 5) h17le
    have hmod : (6 + 13 * rr + 11 - 17) % 13 = 0 := by
      have e : 6 + 13 * rr + 11 - 17 = 13 * rr := by
        rw [form17, Nat.add_sub_cancel_left]
      rw [e, Nat.mul_mod_right]
    have hb : 6 + 13 * rr + 11 + 1 ≤ chainB t := by
      have e : 6 + 13 * rr + 11 + 1 = 13 * (rr + 1) + 4 + 1 := by
        rw [form17, form17B]
      rw [e]
      exact hjlt
    have hlt : 6 + 13 * rr + 11 < chainC t := by
      have hb2 : 13 * (rr + 1) + 5 ≤ chainB t := hjlt
      have hcc := chainB_to_chainC hb2
      have step1 : 6 + 13 * rr + 11 < 13 * (rr + 1) + 6 := by
        rw [form17, Nat.mul_add, Nat.mul_one]
        have e1 : (13 * rr + 13) + 6 = 13 * rr + 19 := by
          rw [Nat.add_assoc, Nat.add_comm (13 * rr) (13 + 6),
            Nat.add_comm (13 + 6) (13 * rr)]
        rw [e1, Nat.add_comm (13 * rr) 19]
        exact Nat.add_lt_add_right (by omega) _
      exact Nat.lt_of_lt_of_le step1 hcc
    refine ⟨6 + 13 * rr + 11, ?_, sendsOn_cPref11 hlt⟩
    simp only [chainDlvC, hi5, h17le, hmod, hb, and_true, true_and,
      ↓reduceIte]
    rw [form17, form17B]

end Gabbro.Core.Goal.M1.Session2
