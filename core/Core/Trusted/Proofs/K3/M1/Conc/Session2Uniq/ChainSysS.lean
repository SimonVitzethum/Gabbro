module

public import Core.Trusted.Proofs.K3.M1.Conc.Session2Uniq.ChainIoS
public import Core.Trusted.Proofs.K3.M1.Conc.Session2Uniq.ChainStateS
public import Core.Trusted.Proofs.K3.M1.Conc.Session2Uniq.Arith26

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session2

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The block schedule of the output-first pair on S (assignment K3-W5 r4,
  NV:161): `p_sessC`'s initial segment, then alternating rounds of
  `p_sessB`/`p_sessC`. Counts by the closed form over `26`-blocks, their
  growth, causality between the counts, the `26`-periodicity and the
  deliveries of the schedule.
-/

/-- Is global step `t` a step of `p_sessC` in the schedule? -/
def chainStepC (t : Nat) : Bool := decide (t < 6 ∨ 13 ≤ (t - 6) % 26)

/-- The number of `p_sessC` steps among the first `t` global steps. -/
def chainC (t : Nat) : Nat :=
  if t ≤ 6 then t else 6 + 13 * ((t - 6) / 26) + ((t - 6) % 26 - 13)

/-- The number of `p_sessB` steps among the first `t` global steps. -/
def chainB (t : Nat) : Nat :=
  if t ≤ 6 then 0 else 13 * ((t - 6) / 26) + min 13 ((t - 6) % 26)

/-- `chainC` on the initial segment. -/
theorem chainC_of_le6 {t : Nat} (h : t ≤ 6) : chainC t = t := by
  simp only [chainC, h, ↓reduceIte]

/-- `chainB` on the initial segment. -/
theorem chainB_of_le6 {t : Nat} (h : t ≤ 6) : chainB t = 0 := by
  simp only [chainB, h, ↓reduceIte]

/-- `chainC` past the initial segment, in block form. -/
theorem chainC_eq {t : Nat} (h : 6 ≤ t) :
    chainC t = 6 + 13 * ((t - 6) / 26) + ((t - 6) % 26 - 13) := by
  by_cases hle : t ≤ 6
  · have ht6 : t = 6 := le_antisymm hle h
    subst ht6
    rw [chainC_of_le6 (Nat.le_refl 6)]
  · simp only [chainC, hle, ↓reduceIte]

/-- `chainB` past the initial segment, in block form. -/
theorem chainB_eq {t : Nat} (h : 6 ≤ t) :
    chainB t = 13 * ((t - 6) / 26) + min 13 ((t - 6) % 26) := by
  by_cases hle : t ≤ 6
  · have ht6 : t = 6 := le_antisymm hle h
    subst ht6
    rw [chainB_of_le6 (Nat.le_refl 6)]
    decide
  · simp only [chainB, hle, ↓reduceIte]

/-- The two counts add to the global time. -/
theorem chainC_add_chainB : ∀ t, chainC t + chainB t = t := by
  intro t
  by_cases h6 : t ≤ 6
  · rw [chainC_of_le6 h6, chainB_of_le6 h6, Nat.add_zero]
  · have h6' : 6 ≤ t := Nat.le_of_lt (Nat.not_le.mp h6)
    obtain ⟨q, m, hm, hs, hdq, hmq⟩ := eq6_add26 h6'
    have hmin : min 13 m + (m - 13) = m := min13_split
    have ht_eq : t = 6 + (26 * q + m) := by
      calc t = (t - 6) + 6 := (Nat.sub_add_cancel h6').symm
        _ = 6 + (26 * q + m) := by rw [hs, Nat.add_comm]
    have h26 : 26 * q = 13 * q + 13 * q := Nat.add_mul 13 13 q
    rw [chainC_eq h6', chainB_eq h6', hdq, hmq, ht_eq]
    calc (6 + 13 * q + (m - 13)) + (13 * q + min 13 m)
        = 6 + (13 * q + 13 * q) + (min 13 m + (m - 13)) := by ac_rfl
      _ = 6 + (26 * q + m) := by rw [← h26, hmin, Nat.add_assoc]

/-- One global step grows `chainC` exactly at `p_sessC` steps. -/
theorem chainC_succ (t : Nat) :
    chainC (t + 1) = chainC t + (if chainStepC t then 1 else 0) := by
  by_cases ht6 : t < 6
  · have hC : chainStepC t = true := by
      simp only [chainStepC, decide_eq_true_eq]
      exact Or.inl ht6
    rw [chainC_of_le6 (Nat.le_of_lt ht6), chainC_of_le6 (Nat.succ_le_of_lt ht6)]
    simp only [hC, ↓reduceIte]
  · have ht6' : 6 ≤ t := Nat.not_lt.mp ht6
    obtain ⟨q, m, hm, hs, hdq, hmq⟩ := eq6_add26 ht6'
    have hC1 : (t + 1) - 6 = 26 * q + (m + 1) := by
      calc (t + 1) - 6 = (t - 6) + 1 := by
              rw [Nat.add_comm t 1, Nat.add_sub_assoc ht6' 1, Nat.add_comm 1 (t - 6)]
        _ = 26 * q + (m + 1) := by rw [hs, Nat.add_assoc]
    by_cases hm13 : 13 ≤ m
    · have hC : chainStepC t = true := by
        simp only [chainStepC, decide_eq_true_eq]
        exact Or.inr (by rw [hmq]; exact hm13)
      by_cases hm25 : m < 25
      · have hd1 : ((t + 1) - 6) / 26 = q := by
          rw [hC1]
          exact div26_add (Nat.add_lt_add_right hm25 1)
        have hm1 : ((t + 1) - 6) % 26 = m + 1 := by
          rw [hC1]
          exact mod26_add (Nat.add_lt_add_right hm25 1)
        have hsub : (m + 1) - 13 = (m - 13) + 1 := by
          rw [Nat.add_comm m 1, Nat.add_sub_assoc hm13 1, Nat.add_comm 1 (m - 13)]
        rw [chainC_eq ht6', chainC_eq (Nat.le_succ_of_le ht6'), hd1, hm1, hdq, hmq, hC]
        simp only [↓reduceIte]
        rw [hsub, ← Nat.add_assoc]
      · have hm25' : m = 25 := le_antisymm (Nat.le_of_lt_succ hm) (Nat.not_lt.mp hm25)
        subst hm25'
        have hC1' : (t + 1) - 6 = 26 * (q + 1) + 0 := by
          calc (t + 1) - 6 = (t - 6) + 1 := by
                  rw [Nat.add_comm t 1, Nat.add_sub_assoc ht6' 1, Nat.add_comm 1 (t - 6)]
            _ = 26 * q + 25 + 1 := by rw [hs]
            _ = 26 * (q + 1) + 0 := by
                  rw [Nat.mul_add, Nat.mul_one, Nat.add_zero]
        have hd1 : ((t + 1) - 6) / 26 = q + 1 := by
          rw [hC1']
          exact div26_add (by omega)
        have hm1 : ((t + 1) - 6) % 26 = 0 := by
          rw [hC1']
          exact mod26_add (by omega)
        rw [chainC_eq ht6', chainC_eq (Nat.le_succ_of_le ht6'), hd1, hm1, hdq, hmq, hC]
        simp only [↓reduceIte, Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.zero_sub,
          Nat.add_zero, show ((25 : Nat) - 13) = 12 by omega]
    · have hm13' : m < 13 := Nat.not_le.mp hm13
      have hC : chainStepC t = false := by
        simp only [chainStepC, decide_eq_false_iff_not]
        intro h
        cases h with
        | inl hlt => exact ht6 hlt
        | inr h13 =>
          rw [hmq] at h13
          exact hm13 h13
      have hd1 : ((t + 1) - 6) / 26 = q := by
        rw [hC1]
        exact div26_add (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hm13') (by omega))
      have hm1 : ((t + 1) - 6) % 26 = m + 1 := by
        rw [hC1]
        exact mod26_add (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hm13') (by omega))
      have e1 : (m + 1) - 13 = 0 :=
        Nat.sub_eq_zero_of_le (Nat.succ_le_of_lt hm13')
      have e2 : m - 13 = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_lt hm13')
      rw [chainC_eq ht6', chainC_eq (Nat.le_succ_of_le ht6'), hd1, hm1, hdq, hmq, hC]
      simp only [Bool.false_eq_true, ↓reduceIte, e1, e2, Nat.add_zero]

/-- One global step grows `chainB` exactly at `p_sessB` steps. -/
theorem chainB_succ (t : Nat) :
    chainB (t + 1) = chainB t + (if chainStepC t then 0 else 1) := by
  by_cases ht6 : t < 6
  · have hC : chainStepC t = true := by
      simp only [chainStepC, decide_eq_true_eq]
      exact Or.inl ht6
    rw [chainB_of_le6 (Nat.le_of_lt ht6), chainB_of_le6 (Nat.succ_le_of_lt ht6)]
    simp only [hC, ↓reduceIte, Nat.add_zero]
  · have ht6' : 6 ≤ t := Nat.not_lt.mp ht6
    obtain ⟨q, m, hm, hs, hdq, hmq⟩ := eq6_add26 ht6'
    have hC1 : (t + 1) - 6 = 26 * q + (m + 1) := by
      calc (t + 1) - 6 = (t - 6) + 1 := by
              rw [Nat.add_comm t 1, Nat.add_sub_assoc ht6' 1, Nat.add_comm 1 (t - 6)]
        _ = 26 * q + (m + 1) := by rw [hs, Nat.add_assoc]
    by_cases hm13 : 13 ≤ m
    · have hC : chainStepC t = true := by
        simp only [chainStepC, decide_eq_true_eq]
        exact Or.inr (by rw [hmq]; exact hm13)
      by_cases hm25 : m < 25
      · have hd1 : ((t + 1) - 6) / 26 = q := by
          rw [hC1]
          exact div26_add (Nat.add_lt_add_right hm25 1)
        have hm1 : ((t + 1) - 6) % 26 = m + 1 := by
          rw [hC1]
          exact mod26_add (Nat.add_lt_add_right hm25 1)
        have e1 : min 13 (m + 1) = 13 :=
          Nat.min_eq_left (Nat.le_trans hm13 (Nat.le_succ m))
        have e2 : min 13 m = 13 := Nat.min_eq_left hm13
        rw [chainB_eq ht6', chainB_eq (Nat.le_succ_of_le ht6'), hd1, hm1, hdq, hmq, hC]
        simp only [Bool.false_eq_true, ↓reduceIte, e1, e2, Nat.add_zero]
      · have hm25' : m = 25 := le_antisymm (Nat.le_of_lt_succ hm) (Nat.not_lt.mp hm25)
        subst hm25'
        have hC1' : (t + 1) - 6 = 26 * (q + 1) + 0 := by
          calc (t + 1) - 6 = (t - 6) + 1 := by
                  rw [Nat.add_comm t 1, Nat.add_sub_assoc ht6' 1, Nat.add_comm 1 (t - 6)]
            _ = 26 * q + 25 + 1 := by rw [hs]
            _ = 26 * (q + 1) + 0 := by
                  rw [Nat.mul_add, Nat.mul_one, Nat.add_zero]
        have hd1 : ((t + 1) - 6) / 26 = q + 1 := by
          rw [hC1']
          exact div26_add (by omega)
        have hm1 : ((t + 1) - 6) % 26 = 0 := by
          rw [hC1']
          exact mod26_add (by omega)
        have e1 : min 13 (0 : Nat) = 0 := Nat.min_eq_right (by omega)
        have e2 : min 13 (25 : Nat) = 13 := Nat.min_eq_left (by omega)
        rw [chainB_eq ht6', chainB_eq (Nat.le_succ_of_le ht6'), hd1, hm1, hdq, hmq, hC]
        simp only [↓reduceIte, e1, e2, Nat.mul_add, Nat.mul_one, Nat.add_zero,
          Nat.add_assoc]
    · have hm13' : m < 13 := Nat.not_le.mp hm13
      have hC : chainStepC t = false := by
        simp only [chainStepC, decide_eq_false_iff_not]
        intro h
        cases h with
        | inl hlt => exact ht6 hlt
        | inr h13 =>
          rw [hmq] at h13
          exact hm13 h13
      have hd1 : ((t + 1) - 6) / 26 = q := by
        rw [hC1]
        exact div26_add (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hm13') (by omega))
      have hm1 : ((t + 1) - 6) % 26 = m + 1 := by
        rw [hC1]
        exact mod26_add (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hm13') (by omega))
      have e1 : min 13 (m + 1) = m + 1 :=
        Nat.min_eq_right (Nat.succ_le_of_lt hm13')
      have e2 : min 13 m = m := Nat.min_eq_right (Nat.le_of_lt hm13')
      rw [chainB_eq ht6', chainB_eq (Nat.le_succ_of_le ht6'), hd1, hm1, hdq, hmq, hC]
      simp only [Bool.false_eq_true, ↓reduceIte, e1, e2]
      rw [← Nat.add_assoc]

/-- `chainC` does not decrease in one step. -/
theorem chainC_mono_step (t : Nat) : chainC t ≤ chainC (t + 1) := by
  rw [chainC_succ]
  by_cases h : chainStepC t = true
  · rw [if_pos h]
    exact Nat.le_add_right _ _
  · rw [if_neg h]
    exact Nat.le_add_right _ _

/-- `chainB` does not decrease in one step. -/
theorem chainB_mono_step (t : Nat) : chainB t ≤ chainB (t + 1) := by
  rw [chainB_succ]
  by_cases h : chainStepC t = true
  · rw [if_pos h]
    exact Nat.le_add_right _ _
  · rw [if_neg h]
    exact Nat.le_add_right _ _

/-- `chainC` is monotone. -/
theorem chainC_mono {a b : Nat} (h : a ≤ b) : chainC a ≤ chainC b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (chainC_mono_step _)

/-- `chainB` is monotone. -/
theorem chainB_mono {a b : Nat} (h : a ≤ b) : chainB a ≤ chainB b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (chainB_mono_step _)

/-- Causality: a taken `p_sessB` input at round `s` means the matching
    `p_sessC` send has already stepped. -/
theorem chainB_to_chainC {t s : Nat} (hB : 13 * s + 5 ≤ chainB t) :
    13 * s + 6 ≤ chainC t := by
  by_cases ht6 : t ≤ 6
  · rw [chainB_of_le6 ht6] at hB
    have h5 : 5 ≤ 0 := le_trans (Nat.le_add_left 5 (13 * s)) hB
    exact (Nat.not_succ_le_zero 4 h5).elim
  · have ht6' : 6 ≤ t := Nat.le_of_lt (Nat.not_le.mp ht6)
    obtain ⟨q, m, hm, hs, hdq, hmq⟩ := eq6_add26 ht6'
    rw [chainB_eq ht6', hdq, hmq] at hB
    have hq : s ≤ q := by
      by_contra hcon
      have hqs : q + 1 ≤ s := Nat.succ_le_of_lt (Nat.not_le.mp hcon)
      have h1 : 13 * q + 13 ≤ 13 * s := by
        have h := Nat.mul_le_mul_left 13 hqs
        rwa [Nat.mul_add, Nat.mul_one] at h
      have h2 : 13 * q + min 13 m ≤ 13 * q + 13 :=
        Nat.add_le_add_left (Nat.min_le_left 13 m) _
      have h4 : 5 ≤ 0 := by
        have h3 : 13 * s + 5 ≤ 13 * s + 0 := by
          rw [Nat.add_zero]
          exact le_trans hB (le_trans h2 h1)
        exact Nat.add_le_add_iff_left.mp h3
      exact Nat.not_succ_le_zero 4 h4
    rw [chainC_eq ht6', hdq, hmq]
    calc 13 * s + 6 ≤ 6 + 13 * s := by
          rw [Nat.add_comm 6 (13 * s)]
      _ ≤ 6 + 13 * q := Nat.add_le_add_left (Nat.mul_le_mul_left 13 hq) _
      _ ≤ 6 + 13 * q + (m - 13) := Nat.le_add_right _ _

/-- Causality: a taken `p_sessC` input at round `r` means the matching
    `p_sessB` send has already stepped. -/
theorem chainC_to_chainB {t r : Nat} (hC : 11 + 13 * r ≤ chainC t) :
    12 + 13 * r ≤ chainB t := by
  by_cases ht6 : t ≤ 6
  · rw [chainC_of_le6 ht6] at hC
    have h11 : 11 ≤ 6 := le_trans (Nat.le_add_right 11 (13 * r)) (le_trans hC ht6)
    exact (Nat.lt_irrefl 11 (Nat.lt_of_le_of_lt h11 (by omega))).elim
  · have ht6' : 6 ≤ t := Nat.le_of_lt (Nat.not_le.mp ht6)
    obtain ⟨q, m, hm, hs, hdq, hmq⟩ := eq6_add26 ht6'
    rw [chainC_eq ht6', hdq, hmq] at hC
    have hq : r ≤ q := by
      by_contra hcon
      have hqr : q + 1 ≤ r := Nat.succ_le_of_lt (Nat.not_le.mp hcon)
      have h1 : 13 * q + 13 ≤ 13 * r := by
        have h := Nat.mul_le_mul_left 13 hqr
        rwa [Nat.mul_add, Nat.mul_one] at h
      have hm12 : m - 13 ≤ 12 :=
        Nat.sub_le_sub_right (Nat.le_of_lt_succ hm) 13
      have hlt1 : 13 * q + 12 < 13 * r := Nat.lt_of_succ_le h1
      have hle1 : 6 + 13 * q + (m - 13) ≤ 6 + 13 * q + 12 :=
        Nat.add_le_add_left hm12 _
      have hlt2 : 6 + 13 * q + 12 < 11 + 13 * r := by
        have e : 6 + 13 * q + 12 = (13 * q + 12) + 6 := by ac_rfl
        have e2 : 11 + 13 * r = 13 * r + 11 := Nat.add_comm 11 _
        rw [e, e2]
        exact Nat.lt_trans (Nat.add_lt_add_right hlt1 6)
          (Nat.add_lt_add_left (by omega) _)
      exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (le_trans hC hle1) hlt2)
    rw [chainB_eq ht6', hdq, hmq]
    by_cases hle : r + 1 ≤ q
    ·
      calc 12 + 13 * r ≤ 13 + 13 * r := Nat.add_le_add_right (by omega) _
        _ = 13 * (r + 1) := by
              rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
        _ ≤ 13 * q := Nat.mul_le_mul_left 13 hle
        _ ≤ 13 * q + min 13 m := Nat.le_add_right _ _
    · have h : q < r + 1 := Nat.not_le.mp hle
      have hqr : q = r := le_antisymm (Nat.le_of_lt_succ h) hq
      rw [hqr] at hC ⊢
      have hC2 : (6 + 13 * r) + 5 ≤ (6 + 13 * r) + (m - 13) := by
        have e : 11 + 13 * r = (6 + 13 * r) + 5 := by
          rw [Nat.add_assoc, Nat.add_comm (13 * r) 5, ← Nat.add_assoc]
        rwa [e] at hC
      have h5 : 5 ≤ m - 13 := Nat.add_le_add_iff_left.mp hC2
      have hm13 : 13 ≤ m := by
        by_contra hc
        have e2 : m - 13 = 0 :=
          Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.not_le.mp hc))
        rw [e2] at h5
        exact Nat.not_succ_le_zero 4 h5
      calc 12 + 13 * r ≤ 13 + 13 * r := Nat.add_le_add_right (by omega) _
        _ = 13 * r + min 13 m := by
              rw [Nat.min_eq_left hm13, Nat.add_comm]

/-- `chainC` over a full `26`-block pair. -/
theorem chainC_add26 {t : Nat} (ht : 6 ≤ t) : chainC (t + 26) = chainC t + 13 := by
  obtain ⟨q, m, hm, hs, hdq, hmq⟩ := eq6_add26 ht
  have hC1 : (t + 26) - 6 = 26 * (q + 1) + m := by
    calc (t + 26) - 6 = (t - 6) + 26 := by
            rw [Nat.add_comm t 26, Nat.add_sub_assoc ht 26, Nat.add_comm 26 (t - 6)]
      _ = 26 * q + m + 26 := by rw [hs]
      _ = 26 * (q + 1) + m := add26_form
  have hd1 : ((t + 26) - 6) / 26 = q + 1 := by
    rw [hC1]
    exact div26_add hm
  have hm1 : ((t + 26) - 6) % 26 = m := by
    rw [hC1]
    exact mod26_add hm
  rw [chainC_eq ht, chainC_eq (Nat.le_add_right_of_le ht), hd1, hm1, hdq, hmq]
  simp only [Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.add_comm (13 : Nat) (m - 13)]

/-- `chainB` over a full `26`-block pair. -/
theorem chainB_add26 {t : Nat} (ht : 6 ≤ t) : chainB (t + 26) = chainB t + 13 := by
  obtain ⟨q, m, hm, hs, hdq, hmq⟩ := eq6_add26 ht
  have hC1 : (t + 26) - 6 = 26 * (q + 1) + m := by
    calc (t + 26) - 6 = (t - 6) + 26 := by
            rw [Nat.add_comm t 26, Nat.add_sub_assoc ht 26, Nat.add_comm 26 (t - 6)]
      _ = 26 * q + m + 26 := by rw [hs]
      _ = 26 * (q + 1) + m := add26_form
  have hd1 : ((t + 26) - 6) / 26 = q + 1 := by
    rw [hC1]
    exact div26_add hm
  have hm1 : ((t + 26) - 6) % 26 = m := by
    rw [hC1]
    exact mod26_add hm
  rw [chainB_eq ht, chainB_eq (Nat.le_add_right_of_le ht), hd1, hm1, hdq, hmq]
  simp only [Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.add_comm (13 : Nat) (min 13 m)]

/-- `chainC` over `m` full `26`-block pairs. -/
theorem chainC_add26_mul : ∀ (m t : Nat), 6 ≤ t →
    chainC (t + 26 * m) = chainC t + 13 * m := by
  intro m
  induction m with
  | zero =>
    intro t _
    simp only [Nat.mul_zero, Nat.add_zero]
  | succ m ih =>
    intro t ht
    have e1 : t + 26 * (m + 1) = (t + 26 * m) + 26 := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
    rw [e1, chainC_add26 (Nat.le_add_right_of_le ht), ih t ht]
    rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc]

/-- `chainB` over `m` full `26`-block pairs. -/
theorem chainB_add26_mul : ∀ (m t : Nat), 6 ≤ t →
    chainB (t + 26 * m) = chainB t + 13 * m := by
  intro m
  induction m with
  | zero =>
    intro t _
    simp only [Nat.mul_zero, Nat.add_zero]
  | succ m ih =>
    intro t ht
    have e1 : t + 26 * (m + 1) = (t + 26 * m) + 26 := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
    rw [e1, chainB_add26 (Nat.le_add_right_of_le ht), ih t ht]
    rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc]

/-- The traces of the schedule at global time `t`. -/
def chainTrs (hwC hwB : S.SHw) (t k : Nat) : S.STrace :=
  if k = 0 then cPref hwC (chainC t) else if k = 1 then bPref hwB (chainB t) else []

/-- Deliveries from `p_sessC` by the time `p_sessB` has taken `nb` steps. -/
def chainDlvC (nb i : Nat) : Option Nat :=
  if i = 5 then (if 5 ≤ nb then some 4 else none)
  else if 17 ≤ i ∧ (i - 17) % 13 = 0 then (if i + 1 ≤ nb then some i else none)
  else none

/-- Deliveries from `p_sessB` by the time `p_sessC` has taken `nc` steps. -/
def chainDlvB (nc i : Nat) : Option Nat :=
  if i % 13 = 11 ∧ 11 ≤ i then (if i ≤ nc then some (i - 1) else none) else none

/-- The deliveries of the schedule at global time `t`. -/
def chainDlv (t k i : Nat) : Option Nat :=
  if k = 0 then chainDlvC (chainB t) i
  else if k = 1 then chainDlvB (chainC t) i else none

/-- Deliveries are preserved by one global step. -/
theorem chainDlv_mono_step {t k i j : Nat} (h : chainDlv t k i = some j) :
    chainDlv (t + 1) k i = some j := by
  by_cases hk0 : k = 0
  · subst hk0
    simp only [chainDlv] at h ⊢
    have hb' : chainB t ≤ chainB (t + 1) := chainB_mono_step t
    by_cases hi5 : i = 5
    · subst hi5
      by_cases hb : 5 ≤ chainB t
      · have hb2 : 5 ≤ chainB (t + 1) := le_trans hb hb'
        simp only [chainDlvC, hb, hb2, ↓reduceIte] at h ⊢
        injection h with hj
        exact congrArg some hj
      · simp only [chainDlvC, hb, ↓reduceIte] at h
        cases h
    · by_cases hcond : 17 ≤ i ∧ (i - 17) % 13 = 0
      · by_cases hb : i + 1 ≤ chainB t
        · have hb2 : i + 1 ≤ chainB (t + 1) := le_trans hb hb'
          simp only [chainDlvC, hi5, hcond, hb, hb2, ↓reduceIte] at h ⊢
          injection h with hj
          exact congrArg some hj
        · simp only [chainDlvC, hi5, hcond, hb, ↓reduceIte] at h
          cases h
      · simp only [chainDlvC, hi5, hcond, ↓reduceIte] at h
        cases h
  · by_cases hk1 : k = 1
    · subst hk1
      simp only [chainDlv, hk0, ↓reduceIte] at h ⊢
      have hc' : chainC t ≤ chainC (t + 1) := chainC_mono_step t
      by_cases hcond : i % 13 = 11 ∧ 11 ≤ i
      · by_cases hb : i ≤ chainC t
        · have hb2 : i ≤ chainC (t + 1) := le_trans hb hc'
          simp only [chainDlvB, hcond, hb, hb2, ↓reduceIte] at h ⊢
          injection h with hj
          exact congrArg some hj
        · simp only [chainDlvB, hcond, hb, ↓reduceIte] at h
          cases h
      · simp only [chainDlvB, hcond, ↓reduceIte] at h
        cases h
    · simp only [chainDlv, hk0, hk1, ↓reduceIte] at h
      cases h

end Gabbro.Core.Goal.M1.Session2
