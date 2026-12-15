module

public import Core.Trusted.Proofs.K3.M1.Conc.Session2.ChainIoS
public import Core.Trusted.Proofs.K3.M1.Conc.Session2Uniq.ChainSysS

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session2

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The rank of the block schedule on S (assignment K3-W5 r4, NV:161): the
  global step time of each program step. It is strictly monotone in each
  program and every delivered send precedes its receipt.
-/

/-- The numeral merge `19 + 26 * r + 11 = 26 * r + 30`. -/
theorem form26r30 {r : Nat} : 19 + 26 * r + 11 = 26 * r + 30 := by
  rw [Nat.add_assoc, Nat.add_comm (26 * r) 11, ← Nat.add_assoc,
    Nat.add_comm (19 + 11) (26 * r)]

/-- The numeral merge `6 + 26 * (r + 1) + 4 = 26 * r + 36`. -/
theorem form26r36 {r : Nat} : 6 + 26 * (r + 1) + 4 = 26 * r + 36 := by
  rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.add_comm (26 * r) (26 + 4),
    ← Nat.add_assoc, Nat.add_comm (6 + (26 + 4)) (26 * r)]

/-- The numeral merge `6 + 26 * r + 11 = 26 * r + 17`. -/
theorem form26r17 {r : Nat} : 6 + 26 * r + 11 = 26 * r + 17 := by
  rw [Nat.add_assoc, Nat.add_comm (26 * r) 11, ← Nat.add_assoc,
    Nat.add_comm (6 + 11) (26 * r)]

/-- The numeral merge `19 + 26 * r + 4 = 26 * r + 23`. -/
theorem form26r23 {r : Nat} : 19 + 26 * r + 4 = 26 * r + 23 := by
  rw [Nat.add_assoc, Nat.add_comm (26 * r) 4, ← Nat.add_assoc,
    Nat.add_comm (19 + 4) (26 * r)]

/-- The global step time of a step of the schedule. -/
def chainRank (k i : Nat) : Nat :=
  if k = 0 then (if i < 6 then i else 19 + 26 * ((i - 6) / 13) + (i - 6) % 13)
  else if k = 1 then 6 + 26 * (i / 13) + i % 13
  else i

/-- The rank of an initial `p_sessC` step is its index. -/
theorem chainRankC_init {i : Nat} (h : i < 6) : chainRank 0 i = i := by
  simp only [chainRank, ↓reduceIte, h]

/-- The rank of a `p_sessC` loop step. -/
theorem chainRankC_seg {r u : Nat} (hu : u < 13) :
    chainRank 0 (6 + 13 * r + u) = 19 + 26 * r + u := by
  simp only [chainRank, ↓reduceIte, not_lt6_add, sub6_add, div13_add hu, mod13_add hu]

/-- The rank of a `p_sessB` loop step. -/
theorem chainRankB_form {r u : Nat} (hu : u < 13) :
    chainRank 1 (13 * r + u) = 6 + 26 * r + u := by
  simp only [chainRank, show ¬ ((1 : Nat) = 0) by omega, ↓reduceIte,
    div13_add hu, mod13_add hu]

/-- The rank of `p_sessC`'s initial send precedes `p_sessB`'s first receipt. -/
theorem chainRankC5_lt : chainRank 0 5 < chainRank 1 4 := by
  rw [chainRankC_init (i := 5) (by omega), chainRankB_form (r := 0) (u := 4) (by omega)]
  omega

/-- The rank of a `p_sessC` loop send precedes the matching `p_sessB` receipt. -/
theorem chainRankC11_lt {r : Nat} :
    chainRank 0 (6 + 13 * r + 11) < chainRank 1 (13 * (r + 1) + 4) := by
  rw [chainRankC_seg (r := r) (u := 11) (by omega),
    chainRankB_form (r := r + 1) (u := 4) (by omega), form26r30, form26r36]
  exact Nat.add_lt_add_right (show (30 : Nat) < 36 by decide) _

/-- The rank of a `p_sessB` send precedes the matching `p_sessC` receipt. -/
theorem chainRankB11_lt {r : Nat} :
    chainRank 1 (13 * r + 11) < chainRank 0 (6 + 13 * r + 4) := by
  rw [chainRankB_form (r := r) (u := 11) (by omega),
    chainRankC_seg (r := r) (u := 4) (by omega), form26r17, form26r23]
  exact Nat.add_lt_add_right (show (17 : Nat) < 23 by decide) _

/-- The rank of `p_sessC` is strictly monotone. -/
theorem chainRankC_mono {i j : Nat} (h : i < j) : chainRank 0 i < chainRank 0 j := by
  by_cases hi6 : i < 6
  · by_cases hj6 : j < 6
    · rw [chainRankC_init hi6, chainRankC_init hj6]
      exact h
    · have hj6' : 6 ≤ j := Nat.not_lt.mp hj6
      obtain ⟨b, v, hv, rfl⟩ : ∃ b v, v < 13 ∧ j = 6 + 13 * b + v :=
        ⟨(j - 6) / 13, (j - 6) % 13, Nat.mod_lt _ (by omega), eq6_add_div_mod hj6'⟩
      rw [chainRankC_init hi6, chainRankC_seg hv]
      exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hi6 (by omega))
        (le_trans (Nat.le_add_right 19 _) (Nat.le_add_right _ _))
  · have hi6' : 6 ≤ i := Nat.not_lt.mp hi6
    have hj6' : 6 ≤ j := le_trans hi6' (Nat.le_of_lt h)
    obtain ⟨a, u, hu, rfl⟩ : ∃ a u, u < 13 ∧ i = 6 + 13 * a + u :=
      ⟨(i - 6) / 13, (i - 6) % 13, Nat.mod_lt _ (by omega), eq6_add_div_mod hi6'⟩
    obtain ⟨b, v, hv, rfl⟩ : ∃ b v, v < 13 ∧ j = 6 + 13 * b + v :=
      ⟨(j - 6) / 13, (j - 6) % 13, Nat.mod_lt _ (by omega), eq6_add_div_mod hj6'⟩
    rw [chainRankC_seg hu, chainRankC_seg hv]
    have hab : a < b ∨ (a = b ∧ u < v) := by
      by_cases hab : a < b
      · exact Or.inl hab
      · have hbale : b ≤ a := Nat.not_lt.mp hab
        by_cases heq : a = b
        · refine Or.inr ⟨heq, ?_⟩
          subst heq
          exact Nat.add_lt_add_iff_left.mp h
        · exfalso
          have hba : b < a := by
            by_contra hc
            exact heq (le_antisymm hbale (Nat.not_lt.mp hc)).symm
          have h1 : 13 * b + 13 ≤ 13 * a := by
            have hh := Nat.mul_le_mul_left 13 (Nat.succ_le_of_lt hba)
            rwa [Nat.mul_succ] at hh
          have hle1 : 6 + 13 * b + v ≤ 6 + 13 * b + 12 :=
            Nat.add_le_add_left (Nat.le_of_lt_succ hv) _
          have hlt1 : 6 + 13 * b + 12 < 6 + 13 * a := by
            have step1 : 13 * b + 12 < 13 * b + 13 :=
              Nat.add_lt_add_left (show (12 : Nat) < 13 by decide) _
            have step3 : (13 * b + 12) + 6 < 13 * a + 6 :=
              Nat.lt_of_lt_of_le (Nat.add_lt_add_right step1 6)
                (Nat.add_le_add_right h1 6)
            rwa [show 6 + 13 * b + 12 = (13 * b + 12) + 6 from by ac_rfl,
              show 6 + 13 * a = 13 * a + 6 from Nat.add_comm 6 _]
          exact Nat.lt_irrefl _
            (Nat.lt_trans (Nat.lt_of_le_of_lt hle1 hlt1)
              (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h))
    rcases hab with hab | ⟨rfl, huv⟩
    · calc 19 + 26 * a + u ≤ 19 + 26 * a + 12 :=
            Nat.add_le_add_left (Nat.le_of_lt_succ hu) _
        _ < 19 + 26 * a + 26 := Nat.add_lt_add_right (show (12 : Nat) < 26 by decide) _
        _ = 19 + 26 * (a + 1) := by
              rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
        _ ≤ 19 + 26 * b :=
            Nat.add_le_add_left (Nat.mul_le_mul_left 26 (Nat.succ_le_of_lt hab)) _
        _ ≤ 19 + 26 * b + v := Nat.le_add_right _ _
    · exact Nat.add_lt_add_left huv _

/-- The rank of `p_sessB` is strictly monotone. -/
theorem chainRankB_mono {i j : Nat} (h : i < j) : chainRank 1 i < chainRank 1 j := by
  obtain ⟨a, u, hu, rfl⟩ : ∃ a u, u < 13 ∧ i = 13 * a + u :=
    ⟨i / 13, i % 13, Nat.mod_lt _ (by omega), (Nat.div_add_mod i 13).symm⟩
  obtain ⟨b, v, hv, rfl⟩ : ∃ b v, v < 13 ∧ j = 13 * b + v :=
    ⟨j / 13, j % 13, Nat.mod_lt _ (by omega), (Nat.div_add_mod j 13).symm⟩
  rw [chainRankB_form hu, chainRankB_form hv]
  have hab : a < b ∨ (a = b ∧ u < v) := by
    by_cases hab : a < b
    · exact Or.inl hab
    · have hbale : b ≤ a := Nat.not_lt.mp hab
      by_cases heq : a = b
      · refine Or.inr ⟨heq, ?_⟩
        subst heq
        exact Nat.add_lt_add_iff_left.mp h
      · exfalso
        have hba : b < a := by
          by_contra hc
          exact heq (le_antisymm hbale (Nat.not_lt.mp hc)).symm
        have h1 : 13 * b + 13 ≤ 13 * a := by
          have hh := Nat.mul_le_mul_left 13 (Nat.succ_le_of_lt hba)
          rwa [Nat.mul_succ] at hh
        have hle1 : 13 * b + v ≤ 13 * b + 12 :=
          Nat.add_le_add_left (Nat.le_of_lt_succ hv) _
        have hlt1 : 13 * b + 12 < 13 * a := Nat.lt_of_succ_le h1
        exact Nat.lt_irrefl _
          (Nat.lt_trans (Nat.lt_of_le_of_lt hle1 hlt1)
            (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h))
  rcases hab with hab | ⟨rfl, huv⟩
  · calc 6 + 26 * a + u ≤ 6 + 26 * a + 12 :=
          Nat.add_le_add_left (Nat.le_of_lt_succ hu) _
      _ < 6 + 26 * a + 26 := Nat.add_lt_add_right (show (12 : Nat) < 26 by decide) _
      _ = 6 + 26 * (a + 1) := by
            rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
      _ ≤ 6 + 26 * b :=
          Nat.add_le_add_left (Nat.mul_le_mul_left 26 (Nat.succ_le_of_lt hab)) _
      _ ≤ 6 + 26 * b + v := Nat.le_add_right _ _
  · exact Nat.add_lt_add_left huv _

end Gabbro.Core.Goal.M1.Session2
