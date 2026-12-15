module

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session2

/-!
  Division and remainder by `26` and the index forms of the block schedule
  (assignment K3-W5 r4, NV:161), proved from the div/mod bounds.
-/

/-- The quotient of `26 * q + j` by `26` for `j < 26`. -/
theorem div26_add {q j : Nat} (hj : j < 26) : (26 * q + j) / 26 = q := by
  refine Nat.div_eq_of_lt_le ?_ ?_
  · rw [Nat.mul_comm q 26]
    exact Nat.le_add_right _ _
  · rw [Nat.add_mul, Nat.mul_comm q 26, Nat.one_mul]
    exact Nat.add_lt_add_left hj _

/-- The remainder of `26 * q + j` by `26` for `j < 26`. -/
theorem mod26_add {q j : Nat} (hj : j < 26) : (26 * q + j) % 26 = j := by
  rw [Nat.add_comm (26 * q) j, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

/-- The `p_sessC` loop output index in the `17 + 13 * r` form. -/
theorem form17 {r : Nat} : 6 + 13 * r + 11 = 17 + 13 * r := by
  rw [Nat.add_assoc, Nat.add_comm (13 * r) 11, ← Nat.add_assoc]

/-- The `p_sessC` loop input index in the `10 + 13 * r` form. -/
theorem form10 {r : Nat} : 6 + 13 * r + 4 = 10 + 13 * r := by
  rw [Nat.add_assoc, Nat.add_comm (13 * r) 4, ← Nat.add_assoc]

/-- The `p_sessB` second-round input index in the `17 + 13 * r` form. -/
theorem form17B {r : Nat} : 13 * (r + 1) + 4 = 17 + 13 * r := by
  rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.add_comm (13 * r) (13 + 4)]

/-- Adding a numeral on the left of a `13 * r` term, reassociated. -/
theorem add13_swap {r n m : Nat} : n + 13 * r + m = (n + m) + 13 * r := by
  rw [Nat.add_assoc, Nat.add_comm (13 * r) m, ← Nat.add_assoc]

/-- Writing a round index past a full `26`-block pair. -/
theorem add26_form {q j : Nat} : 26 * q + j + 26 = 26 * (q + 1) + j := by
  rw [Nat.add_assoc, Nat.mul_add, Nat.mul_one, Nat.add_comm j 26, ← Nat.add_assoc]

/-- The minimum `13` term count split at a block boundary. -/
theorem min13_split {m : Nat} : min 13 m + (m - 13) = m := by
  by_cases h : m ≤ 13
  · rw [Nat.min_eq_right h, Nat.sub_eq_zero_of_le h, Nat.add_zero]
  · have h' : 13 < m := Nat.not_le.mp h
    rw [Nat.min_eq_left (Nat.le_of_lt h'), Nat.add_sub_cancel' (Nat.le_of_lt h')]

/-- A number past six by its `26`-block quotient and remainder. -/
theorem eq6_add26 {t : Nat} (ht : 6 ≤ t) :
    ∃ q m, m < 26 ∧ t - 6 = 26 * q + m ∧ (t - 6) / 26 = q ∧ (t - 6) % 26 = m :=
  ⟨(t - 6) / 26, (t - 6) % 26, Nat.mod_lt _ (by omega),
    (Nat.div_add_mod (t - 6) 26).symm, rfl, rfl⟩

/-- A `p_sessB` index past a send, in quotient form. -/
theorem eq17_add13 {i : Nat} (h17 : 17 ≤ i) (hm : (i - 17) % 13 = 0) :
    ∃ rr, i = 17 + 13 * rr :=
  ⟨(i - 17) / 13, by
    calc i = (i - 17) + 17 := (Nat.sub_add_cancel h17).symm
      _ = (13 * ((i - 17) / 13) + (i - 17) % 13) + 17 := by rw [Nat.div_add_mod]
      _ = 17 + 13 * ((i - 17) / 13) := by
            rw [hm, Nat.add_zero, Nat.add_comm]⟩

end Gabbro.Core.Goal.M1.Session2
