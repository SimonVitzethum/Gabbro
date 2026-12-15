module

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session2

/-- The quotient of `13 * r + j` by `13` for `j < 13`, by the div bounds. -/
theorem div13_add {r j : Nat} (hj : j < 13) : (13 * r + j) / 13 = r := by
  refine Nat.div_eq_of_lt_le ?_ ?_
  · rw [Nat.mul_comm r 13]
    exact Nat.le_add_right _ _
  · rw [Nat.add_mul, Nat.mul_comm r 13, Nat.one_mul]
    exact Nat.add_lt_add_left hj _

/-- The remainder of `13 * r + j` by `13` for `j < 13`. -/
theorem mod13_add {r j : Nat} (hj : j < 13) : (13 * r + j) % 13 = j := by
  rw [Nat.add_comm (13 * r) j, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

/-- Cancelling the initial six steps from a segment index. -/
theorem sub6_add {r j : Nat} : 6 + 13 * r + j - 6 = 13 * r + j := by
  rw [Nat.add_assoc, Nat.add_sub_cancel_left]

/-- The quotient of a `p_sessC` segment index by `13`. -/
theorem div13_sub6 {r j : Nat} (hj : j < 13) : (6 + 13 * r + j - 6) / 13 = r := by
  rw [sub6_add]
  exact div13_add hj

/-- The remainder of a `p_sessC` segment index by `13`. -/
theorem mod13_sub6 {r j : Nat} (hj : j < 13) : (6 + 13 * r + j - 6) % 13 = j := by
  rw [sub6_add]
  exact mod13_add hj

/-- Cancelling the initial six steps from a successor segment index. -/
theorem sub6_add1 {r j : Nat} : 6 + 13 * r + j + 1 - 6 = 13 * r + (j + 1) := by
  simp only [Nat.add_assoc, Nat.add_sub_cancel_left]

/-- The quotient of a successor `p_sessC` segment index by `13`. -/
theorem div13_sub6_add1 {r j : Nat} (hj : j < 12) :
    (6 + 13 * r + j + 1 - 6) / 13 = r := by
  rw [sub6_add1]
  exact div13_add (Nat.add_lt_add_right hj 1)

/-- The remainder of a successor `p_sessC` segment index by `13`. -/
theorem mod13_sub6_add1 {r j : Nat} (hj : j < 12) :
    (6 + 13 * r + j + 1 - 6) % 13 = j + 1 := by
  rw [sub6_add1]
  exact mod13_add (Nat.add_lt_add_right hj 1)

/-- The quotient of a successor `p_sessB` segment index by `13`. -/
theorem div13_add1 {r j : Nat} (hj : j < 12) : (13 * r + j + 1) / 13 = r :=
  div13_add (Nat.add_lt_add_right hj 1)

/-- The remainder of a successor `p_sessB` segment index by `13`. -/
theorem mod13_add1 {r j : Nat} (hj : j < 12) : (13 * r + j + 1) % 13 = j + 1 :=
  mod13_add (Nat.add_lt_add_right hj 1)

/-- Cancelling the initial six steps from the index after a full round. -/
theorem sub6_add13 {r : Nat} : 6 + 13 * r + 12 + 1 - 6 = 13 * r + 13 :=
  sub6_add1 (r := r) (j := 12)

/-- The quotient at the round boundary of `p_sessC`'s infinite trace. -/
theorem div13_sub6_12 {r : Nat} : (6 + 13 * r + 12 + 1 - 6) / 13 = r + 1 := by
  rw [sub6_add13]
  refine Nat.div_eq_of_lt_le ?_ ?_
  · rw [Nat.add_mul, Nat.mul_comm r 13, Nat.one_mul]
    exact Nat.le_refl _
  · have heq : (r + 1 + 1) * 13 = 13 * r + 26 := by
      simp only [Nat.add_mul, Nat.one_mul, Nat.mul_comm r 13, Nat.add_assoc]
    rw [heq]
    exact Nat.add_lt_add_left (by omega) _

/-- The remainder at the round boundary of `p_sessC`'s infinite trace. -/
theorem mod13_sub6_12 {r : Nat} : (6 + 13 * r + 12 + 1 - 6) % 13 = 0 := by
  rw [sub6_add13, Nat.add_comm (13 * r) 13, Nat.add_mul_mod_self_left, Nat.mod_self]

/-- The quotient at the round boundary of `p_sessB`'s infinite trace. -/
theorem div13_12 {r : Nat} : (13 * r + 12 + 1) / 13 = r + 1 := by
  have h13 : 13 * r + 12 + 1 = 13 * r + 13 := rfl
  rw [h13]
  refine Nat.div_eq_of_lt_le ?_ ?_
  · rw [Nat.add_mul, Nat.mul_comm r 13, Nat.one_mul]
    exact Nat.le_refl _
  · have heq : (r + 1 + 1) * 13 = 13 * r + 26 := by
      simp only [Nat.add_mul, Nat.one_mul, Nat.mul_comm r 13, Nat.add_assoc]
    rw [heq]
    exact Nat.add_lt_add_left (by omega) _

/-- The remainder at the round boundary of `p_sessB`'s infinite trace. -/
theorem mod13_12 {r : Nat} : (13 * r + 12 + 1) % 13 = 0 := by
  have h13 : 13 * r + 12 + 1 = 13 * r + 13 := rfl
  rw [h13, Nat.add_comm (13 * r) 13, Nat.add_mul_mod_self_left, Nat.mod_self]

/-- A segment index of `p_sessC`'s infinite trace is not below the initial six. -/
theorem not_lt6_add {r j : Nat} : ¬ (6 + 13 * r + j < 6) :=
  Nat.not_lt_of_ge (Nat.le_trans (Nat.le_add_right 6 (13 * r)) (Nat.le_add_right _ _))

/-- A successor segment index of `p_sessC`'s infinite trace is not below six. -/
theorem not_lt6_add1 {r j : Nat} : ¬ (6 + 13 * r + j + 1 < 6) :=
  Nat.not_lt_of_ge (Nat.le_trans (Nat.le_add_right 6 (13 * r))
    (Nat.le_trans (Nat.le_add_right _ j) (Nat.le_add_right _ _)))

/-- Writing an index past the initial six by its segment quotient and remainder. -/
theorem eq6_add_div_mod {i : Nat} (hi : 6 ≤ i) :
    i = 6 + 13 * ((i - 6) / 13) + (i - 6) % 13 := by
  calc i = (i - 6) + 6 := (Nat.sub_add_cancel hi).symm
    _ = (13 * ((i - 6) / 13) + (i - 6) % 13) + 6 := by rw [Nat.div_add_mod]
    _ = 6 + 13 * ((i - 6) / 13) + (i - 6) % 13 := by
          rw [Nat.add_comm (13 * ((i - 6) / 13) + (i - 6) % 13) 6, Nat.add_assoc]

end Gabbro.Core.Goal.M1.Session2
