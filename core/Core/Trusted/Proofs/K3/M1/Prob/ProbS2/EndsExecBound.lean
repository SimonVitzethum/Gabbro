module

@[expose] public section

namespace Gabbro.Core.Goal.M1

/-- One executed step increases the off-loop step bound by at most the growth of
    `2 * rip + 4 + 1` when `rip` itself increases by one. -/
theorem ends_steps_succ {sold r : Nat} (h : sold ≤ 2 * r + 4 + 1) :
    sold + 1 ≤ 2 * (r + 1) + 4 + 1 := by
  have h1 : sold + 1 ≤ (2 * r + 4 + 1) + 1 := Nat.add_le_add_right h 1
  have h2 : (2 * r + 4 + 1) + 1 ≤ 2 * (r + 1) + 4 + 1 := by
    show (2 * r + 4 + 1) + 1 ≤ (2 * r + 2) + 4 + 1
    rw [Nat.add_right_comm (2 * r) 2 4]
    exact Nat.add_le_add_right (Nat.le_succ_of_le (Nat.le_refl _)) 1
  exact Nat.le_trans h1 h2

end Gabbro.Core.Goal.M1
