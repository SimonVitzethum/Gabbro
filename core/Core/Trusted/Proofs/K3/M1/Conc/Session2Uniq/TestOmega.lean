module

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session2

/-- Probe: linear omega have. -/
theorem test_linear {r j : Nat} : ¬ (6 + 13 * r + j + 1 < 6) := by omega

/-- Probe: div omega have. -/
theorem test_div {r j : Nat} (hj : j < 13) : (6 + 13 * r + j - 6) / 13 = r := by omega

/-- Probe: div by lemma, bounds by omega. -/
theorem test_div_lemma {r j : Nat} (hj : j < 13) : (6 + 13 * r + j - 6) / 13 = r := by
  apply Nat.div_eq_of_lt_le <;> omega

/-- Probe: mod by lemma, bound by omega. -/
theorem test_mod_lemma {r j : Nat} (hj : j < 13) : (6 + 13 * r + j - 6) % 13 = j := by
  have h1 : 6 + 13 * r + j - 6 = j + r * 13 := by omega
  rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

end Gabbro.Core.Goal.M1.Session2
