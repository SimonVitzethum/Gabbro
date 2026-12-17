module
@[expose] public section
namespace Gabbro.Core.Goal.M1
theorem test_omega_disj {a b : Nat} (h : a = b + 96) : a = b + 7 ∨ a = b + 96 ∨ a = b + 130 := by
  omega
end Gabbro.Core.Goal.M1
