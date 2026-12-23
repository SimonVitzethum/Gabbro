module

public import Core.Trusted.Proofs.Axiomatic.Extra.Simple
import Mathlib.Tactic.IntervalCases

/-
  How a witness of independence of one leg of B is put together: the nineteen guarantees but the broken one,
  and the legs beyond them but the broken one.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- Every leg but `k` holds once every guarantee but `k` and every further leg but `k` hold. -/
theorem bFull_of {x : Execution} {P : BParams} {k : Nat}
    (hc : ∀ j, j < guaranteeCount → j ≠ k → (GuaranteeList x (fun ch => ch) P.d P.budget P.recover P.outside true)[j]!)
    (he : ∀ j, j < 20 → j + 19 ≠ k → (bExtraList x P).getD j True) :
    ∀ j, j < bLegCount → j ≠ k → (bFullList x P).getD j True := by
  intro j hj hne
  have hj' : j < 39 := hj
  rcases Nat.lt_or_ge j 19 with h | h
  · have := hc j h hne
    interval_cases j <;> exact this
  · obtain ⟨m, rfl⟩ : ∃ m, j = m + 19 := ⟨j - 19, by omega⟩
    have := he m (by omega) hne
    have hm : m < 20 := by omega
    interval_cases m <;> exact this

end Gabbro.Core.Axiomatic
