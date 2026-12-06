module

public import Core.Trusted.Proofs.Axiomatic.Extra.Simple
import Mathlib.Tactic.IntervalCases

/-
  How a witness of independence of one leg of B is put together: the twenty guarantees but the broken one,
  and the legs beyond them but the broken one.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- Every leg but `k` holds once every guarantee but `k` and every further leg but `k` hold. -/
theorem bFull_of {x : Execution} {P : BParams} {k : Nat}
    (hc : ∀ j, j < guaranteeCount → j ≠ k → (GuaranteeList x P.d P.budget P.recover P.outside)[j]!)
    (he : ∀ j, j < 16 → j + 20 ≠ k → (bExtraList x P).getD j True) :
    ∀ j, j < bLegCount → j ≠ k → (bFullList x P).getD j True := by
  intro j hj hne
  have hj' : j < 36 := hj
  rcases Nat.lt_or_ge j 20 with h | h
  · have := hc j h hne
    interval_cases j <;> exact this
  · obtain ⟨m, rfl⟩ : ∃ m, j = m + 20 := ⟨j - 20, by omega⟩
    have := he m (by omega) hne
    have hm : m < 16 := by omega
    interval_cases m <;> exact this

end Gabbro.Core.Axiomatic
