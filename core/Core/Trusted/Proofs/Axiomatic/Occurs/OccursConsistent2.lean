module

public import Core.Trusted.Proofs.Axiomatic.Occurs.OccursConsistent
import Mathlib.Tactic.IntervalCases
public import Core.Trusted.Proofs.Axiomatic.Extra.Defs

/- Consistency of an execution is its guarantee list, entry by entry, split out of
   `OccursConsistent` for size. -/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- Consistency holds exactly when every entry of the guarantee list holds. -/
theorem consistent_iff_list (x : Execution) (d : Nat) (budget : Nat → Option Nat) (recover : (Nat → Nat) → Bool)
    (outside : Gabbro.Core.Ref.Ctx → Bool) :
    Consistent x (fun ch => ch) d budget recover outside true ↔ ∀ j, j < guaranteeCount → (GuaranteeList x (fun ch => ch) d budget recover outside true)[j]! := by
  constructor
  · intro h j hj
    have hj' : j < 19 := hj
    interval_cases j
    · exact h.wellFormed
    · exact h.spatial
    · exact h.temporal
    · exact h.disjoint
    · exact h.raceFree
    · exact h.current
    · exact h.noLeak
    · exact h.confined
    · exact h.lockDiscipline
    · exact h.askProvenance
    · exact h.constTime
    · exact h.noDownFlow
    · exact h.cryptoHygiene
    · exact h.erasure
    · exact h.budgetsMet
    · exact h.required
    · exact h.crashConsistent
    · exact h.lockExclusive
    · exact h.readsFrom
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact h 0 (by decide)
    · exact h 1 (by decide)
    · exact h 2 (by decide)
    · exact h 3 (by decide)
    · exact h 4 (by decide)
    · exact h 5 (by decide)
    · exact h 6 (by decide)
    · exact h 7 (by decide)
    · exact h 8 (by decide)
    · exact h 9 (by decide)
    · exact h 10 (by decide)
    · exact h 11 (by decide)
    · exact h 12 (by decide)
    · exact h 13 (by decide)
    · exact h 14 (by decide)
    · exact h 15 (by decide)
    · exact h 16 (by decide)
    · exact h 17 (by decide)
    · exact h 18 (by decide)

end Gabbro.Core.Axiomatic
