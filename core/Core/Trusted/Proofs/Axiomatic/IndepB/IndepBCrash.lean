module

public import Core.Trusted.Proofs.Axiomatic.Occurs.OccursEvery
public import Core.Trusted.Proofs.Axiomatic.Occurs.OccursWellFormed
import Mathlib.Tactic.IntervalCases
public import Core.Trusted.Proofs.Axiomatic.Extra.Defs

/-
  Crash consistency is independent of the other guarantees of B. The witness is the run in which every kind of
  event occurs: it satisfies every guarantee, and its crash comes first, so the durable contents it may fall
  back to are all zero. Under a recovery invariant that admits no contents at all, that crash breaks crash
  consistency, and no other guarantee reads the recovery invariant.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

/-- At the first crash every word may hold zero: no update happens before it. -/
theorem occurs_durableImage : occursX.DurableImage 0 (fun _ => 0) true :=
  fun _ => Or.inr ⟨rfl, fun u _ hb _ => absurd (occursHbForward u 0 hb) (Nat.not_lt_zero u)⟩

/-- Crash consistency is independent: the witness run under a recovery invariant that admits nothing
    satisfies every other guarantee and breaks crash consistency. -/
theorem crashConsistent_independent_core :
    (∀ j, j < guaranteeCount → j ≠ 16 → (GuaranteeList occursX (fun ch => ch) (some 0) (fun _ => none) (fun _ => false) (fun _ => false) true)[j]!) ∧
    ¬ (GuaranteeList occursX (fun ch => ch) (some 0) (fun _ => none) (fun _ => false) (fun _ => false) true)[16]! := by
  refine ⟨?_, ?_⟩
  · intro j hj hne
    have h := occursConsistent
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
    · exact (hne rfl).elim
    · exact h.lockExclusive
    · exact h.readsFrom
  · intro hc
    change CrashConsistent occursX (fun _ => false) true at hc
    exact Bool.false_ne_true (hc 0 (Or.inl occursAtCrash) _ occurs_durableImage)

theorem crashConsistent_independent : ∃ x d budget recover outside,
    (∀ j, j < guaranteeCount → j ≠ 16 → (GuaranteeList x (fun ch => ch) d budget recover outside true)[j]!) ∧
    ¬ (GuaranteeList x (fun ch => ch) d budget recover outside true)[16]! :=
  ⟨occursX, some 0, fun _ => none, fun _ => false, fun _ => false, crashConsistent_independent_core⟩

end Gabbro.Core.Axiomatic
