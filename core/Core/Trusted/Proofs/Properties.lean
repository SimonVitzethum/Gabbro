module

public import Core.Trusted.Properties
public import Core.Trusted.Properties2

@[expose] public section

namespace Gabbro.Core.Ref

/-- A run with no wrap step at all is cryptographically hygienic when every step satisfies
    `cryptoHygienicAt`: the wrap conjuncts hold vacuously. -/
theorem CryptoHygienic.mk_of_allSteps {init : State} {steps : Run}
    (ha : AllSteps init steps cryptoHygienicAt)
    (h : ∀ (i : Nat) (c : Ctx) (key : Cap) (dest : Loc), steps[i]? ≠ some (Step.wrap c key dest)) :
    CryptoHygienic init steps := by
  refine ⟨ha, ?_, ?_, ?_⟩
  · intro i j _ _ _ _ _ ev _ _ hi
    exact absurd hi (h i _ _ _)
  · intro i j _ _ _ _ a b _ _ hi
    exact absurd hi (h i _ _ _)
  · intro i j _ _ _ _ via hi
    exact absurd hi (h i _ _ _)

end Gabbro.Core.Ref
