module

public import Core.Trusted.Axiomatic.Thread.Base
public import Core.Trusted.Proofs.Memory.Order.Forward

/- The line the writes of parts of a word form. -/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- Where every access covers whole words and goes into none, there are no parts to keep in line. -/
theorem partsInLine_whole {x : Execution}
    (h : ∀ j h e a d, x.event j = some (.access h e a d) → e.part = {} ∧ e.base = none) : x.PartsInLine := by
  have hm : ∀ {l w u}, ¬ x.MadeInto l w u := by
    intro l w u hu
    cases hu with
    | here k _ _ hb | next _ k _ _ hb => rw [(h _ _ _ _ _ k).2] at hb; cases hb
  exact ⟨fun j hh e a d hj _ hp => absurd (h j hh e a d hj).1 hp,
    fun i _ h₁ e₁ a₁ d₁ _ _ _ _ hi _ _ _ hp _ _ _ => absurd (h i h₁ e₁ a₁ d₁ hi).1 hp,
    fun _ _ _ _ _ _ _ _ _ hu _ => (hm hu).elim⟩

end Gabbro.Core.Axiomatic
