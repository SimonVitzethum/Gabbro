module

public import Core.Trusted.Axiomatic.Flow
public import Core.Trusted.Axiomatic.Behaviour

@[expose] public section

namespace Gabbro.Core.Axiomatic
open Gabbro.Core.Ref

/-- An execution with no wrap step at all satisfies the wrap-read conjuncts of `CryptoHygiene`. -/
theorem CryptoHygiene.wrapClauses_of_noWrap {x : Execution}
    (h : ∀ i c key dest, x.event i ≠ some (.wrap c key dest)) :
    (∀ i c key dest j h' e a d, x.event i = some (.wrap c key dest) → x.event j = some (.access h' e a d) →
      Hb x i j → e.loc = dest → e.kind ≠ .write →
      ∃ k h' e' a' d', x.event k = some (.access h' e' a' d') ∧ e'.kind.writes = true ∧ e'.loc = dest ∧
        i < k ∧ k < j) ∧
    (∀ i c key dest j c' a b dur fa fb, x.event i = some (.wrap c key dest) →
      x.event j = some (.ctEq c' a b dur fa fb) → Hb x i j →
      ((a.base = dest ∧ b.base ≠ dest) ∨ (b.base = dest ∧ a.base ≠ dest)) →
      ∃ k h' e' a' d', x.event k = some (.access h' e' a' d') ∧ e'.kind.writes = true ∧ e'.loc = dest ∧
        i < k ∧ k < j) ∧
    (∀ i c key dest j c' hh, x.event i = some (.wrap c key dest) → x.event j = some (.persist c' hh) →
      Hb x i j → hh.base = dest →
      ∃ k h' e' a' d', x.event k = some (.access h' e' a' d') ∧ e'.kind.writes = true ∧ e'.loc = dest ∧
        i < k ∧ k < j) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i c key dest j _ _ _ _ hi
    exact absurd hi (h i c key dest)
  · intro i c key dest j _ _ _ _ _ _ hi
    exact absurd hi (h i c key dest)
  · intro i c key dest j _ _ hi
    exact absurd hi (h i c key dest)

/-- The clock-freedom premise of the goal's determinism leg is satisfiable: the empty code is
    clock-free and sequentially consistent only. -/
theorem clockFree_erfuellbar : ∃ code : Code, Code.ClockFree code ∧ Code.ScOnly code := by
  refine ⟨⟨fun _ => none, fun _ => 0⟩, ?_, ?_⟩
  · intro pc r h
    cases h
  · intro pc i h
    cases h

end Gabbro.Core.Axiomatic
