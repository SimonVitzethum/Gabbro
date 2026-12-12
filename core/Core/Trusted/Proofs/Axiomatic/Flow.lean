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
      i < j → e.loc = dest → e.kind ≠ .write →
      ∃ k h' e' a' d', x.event k = some (.access h' e' a' d') ∧ e'.kind.writes = true ∧ e'.loc = dest ∧
        i < k ∧ k < j) ∧
    (∀ i c key dest j c' a b dur fa fb, x.event i = some (.wrap c key dest) →
      x.event j = some (.ctEq c' a b dur fa fb) → i < j →
      ((a.base = dest ∧ b.base ≠ dest) ∨ (b.base = dest ∧ a.base ≠ dest)) →
      ∃ k h' e' a' d', x.event k = some (.access h' e' a' d') ∧ e'.kind.writes = true ∧ e'.loc = dest ∧
        i < k ∧ k < j) ∧
    (∀ i c key dest j c' hh, x.event i = some (.wrap c key dest) → x.event j = some (.persist c' hh) →
      i < j → hh.base = dest →
      ∃ k h' e' a' d', x.event k = some (.access h' e' a' d') ∧ e'.kind.writes = true ∧ e'.loc = dest ∧
        i < k ∧ k < j) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i c key dest j _ _ _ _ hi
    exact absurd hi (h i c key dest)
  · intro i c key dest j _ _ _ _ _ _ hi
    exact absurd hi (h i c key dest)
  · intro i c key dest j _ _ hi
    exact absurd hi (h i c key dest)

/-- The strengthened `CryptoHygiene` (wrap read-backs by index, as in A) and `Erasure` (only a covering
    creation that keeps its contents lets the duty stand) are jointly satisfiable: the empty execution has
    no wrap, no access and no domain switch, so every conjunct is vacuous. -/
theorem cryptoErasure_erfuellbar :
    ∃ x : Execution, CryptoHygiene x ∧ ∀ outside : Ctx → Bool, Erasure x outside := by
  refine ⟨⟨0, fun _ => none, fun _ _ => False, fun _ _ => False, fun _ => 0, none⟩, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i h e a d hi
      cases hi
    · intro i c key nonce purpose algo dd nf hi
      cases hi
    · intro i c key dest hi
      cases hi
    · intro i c a b dur fa fb hi
      cases hi
    · intro i c key dest j h e a d hi
      cases hi
    · intro i c key dest j c' a b dur fa fb hi
      cases hi
    · intro i c key dest j c' hh hi
      cases hi
  · intro outside
    refine ⟨?_, ?_⟩
    · intro i _ _ hi
      cases hi
    · intro i _ _ hi
      cases hi

/-- The clock-freedom premise of the goal's determinism leg is satisfiable: the empty code is
    clock-free and sequentially consistent only. -/
theorem clockFree_erfuellbar : ∃ code : Code, Code.ClockFree code ∧ Code.ScOnly code := by
  refine ⟨⟨fun _ => none, fun _ => 0⟩, ?_, ?_⟩
  · intro pc r h
    cases h
  · intro pc i h
    cases h

end Gabbro.Core.Axiomatic
