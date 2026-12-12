module

public import Core.Trusted.Proofs.Decl.LexedUnique

@[expose] public section

namespace Gabbro.Core.Text

/-
  The semantic value of a lexeme spelling is determined by the spelling, and no spelling is
  both semantic and trivia: the classification lemmas below read each token type's form off a
  derivation, and the exclusion lemmas separate the forms by their head characters and their
  digit/name character classes.
-/

theorem numeral10_x_not_mem {spelling : List Char} {v p : Nat}
    (h : Numeral 10 spelling v p) : 'x' ∉ spelling := by
  intro hmem
  rcases numeral_chars h 'x' hmem with h1 | ⟨d, hd, -⟩
  · exact absurd (congrArg Char.toNat h1) (by decide)
  · exact digitValue_ne_x hd

theorem numeral10_b_not_mem {spelling : List Char} {v p : Nat}
    (h : Numeral 10 spelling v p) : 'b' ∉ spelling := by
  intro hmem
  rcases numeral_chars h 'b' hmem with h1 | ⟨d, hd, hlt⟩
  · exact absurd (congrArg Char.toNat h1) (by decide)
  · exact digitValue_ne_b_of_lt hd hlt

theorem char_eq_of_head {l₁ l₂ : List Char} {a b : Char}
    (hl : l₁.head? = some a) (hr : l₂.head? = some b) (h : l₁ = l₂) : a = b :=
  Option.some.inj (hl.symm.trans ((congrArg List.head? h).trans hr))


end Gabbro.Core.Text
