module

public import Core.Trusted.Decl.Lexed
public import Core.Trusted.Decl.Tokens

@[expose] public section

namespace Gabbro.Core.Text

/-
  Uniqueness of the lexical reading: a text lexes to one sequence of semantic tokens, so
  `SameTokens` is transitive. Trivia pieces may differ in their segmentation a priori, but the
  maximality and boundary conditions of `LexedAt` pin every piece's spelling, and the semantic
  value of a spelling is determined by the spelling (the lemmas below: numerals, exponents,
  string contents, and the lexeme classification).
-/

theorem digitValue_unique {c : Char} {d₁ d₂ : Nat}
    (h₁ : digitValue c d₁) (h₂ : digitValue c d₂) : d₁ = d₂ := by
  rcases h₁ with ⟨lo1, hi1, rfl⟩ | ⟨lo1, hi1, rfl⟩ | ⟨lo1, hi1, rfl⟩ <;>
    rcases h₂ with ⟨lo2, hi2, rfl⟩ | ⟨lo2, hi2, rfl⟩ | ⟨lo2, hi2, rfl⟩
  · rfl
  · exact absurd (Nat.le_trans lo2 hi1) (by decide)
  · exact absurd (Nat.le_trans lo2 hi1) (by decide)
  · exact absurd (Nat.le_trans lo1 hi2) (by decide)
  · rfl
  · exact absurd (Nat.le_trans lo2 hi1) (by decide)
  · exact absurd (Nat.le_trans lo1 hi2) (by decide)
  · exact absurd (Nat.le_trans lo1 hi2) (by decide)
  · rfl

theorem digitValue_toNat_ge {c : Char} {d : Nat} (h : digitValue c d) :
    48 ≤ c.toNat := by
  rcases h with ⟨lo, -, -⟩ | ⟨lo, -, -⟩ | ⟨lo, -, -⟩
  · exact lo
  · exact Nat.le_trans (by decide) lo
  · exact Nat.le_trans (by decide) lo

theorem digitValue_ne_underscore {d : Nat} (h : digitValue '_' d) : False := by
  rcases h with ⟨-, hi, -⟩ | ⟨lo, -, -⟩ | ⟨-, hi, -⟩
  · exact absurd hi (by decide)
  · exact absurd lo (by decide)
  · exact absurd hi (by decide)

theorem digits_unique {base : Nat} {spelling : List Char} {v p v' p' : Nat}
    (h₁ : Digits base spelling v p) (h₂ : Digits base spelling v' p') :
    v = v' ∧ p = p' := by
  induction h₁ generalizing v' p' with
  | nil =>
    cases h₂ with
    | nil => exact ⟨rfl, rfl⟩
  | digit hd _ ih =>
    cases h₂ with
    | digit hd2 _ ih2 =>
      have hdd : _ = _ := digitValue_unique hd hd2
      subst hdd
      obtain ⟨hv, hp⟩ := ih ih2
      subst hv
      subst hp
      exact ⟨rfl, rfl⟩
    | separator _ => exact absurd hd digitValue_ne_underscore
  | separator ih =>
    cases h₂ with
    | digit hd2 _ _ => exact absurd hd2 digitValue_ne_underscore
    | separator ih2 =>
      obtain ⟨hv, hp⟩ := ih ih2
      exact ⟨hv, hp⟩

theorem numeral_unique {base : Nat} {spelling : List Char} {v p v' p' : Nat}
    (h₁ : Numeral base spelling v p) (h₂ : Numeral base spelling v' p') :
    v = v' ∧ p = p' := by
  obtain ⟨c, rest, d, rfl, hd, -, hdig⟩ := h₁
  obtain ⟨c₂, rest₂, d₂, hsp, hd2, -, hdig2⟩ := h₂
  cases hsp
  have hdd : d = d₂ := digitValue_unique hd hd2
  subst hdd
  exact digits_unique hdig hdig2

theorem exponent_unique {spelling : List Char} {e₁ e₂ : Int}
    (h₁ : Exponent spelling e₁) (h₂ : Exponent spelling e₂) : e₁ = e₂ := by
  cases h₁ with
  | absent =>
    cases h₂ with
    | absent => rfl
  | unsigned hd =>
    cases h₂ with
    | unsigned hd2 =>
      obtain ⟨hv, -⟩ := numeral_unique hd hd2
      rw [hv]
    | positive hd2 =>
      obtain ⟨c, rest, -, hsp, hd3, -, -⟩ := hd
      have hge : 48 ≤ c.toNat := digitValue_toNat_ge hd3
      rw [hsp] at hge
      exact absurd hge (by decide)
    | negative hd2 =>
      obtain ⟨c, rest, -, hsp, hd3, -, -⟩ := hd
      have hge : 48 ≤ c.toNat := digitValue_toNat_ge hd3
      rw [hsp] at hge
      exact absurd hge (by decide)
  | positive hd =>
    cases h₂ with
    | unsigned hd2 =>
      obtain ⟨c, rest, -, hsp, hd3, -, -⟩ := hd2
      have hge : 48 ≤ c.toNat := digitValue_toNat_ge hd3
      rw [hsp] at hge
      exact absurd hge (by decide)
    | positive hd2 =>
      obtain ⟨hv, -⟩ := numeral_unique hd hd2
      rw [hv]
    | negative hd2 =>
      cases hd2 with
      | negative hd3 =>
        obtain ⟨c, rest, -, hsp, hd3, -, -⟩ := hd
        have hge : 48 ≤ c.toNat := digitValue_toNat_ge hd3
        rw [hsp] at hge
        exact absurd hge (by decide)
  | negative hd =>
    cases h₂ with
    | unsigned hd2 =>
      obtain ⟨c, rest, -, hsp, hd3, -, -⟩ := hd2
      have hge : 48 ≤ c.toNat := digitValue_toNat_ge hd3
      rw [hsp] at hge
      exact absurd hge (by decide)
    | positive hd2 =>
      obtain ⟨c, rest, -, hsp, hd3, -, -⟩ := hd2
      have hge : 48 ≤ c.toNat := digitValue_toNat_ge hd3
      rw [hsp] at hge
      exact absurd hge (by decide)
    | negative hd2 =>
      obtain ⟨hv, -⟩ := numeral_unique hd hd2
      rw [hv]

theorem escape_unique {delimiter code : Char} {c₁ c₂ : Char}
    (h₁ : Escape delimiter code c₁) (h₂ : Escape delimiter code c₂) : c₁ = c₂ := by
  cases h₁ <;> cases h₂ <;> rfl

theorem stringContent_unique {raw : List Char} {d₁ d₂ : List Char}
    (h₁ : StringContent raw d₁) (h₂ : StringContent raw d₂) : d₁ = d₂ := by
  induction h₁ generalizing d₂ with
  | nil =>
    cases h₂ with
    | nil => rfl
  | plain hne1 hne2 hne3 _ ih =>
    cases h₂ with
    | plain _ _ _ h2 =>
      have hdd := ih h2
      rw [hdd]
    | escaped he _ =>
      cases he with
      | backslash => exact absurd rfl hne2
  | escaped he _ ih =>
    cases h₂ with
    | plain hne1 hne2 hne3 _ =>
      cases he with
      | backslash => exact absurd rfl hne2
    | escaped he2 h2 =>
      have hcc : _ = _ := escape_unique he he2
      subst hcc
      have hdd := ih h2
      rw [hdd]

theorem characterContent_unique {raw : List Char} {c₁ c₂ : Char}
    (h₁ : CharacterContent raw c₁) (h₂ : CharacterContent raw c₂) : c₁ = c₂ := by
  cases h₁ with
  | plain lo hi hne1 hne2 =>
    cases h₂ with
    | plain _ _ _ _ => rfl
  | escaped he =>
    cases h₂ with
    | escaped he2 =>
      have hcc : _ = _ := escape_unique he he2
      exact hcc

end Gabbro.Core.Text
