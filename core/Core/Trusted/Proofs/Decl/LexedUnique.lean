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

theorem digitValue_functional {c : Char} {d₁ d₂ : Nat}
    (h₁ : digitValue c d₁) (h₂ : digitValue c d₂) : d₁ = d₂ := by
  rcases h₁ with ⟨lo1, hi1, rfl⟩ | ⟨lo1, hi1, rfl⟩ | ⟨lo1, hi1, rfl⟩ <;>
    rcases h₂ with ⟨lo2, hi2, rfl⟩ | ⟨lo2, hi2, rfl⟩ | ⟨lo2, hi2, rfl⟩
  · rfl
  · exact absurd (Nat.le_trans lo2 hi1) (by decide)
  · exact absurd (Nat.le_trans lo2 hi1) (by decide)
  · exact absurd (Nat.le_trans lo1 hi2) (by decide)
  · rfl
  · exact absurd (Nat.le_trans lo1 hi2) (by decide)
  · exact absurd (Nat.le_trans lo1 hi2) (by decide)
  · exact absurd (Nat.le_trans lo2 hi1) (by decide)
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
  | digit hd _ hsub ih =>
    cases h₂ with
    | digit hd2 _ hsub2 =>
      have hdd : _ = _ := digitValue_functional hd hd2
      subst hdd
      obtain ⟨hv, hp⟩ := ih hsub2
      subst hv
      subst hp
      exact ⟨rfl, rfl⟩
    | separator _ => exact absurd hd digitValue_ne_underscore
  | separator _ ih =>
    cases h₂ with
    | digit hd2 _ _ => exact absurd hd2 digitValue_ne_underscore
    | separator hsub2 =>
      obtain ⟨hv, hp⟩ := ih hsub2
      exact ⟨hv, hp⟩

theorem numeral_unique {base : Nat} {spelling : List Char} {v p v' p' : Nat}
    (h₁ : Numeral base spelling v p) (h₂ : Numeral base spelling v' p') :
    v = v' ∧ p = p' := by
  obtain ⟨c, rest, d, rfl, hd, -, hdig⟩ := h₁
  obtain ⟨c₂, rest₂, d₂, hsp, hd2, -, hdig2⟩ := h₂
  cases hsp
  have hdd : d = d₂ := digitValue_functional hd hd2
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
      obtain ⟨hv, -⟩ := numeral_unique hd.1 hd2.1
      rw [hv]
    | positive hd2 =>
      obtain ⟨hn, -⟩ := hd
      obtain ⟨c, rest, d, hsp, hd3, -, -⟩ := hn
      have hc : c = '+' := by cases hsp; rfl
      rw [hc] at hd3
      exact absurd (digitValue_toNat_ge hd3) (by decide)
    | negative hd2 =>
      obtain ⟨hn, -⟩ := hd
      obtain ⟨c, rest, d, hsp, hd3, -, -⟩ := hn
      have hc : c = '-' := by cases hsp; rfl
      rw [hc] at hd3
      exact absurd (digitValue_toNat_ge hd3) (by decide)
  | positive hd =>
    cases h₂ with
    | unsigned hd2 =>
      obtain ⟨hn, -⟩ := hd2
      obtain ⟨c, rest, d, hsp, hd3, -, -⟩ := hn
      have hc : c = '+' := by cases hsp; rfl
      rw [hc] at hd3
      exact absurd (digitValue_toNat_ge hd3) (by decide)
    | positive hd2 =>
      obtain ⟨hv, -⟩ := numeral_unique hd.1 hd2.1
      rw [hv]
  | negative hd =>
    cases h₂ with
    | unsigned hd2 =>
      obtain ⟨hn, -⟩ := hd2
      obtain ⟨c, rest, d, hsp, hd3, -, -⟩ := hn
      have hc : c = '-' := by cases hsp; rfl
      rw [hc] at hd3
      exact absurd (digitValue_toNat_ge hd3) (by decide)
    | negative hd2 =>
      obtain ⟨hv, -⟩ := numeral_unique hd.1 hd2.1
      rw [hv]

theorem escape_doubleQuote_unique {code : Char} {c₁ c₂ : Char}
    (h₁ : Escape '"' code c₁) (h₂ : Escape '"' code c₂) : c₁ = c₂ := by
  cases h₁ <;> cases h₂ <;> rfl

theorem escape_singleQuote_unique {code : Char} {c₁ c₂ : Char}
    (h₁ : Escape '\'' code c₁) (h₂ : Escape '\'' code c₂) : c₁ = c₂ := by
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
    | escaped _ _ => exact absurd rfl hne2
  | escaped he _ ih =>
    cases h₂ with
    | plain hne1 hne2 hne3 _ => exact absurd rfl hne2
    | escaped he2 h2 =>
      have hcc : _ = _ := escape_doubleQuote_unique he he2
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
      have hcc : _ = _ := escape_singleQuote_unique he he2
      exact hcc


theorem digits_chars {base : Nat} {spelling : List Char} {v p : Nat}
    (h : Digits base spelling v p) :
    ∀ c ∈ spelling, c = '_' ∨ ∃ d, digitValue c d ∧ d < base := by
  induction h with
  | nil => intro c hc; simp only [List.not_mem_nil] at hc
  | digit hd hlt _ ih =>
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | hc
    · exact Or.inr ⟨_, hd, hlt⟩
    · exact ih c hc
  | separator _ ih =>
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | hc
    · exact Or.inl rfl
    · exact ih c hc

theorem numeral_chars {base : Nat} {spelling : List Char} {v p : Nat}
    (h : Numeral base spelling v p) :
    ∀ c ∈ spelling, c = '_' ∨ ∃ d, digitValue c d ∧ d < base := by
  obtain ⟨c₀, rest, d, rfl, hd, hlt, hdig⟩ := h
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | hc
  · exact Or.inr ⟨d, hd, hlt⟩
  · exact digits_chars hdig c (List.mem_cons_of_mem c₀ hc)

theorem digitValue_ne_dot {d : Nat} (h : digitValue '.' d) : False := by
  have hge := digitValue_toNat_ge h
  exact absurd hge (by decide)

theorem digitValue_ne_e_of_lt {d : Nat} (h : digitValue 'e' d) (hlt : d < 10) : False := by
  rcases h with ⟨-, hi, -⟩ | ⟨-, -, rfl⟩ | ⟨-, hi, -⟩
  · exact absurd hi (by decide)
  · exact absurd hlt (by decide)
  · exact absurd hi (by decide)

theorem numeral10_dot_not_mem {spelling : List Char} {v p : Nat}
    (h : Numeral 10 spelling v p) : '.' ∉ spelling := by
  intro hmem
  rcases numeral_chars h '.' hmem with h1 | ⟨d, hd, -⟩
  · exact absurd (congrArg Char.toNat h1) (by decide)
  · exact digitValue_ne_dot hd

theorem numeral10_e_not_mem {spelling : List Char} {v p : Nat}
    (h : Numeral 10 spelling v p) : 'e' ∉ spelling := by
  intro hmem
  rcases numeral_chars h 'e' hmem with h1 | ⟨d, hd, hlt⟩
  · exact absurd (congrArg Char.toNat h1) (by decide)
  · exact digitValue_ne_e_of_lt hd hlt

theorem takeWhile_ne_append {m : Char} {l : List Char} (hl : m ∉ l) {r : List Char} :
    (l ++ m :: r).takeWhile (fun c => !(c == m)) = l := by
  induction l with
  | nil =>
    have hm : (m == m) = true := beq_self_eq_true m
    simp only [List.nil_append, List.takeWhile_cons, hm, show (!true) = false from rfl,
      Bool.false_eq_true, ite_false]
  | cons a l ih =>
    have ha : a ≠ m := by
      intro h
      apply hl
      rw [h]
      exact List.mem_cons_self
    have hl' : m ∉ l := fun h => hl (List.mem_cons_of_mem a h)
    have hcond : (a == m) = false := by
      cases hbeq : a == m with
      | true => exact absurd (beq_iff_eq.mp hbeq) ha
      | false => rfl
    simp only [List.cons_append, List.takeWhile_cons, hcond, show (!false) = true from rfl,
      eq_self_iff_true, ite_true, ih hl']

theorem takeWhile_eq_self_of_ne {m : Char} {l : List Char} (hl : m ∉ l) :
    l.takeWhile (fun c => !(c == m)) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha : a ≠ m := by
      intro h
      apply hl
      rw [h]
      exact List.mem_cons_self
    have hl' : m ∉ l := fun h => hl (List.mem_cons_of_mem a h)
    have hcond : (a == m) = false := by
      cases hbeq : a == m with
      | true => exact absurd (beq_iff_eq.mp hbeq) ha
      | false => rfl
    simp only [List.takeWhile_cons, hcond, show (!false) = true from rfl, eq_self_iff_true,
      ite_true, ih hl']

theorem decimal_split_unique {l₁ r₁ x₁ l₂ r₂ x₂ : List Char}
    {w₁ f₁ p₁ w₂ f₂ p₂ : Nat} {e₁ e₂ : Int} {pl₁ pl₂ : Nat}
    (hl₁ : Numeral 10 l₁ w₁ pl₁) (hr₁ : Numeral 10 r₁ f₁ p₁) (hx₁ : Exponent x₁ e₁)
    (hl₂ : Numeral 10 l₂ w₂ pl₂) (hr₂ : Numeral 10 r₂ f₂ p₂) (hx₂ : Exponent x₂ e₂)
    (hsp : l₁ ++ ['.'] ++ r₁ ++ x₁ = l₂ ++ ['.'] ++ r₂ ++ x₂) :
    w₁ = w₂ ∧ f₁ = f₂ ∧ p₁ = p₂ ∧ e₁ = e₂ := by
  have hsp' : l₁ ++ '.' :: (r₁ ++ x₁) = l₂ ++ '.' :: (r₂ ++ x₂) := by
    simp only [List.append_assoc] at hsp ⊢
    exact hsp
  have hleft : l₁ = l₂ := by
    have e1 := takeWhile_ne_append (numeral10_dot_not_mem hl₁) (r := r₁ ++ x₁)
    have e2 := takeWhile_ne_append (numeral10_dot_not_mem hl₂) (r := r₂ ++ x₂)
    rw [← e1, ← e2, hsp']
  subst hleft
  have hrightx : r₁ ++ x₁ = r₂ ++ x₂ := by
    have hrest : '.' :: (r₁ ++ x₁) = '.' :: (r₂ ++ x₂) := List.append_cancel_left hsp'
    exact congrArg List.tail hrest
  have hright : r₁ = r₂ := by
    have e1 : (r₁ ++ x₁).takeWhile (fun c => !(c == 'e')) = r₁ := by
      cases hx₁ with
      | absent =>
        simp only [List.append_nil]
        exact takeWhile_eq_self_of_ne (numeral10_e_not_mem hr₁)
      | unsigned _ => exact takeWhile_ne_append (numeral10_e_not_mem hr₁)
      | positive _ => exact takeWhile_ne_append (numeral10_e_not_mem hr₁)
      | negative _ => exact takeWhile_ne_append (numeral10_e_not_mem hr₁)
    have e2 : (r₂ ++ x₂).takeWhile (fun c => !(c == 'e')) = r₂ := by
      cases hx₂ with
      | absent =>
        simp only [List.append_nil]
        exact takeWhile_eq_self_of_ne (numeral10_e_not_mem hr₂)
      | unsigned _ => exact takeWhile_ne_append (numeral10_e_not_mem hr₂)
      | positive _ => exact takeWhile_ne_append (numeral10_e_not_mem hr₂)
      | negative _ => exact takeWhile_ne_append (numeral10_e_not_mem hr₂)
    rw [← e1, ← e2, hrightx]
  subst hright
  have hx : x₁ = x₂ := List.append_cancel_left hrightx
  subst hx
  obtain ⟨hw, -⟩ := numeral_unique hl₁ hl₂
  obtain ⟨hf, hp⟩ := numeral_unique hr₁ hr₂
  exact ⟨hw, hf, hp, exponent_unique hx₁ hx₂⟩


theorem isNameStart_toNat_cases {c : Char} (h : isNameStart c) :
    (65 ≤ c.toNat ∧ c.toNat ≤ 90) ∨ (97 ≤ c.toNat ∧ c.toNat ≤ 122) ∨
    c.toNat = 95 ∨ c.toNat = 228 ∨ c.toNat = 246 ∨ c.toNat = 252 ∨
    c.toNat = 196 ∨ c.toNat = 214 ∨ c.toNat = 220 ∨ c.toNat = 223 := by
  rcases h with h | rfl
  · rcases h with ⟨lo, hi⟩ | ⟨lo, hi⟩ | hm
    · exact Or.inr (Or.inl ⟨lo, hi⟩)
    · exact Or.inl ⟨lo, hi⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))
  · exact Or.inr (Or.inr (Or.inl rfl))

theorem not_isNameStart_of_toNat_outside {c : Char}
    (h : c.toNat < 65 ∨ (90 < c.toNat ∧ c.toNat < 97 ∧ c.toNat ≠ 95) ∨
      (122 < c.toNat ∧ c.toNat < 196)) :
    ¬ isNameStart c := by
  intro hns
  have hc := isNameStart_toNat_cases hns
  rcases h with h1 | ⟨h1, h2, hne⟩ | ⟨h1, h2⟩
  · rcases hc with ⟨lo, -⟩ | ⟨lo, -⟩ | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3
    · exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt lo h1)
    · exact absurd (Nat.le_trans lo (Nat.le_of_lt h1)) (by decide)
    · rw [h3] at h1; exact absurd h1 (by decide)
    · rw [h3] at h1; exact absurd h1 (by decide)
    · rw [h3] at h1; exact absurd h1 (by decide)
    · rw [h3] at h1; exact absurd h1 (by decide)
    · rw [h3] at h1; exact absurd h1 (by decide)
    · rw [h3] at h1; exact absurd h1 (by decide)
    · rw [h3] at h1; exact absurd h1 (by decide)
    · rw [h3] at h1; exact absurd h1 (by decide)
  · rcases hc with ⟨-, hi⟩ | ⟨lo, -⟩ | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3
    · exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hi h1)
    · exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt lo h2)
    · rw [h3] at hne; exact absurd rfl hne
    · rw [h3] at h2; exact absurd h2 (by decide)
    · rw [h3] at h2; exact absurd h2 (by decide)
    · rw [h3] at h2; exact absurd h2 (by decide)
    · rw [h3] at h2; exact absurd h2 (by decide)
    · rw [h3] at h2; exact absurd h2 (by decide)
    · rw [h3] at h2; exact absurd h2 (by decide)
    · rw [h3] at h2; exact absurd h2 (by decide)
  · rcases hc with ⟨-, hi⟩ | ⟨-, hi⟩ | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3
    · exact absurd (Nat.le_trans (Nat.le_of_lt h1) hi) (by decide)
    · exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hi h1)
    · rw [h3] at h1; exact absurd h1 (by decide)
    · rw [h3] at h2; exact absurd h2 (by decide)
    · rw [h3] at h2; exact absurd h2 (by decide)
    · rw [h3] at h2; exact absurd h2 (by decide)
    · rw [h3] at h2; exact absurd h2 (by decide)
    · rw [h3] at h2; exact absurd h2 (by decide)
    · rw [h3] at h2; exact absurd h2 (by decide)
    · rw [h3] at h2; exact absurd h2 (by decide)

theorem digitValue_false_of_toNat_lt {c : Char} (h : c.toNat < 48) {d : Nat} :
    digitValue c d → False :=
  fun hd => Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (digitValue_toNat_ge hd) h)

theorem punct_char_toNat_outside {w : String} (hw : w ∈ punctuation) {c : Char}
    (hc : c ∈ w.toList) :
    c.toNat < 65 ∨ (90 < c.toNat ∧ c.toNat < 97 ∧ c.toNat ≠ 95) ∨
      (122 < c.toNat ∧ c.toNat < 196) := by
  simp only [punctuation, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc <;>
    first | (rcases hc with rfl | rfl | rfl) | (rcases hc with rfl | rfl) | (rcases hc with rfl)
  all_goals
    try subst hc
    decide


theorem isNameStart_toNat_ge65_or {c : Char} (h : isNameStart c) :
    65 ≤ c.toNat ∨ c.toNat = 95 ∨ 196 ≤ c.toNat := by
  rcases isNameStart_toNat_cases h with ⟨lo, -⟩ | ⟨lo, -⟩ | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3
  · exact Or.inl lo
  · exact Or.inl (Nat.le_trans (by decide) lo)
  · exact Or.inr (Or.inl h3)
  · exact Or.inr (Or.inr (by rw [h3]; decide))
  · exact Or.inr (Or.inr (by rw [h3]; decide))
  · exact Or.inr (Or.inr (by rw [h3]; decide))
  · exact Or.inr (Or.inr (by rw [h3]; decide))
  · exact Or.inr (Or.inr (by rw [h3]; decide))
  · exact Or.inr (Or.inr (by rw [h3]; decide))
  · exact Or.inr (Or.inr (by rw [h3]; decide))

theorem nameStart_digitValue10_false {c : Char} {d : Nat}
    (hns : isNameStart c) (hd : digitValue c d) (hlt : d < 10) : False := by
  have hge := isNameStart_toNat_ge65_or hns
  rcases hd with ⟨lo1, hi1, rfl⟩ | ⟨lo1, hi1, rfl⟩ | ⟨lo1, hi1, rfl⟩
  · rcases hge with h | h95 | h
    · exact absurd (Nat.le_trans h hi1) (by decide)
    · exact absurd (h95 ▸ hi1 : (95 : Nat) ≤ 57) (by decide)
    · exact absurd (Nat.le_trans h hi1) (by decide)
  · exact absurd hlt (Nat.not_lt.mpr (Nat.le_add_right 10 _))
  · exact absurd hlt (Nat.not_lt.mpr (Nat.le_add_right 10 _))

theorem punct_char_not_nameStart {w : String} (hw : w ∈ punctuation) {c : Char}
    (hc : c ∈ w.toList) : ¬ isNameStart c :=
  not_isNameStart_of_toNat_outside (punct_char_toNat_outside hw hc)

theorem punct_char_not_digitValue10 {w : String} (hw : w ∈ punctuation) {c : Char}
    (hc : c ∈ w.toList) {d : Nat} (hd : digitValue c d) (hlt : d < 10) : False := by
  simp only [punctuation, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;>
    simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc <;>
    (first | (rcases hc with rfl | rfl | rfl) | (rcases hc with rfl | rfl) | (rcases hc with rfl)) <;>
    rcases hd with ⟨lo, hi, rfl⟩ | ⟨lo, hi, rfl⟩ | ⟨lo, hi, rfl⟩ <;>
    first
      | exact absurd lo (by decide)
      | exact absurd hi (by decide)
      | exact absurd hlt (by decide)

theorem punct_char_ne_quote_apos {w : String} (hw : w ∈ punctuation) {c : Char}
    (hc : c ∈ w.toList) : c ≠ '"' ∧ c ≠ '\'' := by
  simp only [punctuation, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;>
    simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc <;>
    (first | (rcases hc with rfl | rfl | rfl) | (rcases hc with rfl | rfl) | (rcases hc with rfl)) <;>
    refine ⟨?_, ?_⟩ <;> intro heq <;> exact absurd (congrArg Char.toNat heq) (by decide)

theorem digitValue_ne_x {d : Nat} (h : digitValue 'x' d) : False := by
  rcases h with ⟨-, hi, -⟩ | ⟨-, hi, -⟩ | ⟨-, hi, -⟩ <;> exact absurd hi (by decide)

theorem digitValue_ne_b_of_lt {d : Nat} (h : digitValue 'b' d) (hlt : d < 10) : False := by
  rcases h with ⟨-, hi, -⟩ | ⟨-, -, rfl⟩ | ⟨-, hi, -⟩
  · exact absurd hi (by decide)
  · exact absurd hlt (by decide)
  · exact absurd hi (by decide)

theorem lexeme_word_token {sp : List Char} {t : List Char}
    (h : Lexeme sp (.semantic (.word t))) :
    t = sp ∧ ∃ c rest, sp = c :: rest ∧ isNameStart c ∧ ∀ a ∈ rest, isNamePart a := by
  cases h with
  | word hc hr => exact ⟨rfl, _, _, rfl, hc, hr⟩

theorem lexeme_punctuation_token {sp : List Char} {t : List Char}
    (h : Lexeme sp (.semantic (.punctuation t))) :
    t = sp ∧ ∃ w ∈ punctuation, sp = w.toList := by
  cases h with
  | punctuation hw => exact ⟨rfl, _, hw, rfl⟩

theorem lexeme_natural_token {sp : List Char} {n : Nat}
    (h : Lexeme sp (.semantic (.natural n))) :
    (∃ v p, Numeral 10 sp v p ∧ n = v) ∨
    (∃ raw v p, sp = '0' :: 'x' :: raw ∧ Numeral 16 raw v p ∧ n = v) ∨
    (∃ raw v p, sp = '0' :: 'b' :: raw ∧ Numeral 2 raw v p ∧ n = v) ∨
    (∃ raw ch, CharacterContent raw ch ∧ sp = '\'' :: raw ++ ['\''] ∧ n = ch.toNat) := by
  cases h with
  | decimalInteger hnum => exact Or.inl ⟨_, _, hnum, rfl⟩
  | hexInteger hnum => exact Or.inr (Or.inl ⟨_, _, _, rfl, hnum, rfl⟩)
  | binaryInteger hnum => exact Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl, hnum, rfl⟩))
  | character hc => exact Or.inr (Or.inr (Or.inr ⟨_, _, hc, rfl, rfl⟩))

theorem lexeme_decimal_token {sp : List Char} {d : Decimal}
    (h : Lexeme sp (.semantic (.decimal d))) :
    ∃ wl wr x pl, Numeral 10 wl d.whole pl ∧ Numeral 10 wr d.fraction d.places ∧
      Exponent x d.exponent ∧ sp = wl ++ ['.'] ++ wr ++ x := by
  cases h with
  | decimal hl hr hx => exact ⟨_, _, _, _, hl, hr, hx, rfl⟩

theorem lexeme_string_token {sp : List Char} {t : List Char}
    (h : Lexeme sp (.semantic (.string t))) :
    ∃ raw, StringContent raw t ∧ sp = '"' :: raw ++ ['"'] := by
  cases h with
  | string hc => exact ⟨_, hc, rfl⟩


end Gabbro.Core.Text
