module

public import Core.Trusted.Proofs.Decl.LexemeUnique

@[expose] public section

namespace Gabbro.Core.Text

/-
  One spelling, one semantic token; no spelling is both semantic and trivia; hence a text
  lexes to one sequence of semantic tokens.
-/

theorem lexeme_semantic_unique {spelling : List Char} {t₁ t₂ : Token}
    (h₁ : Lexeme spelling (.semantic t₁)) (h₂ : Lexeme spelling (.semantic t₂)) : t₁ = t₂ := by
  cases t₁ <;> cases t₂
  · rw [(lexeme_word_token h₁).1, (lexeme_word_token h₂).1]
  · obtain ⟨-, c, rest, hsp, hns, -⟩ := lexeme_word_token h₁
    obtain ⟨-, w, hw, hsp2⟩ := lexeme_punctuation_token h₂
    have hmem : c ∈ w.toList := by
      rw [← hsp2, hsp]
      exact List.mem_cons_self
    exact (punct_char_not_nameStart hw hmem hns).elim
  · obtain ⟨-, c, rest, hsp, hns, -⟩ := lexeme_word_token h₁
    rcases lexeme_natural_token h₂ with ⟨v, p, hn, -⟩ | ⟨raw, v, p, hsp2, hn, -⟩ |
      ⟨raw, v, p, hsp2, hn, -⟩ | ⟨raw, ch, hc, hsp2, -⟩
    · obtain ⟨c2, rest2, d, hspn, hd, hdlt, -⟩ := hn
      have hce : c = c2 := char_eq_of_head spelling (by simp only [List.head?_cons, List.cons_append, hsp])
        (by simp only [List.head?_cons, List.cons_append, hspn])
      subst hce
      exact (nameStart_digitValue10_false hns hd hdlt).elim
    · have hce : c = '0' := char_eq_of_head spelling (by simp only [List.head?_cons, List.cons_append, hsp])
        (by simp only [List.head?_cons, List.cons_append, hsp2])
      subst hce
      rcases isNameStart_toNat_ge65_or hns with h1 | h1 | h1 <;> exact absurd h1 (by decide)
    · have hce : c = '0' := char_eq_of_head spelling (by simp only [List.head?_cons, List.cons_append, hsp])
        (by simp only [List.head?_cons, List.cons_append, hsp2])
      subst hce
      rcases isNameStart_toNat_ge65_or hns with h1 | h1 | h1 <;> exact absurd h1 (by decide)
    · have hce : c = '\'' := char_eq_of_head spelling (by simp only [List.head?_cons, List.cons_append, hsp])
        (by simp only [List.head?_cons, List.cons_append, hsp2])
      subst hce
      rcases isNameStart_toNat_ge65_or hns with h1 | h1 | h1 <;> exact absurd h1 (by decide)
  · obtain ⟨-, c, rest, hsp, hns, -⟩ := lexeme_word_token h₁
    obtain ⟨wl, wr, x, pl, hl, hr, hx, hsp2⟩ := lexeme_decimal_token h₂
    obtain ⟨cw, restw, d, hspw, hd, hdlt, -⟩ := hl
    have hce : c = cw := char_eq_of_head spelling (by simp only [List.head?_cons, List.cons_append, hsp])
      (by simp only [List.head?_cons, List.cons_append, hsp2, hspw])
    subst hce
    exact (nameStart_digitValue10_false hns hd hdlt).elim
  · obtain ⟨-, c, rest, hsp, hns, -⟩ := lexeme_word_token h₁
    obtain ⟨raw, -, hsp2⟩ := lexeme_string_token h₂
    have hce : c = '"' := char_eq_of_head spelling (by simp only [List.head?_cons, List.cons_append, hsp])
      (by simp only [List.head?_cons, List.cons_append, hsp2])
    subst hce
    rcases isNameStart_toNat_ge65_or hns with h1 | h1 | h1 <;> exact absurd h1 (by decide)
  · obtain ⟨-, w, hw, hsp⟩ := lexeme_punctuation_token h₁
    obtain ⟨-, c, rest, hsp2, hns, -⟩ := lexeme_word_token h₂
    have hmem : c ∈ w.toList := by
      rw [← hsp, hsp2]
      exact List.mem_cons_self
    exact (punct_char_not_nameStart hw hmem hns).elim
  · rw [(lexeme_punctuation_token h₁).1, (lexeme_punctuation_token h₂).1]
  · obtain ⟨-, w, hw, hsp⟩ := lexeme_punctuation_token h₁
    rcases lexeme_natural_token h₂ with ⟨v, p, hn, -⟩ | ⟨raw, v, p, hsp2, hn, -⟩ |
      ⟨raw, v, p, hsp2, hn, -⟩ | ⟨raw, ch, hc, hsp2, -⟩
    · obtain ⟨c, rest, d, hspn, hd, hdlt, -⟩ := hn
      have hmem : c ∈ w.toList := by
        rw [← hsp, hspn]
        exact List.mem_cons_self
      exact (punct_char_not_digitValue10 hw hmem hd hdlt).elim
    · have hmem : '0' ∈ w.toList := by
        rw [← hsp, hsp2]
        exact List.mem_cons_self
      exact (punct_char_not_digitValue10 hw hmem
        (Or.inl ⟨Nat.le_refl _, by decide, rfl⟩) (by decide)).elim
    · have hmem : '0' ∈ w.toList := by
        rw [← hsp, hsp2]
        exact List.mem_cons_self
      exact (punct_char_not_digitValue10 hw hmem
        (Or.inl ⟨Nat.le_refl _, by decide, rfl⟩) (by decide)).elim
    · have hmem : '\'' ∈ w.toList := by
        rw [← hsp, hsp2]
        exact List.mem_cons_self
      exact ((punct_char_ne_quote_apos hw hmem).2 rfl).elim
  · obtain ⟨-, w, hw, hsp⟩ := lexeme_punctuation_token h₁
    obtain ⟨wl, wr, x, pl, hl, hr, hx, hsp2⟩ := lexeme_decimal_token h₂
    obtain ⟨cw, restw, d, hspw, hd, hdlt, -⟩ := hl
    have hmem : cw ∈ w.toList := by
      rw [← hsp, hsp2, hspw]
      exact List.mem_cons_self
    exact (punct_char_not_digitValue10 hw hmem hd hdlt).elim
  · obtain ⟨-, w, hw, hsp⟩ := lexeme_punctuation_token h₁
    obtain ⟨raw, -, hsp2⟩ := lexeme_string_token h₂
    have hmem : '"' ∈ w.toList := by
      rw [← hsp, hsp2]
      exact List.mem_cons_self
    exact ((punct_char_ne_quote_apos hw hmem).1 rfl).elim
  · rcases lexeme_natural_token h₁ with ⟨v, p, hn, rfl⟩ | ⟨raw, v, p, hsp, hn, rfl⟩ |
      ⟨raw, v, p, hsp, hn, rfl⟩ | ⟨raw, ch, hc, hsp, rfl⟩
    · obtain ⟨-, c, rest, hsp2, hns, -⟩ := lexeme_word_token h₂
      obtain ⟨c2, rest2, d, hspn, hd, hdlt, -⟩ := hn
      have hce : c2 = c := char_eq_of_head spelling (by simp only [List.head?_cons, List.cons_append, hspn])
        (by simp only [List.head?_cons, List.cons_append, hsp2])
      subst hce
      exact (nameStart_digitValue10_false hns hd hdlt).elim
    · obtain ⟨-, c, rest, hsp2, hns, -⟩ := lexeme_word_token h₂
      have hce : '0' = c := char_eq_of_head spelling (by simp only [List.head?_cons, List.cons_append, hsp])
        (by simp only [List.head?_cons, List.cons_append, hsp2])
      subst hce
      rcases isNameStart_toNat_ge65_or hns with h1 | h1 | h1 <;> exact absurd h1 (by decide)
    · obtain ⟨-, c, rest, hsp2, hns, -⟩ := lexeme_word_token h₂
      have hce : '0' = c := char_eq_of_head spelling (by simp only [List.head?_cons, List.cons_append, hsp])
        (by simp only [List.head?_cons, List.cons_append, hsp2])
      subst hce
      rcases isNameStart_toNat_ge65_or hns with h1 | h1 | h1 <;> exact absurd h1 (by decide)
    · obtain ⟨-, c, rest, hsp2, hns, -⟩ := lexeme_word_token h₂
      have hce : '\'' = c := char_eq_of_head spelling (by simp only [List.head?_cons, List.cons_append, hsp])
        (by simp only [List.head?_cons, List.cons_append, hsp2])
      subst hce
      rcases isNameStart_toNat_ge65_or hns with h1 | h1 | h1 <;> exact absurd h1 (by decide)
  · obtain ⟨-, w, hw, hsp⟩ := lexeme_punctuation_token h₂
    rcases lexeme_natural_token h₁ with ⟨v, p, hn, rfl⟩ | ⟨raw, v, p, hspn, hn, rfl⟩ |
      ⟨raw, v, p, hspn, hn, rfl⟩ | ⟨raw, ch, hc, hspn, rfl⟩
    · obtain ⟨c, rest, d, hspc, hd, hdlt, -⟩ := hn
      have hmem : c ∈ w.toList := by
        rw [← hsp, hspc]
        exact List.mem_cons_self
      exact (punct_char_not_digitValue10 hw hmem hd hdlt).elim
    · have hmem : '0' ∈ w.toList := by
        rw [← hsp, hspn]
        exact List.mem_cons_self
      exact (punct_char_not_digitValue10 hw hmem
        (Or.inl ⟨Nat.le_refl _, by decide, rfl⟩) (by decide)).elim
    · have hmem : '0' ∈ w.toList := by
        rw [← hsp, hspn]
        exact List.mem_cons_self
      exact (punct_char_not_digitValue10 hw hmem
        (Or.inl ⟨Nat.le_refl _, by decide, rfl⟩) (by decide)).elim
    · have hmem : '\'' ∈ w.toList := by
        rw [← hsp, hspn]
        exact List.mem_cons_self
      exact ((punct_char_ne_quote_apos hw hmem).2 rfl).elim
  · rcases lexeme_natural_token h₁ with ⟨v1, p1, hn1, rfl⟩ | ⟨raw1, v1, p1, hsp1, hn1, rfl⟩ |
      ⟨raw1, v1, p1, hsp1, hn1, rfl⟩ | ⟨raw1, ch1, hc1, hsp1, rfl⟩ <;>
      rcases lexeme_natural_token h₂ with ⟨v2, p2, hn2, rfl⟩ | ⟨raw2, v2, p2, hsp2, hn2, rfl⟩ |
      ⟨raw2, v2, p2, hsp2, hn2, rfl⟩ | ⟨raw2, ch2, hc2, hsp2, rfl⟩
    · obtain ⟨hv, -⟩ := numeral_unique hn1 hn2
      rw [hv]
    · have hx : 'x' ∈ spelling := by
        rw [hsp2]
        exact List.mem_cons_of_mem _ List.mem_cons_self
      exact (numeral10_x_not_mem hn1 hx).elim
    · have hb : 'b' ∈ spelling := by
        rw [hsp2]
        exact List.mem_cons_of_mem _ List.mem_cons_self
      exact (numeral10_b_not_mem hn1 hb).elim
    · obtain ⟨c, rest, d, hspn, hd, -, -⟩ := hn1
      have hce : c = '\'' := char_eq_of_head spelling (by simp only [List.head?_cons, List.cons_append, hspn])
        (by simp only [List.head?_cons, List.cons_append, hsp2])
      subst hce
      exact (digitValue_false_of_toNat_lt (by decide) hd).elim
    · have hx : 'x' ∈ spelling := by
        rw [hsp1]
        exact List.mem_cons_of_mem _ List.mem_cons_self
      exact (numeral10_x_not_mem hn2 hx).elim
    · have hraw : raw1 = raw2 := by
        have h := hsp1.symm.trans hsp2
        simp only [List.cons.injEq] at h
        exact h.2.2
      subst hraw
      obtain ⟨hv, -⟩ := numeral_unique hn1 hn2
      rw [hv]
    · have h := hsp1.symm.trans hsp2
      simp only [List.cons.injEq] at h
      exact absurd (congrArg Char.toNat h.2.1) (by decide)
    · have hc0 : '0' = '\'' := char_eq_of_head spelling (by simp only [List.head?_cons, List.cons_append, hsp1])
        (by simp only [List.head?_cons, List.cons_append, hsp2])
      exact absurd (congrArg Char.toNat hc0) (by decide)
    · have hb : 'b' ∈ spelling := by
        rw [hsp1]
        exact List.mem_cons_of_mem _ List.mem_cons_self
      exact (numeral10_b_not_mem hn2 hb).elim
    · have h := hsp1.symm.trans hsp2
      simp only [List.cons.injEq] at h
      exact absurd (congrArg Char.toNat h.2.1) (by decide)
    · have hraw : raw1 = raw2 := by
        have h := hsp1.symm.trans hsp2
        simp only [List.cons.injEq] at h
        exact h.2.2
      subst hraw
      obtain ⟨hv, -⟩ := numeral_unique hn1 hn2
      rw [hv]
    · have hc0 : '0' = '\'' := char_eq_of_head spelling (by simp only [List.head?_cons, List.cons_append, hsp1])
        (by simp only [List.head?_cons, List.cons_append, hsp2])
      exact absurd (congrArg Char.toNat hc0) (by decide)
    · obtain ⟨c, rest, d, hspn, hd, -, -⟩ := hn2
      have hce : c = '\'' := char_eq_of_head spelling (by simp only [List.head?_cons, List.cons_append, hspn])
        (by simp only [List.head?_cons, List.cons_append, hsp1])
      subst hce
      exact (digitValue_false_of_toNat_lt (by decide) hd).elim
    · have hc0 : '\'' = '0' := char_eq_of_head spelling (by simp only [List.head?_cons, List.cons_append, hsp1])
        (by simp only [List.head?_cons, List.cons_append, hsp2])
      exact absurd (congrArg Char.toNat hc0) (by decide)
    · have hc0 : '\'' = '0' := char_eq_of_head spelling (by simp only [List.head?_cons, List.cons_append, hsp1])
        (by simp only [List.head?_cons, List.cons_append, hsp2])
      exact absurd (congrArg Char.toNat hc0) (by decide)
    · have hraw : raw1 = raw2 := by
        have h := hsp1.symm.trans hsp2
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
        exact List.append_cancel_right h.2
      subst hraw
      rw [characterContent_unique hc1 hc2]
  · rcases lexeme_natural_token h₁ with ⟨v, p, hn, rfl⟩ | ⟨raw, v, p, hsp, hn, rfl⟩ |
      ⟨raw, v, p, hsp, hn, rfl⟩ | ⟨raw, ch, hc, hsp, rfl⟩
    · obtain ⟨wl, wr, x, pl, hl, hr, hx, hsp2⟩ := lexeme_decimal_token h₂
      have hdot : '.' ∈ spelling := by
        rw [hsp2]
        simp only [List.mem_append, List.mem_cons]
        exact Or.inl (Or.inl (Or.inr (Or.inl trivial)))
      exact (numeral10_dot_not_mem hn hdot).elim
    · obtain ⟨wl, wr, x, pl, hl, hr, hx, hsp2⟩ := lexeme_decimal_token h₂
      have hdot : '.' ∈ spelling := by
        rw [hsp2]
        simp only [List.mem_append, List.mem_cons]
        exact Or.inl (Or.inl (Or.inr (Or.inl trivial)))
      rw [hsp] at hdot
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hdot
      rcases hdot with h1 | h1 | h1
      · exact absurd (congrArg Char.toNat h1) (by decide)
      · exact absurd (congrArg Char.toNat h1) (by decide)
      · rcases numeral_chars hn '.' h1 with h2 | ⟨d, hd, -⟩
        · exact absurd (congrArg Char.toNat h2) (by decide)
        · exact absurd (digitValue_toNat_ge hd) (by decide)
    · obtain ⟨wl, wr, x, pl, hl, hr, hx, hsp2⟩ := lexeme_decimal_token h₂
      have hdot : '.' ∈ spelling := by
        rw [hsp2]
        simp only [List.mem_append, List.mem_cons]
        exact Or.inl (Or.inl (Or.inr (Or.inl trivial)))
      rw [hsp] at hdot
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hdot
      rcases hdot with h1 | h1 | h1
      · exact absurd (congrArg Char.toNat h1) (by decide)
      · exact absurd (congrArg Char.toNat h1) (by decide)
      · rcases numeral_chars hn '.' h1 with h2 | ⟨d, hd, -⟩
        · exact absurd (congrArg Char.toNat h2) (by decide)
        · exact absurd (digitValue_toNat_ge hd) (by decide)
    · obtain ⟨wl, wr, x, pl, hl, hr, hx, hsp2⟩ := lexeme_decimal_token h₂
      obtain ⟨cw, restw, d, hspw, hd, -, -⟩ := hl
      have hce : '\'' = cw := char_eq_of_head spelling
        (by simp only [List.head?_cons, List.cons_append, hsp])
        (by simp only [List.head?_cons, List.cons_append, hsp2, hspw])
      subst hce
      exact (digitValue_false_of_toNat_lt (by decide) hd).elim
  · obtain ⟨raw, -, hsp2⟩ := lexeme_string_token h₂
    rcases lexeme_natural_token h₁ with ⟨v, p, hn, rfl⟩ | ⟨raw1, v, p, hsp, hn, rfl⟩ |
      ⟨raw1, v, p, hsp, hn, rfl⟩ | ⟨raw1, ch, hc, hsp, rfl⟩
    · obtain ⟨c, rest, d, hspn, hd, -, -⟩ := hn
      have hce : c = '"' := char_eq_of_head spelling
        (by simp only [List.head?_cons, List.cons_append, hspn])
        (by simp only [List.head?_cons, List.cons_append, hsp2])
      subst hce
      exact (digitValue_false_of_toNat_lt (by decide) hd).elim
    · have hce : '0' = '"' := char_eq_of_head spelling
        (by simp only [List.head?_cons, List.cons_append, hsp])
        (by simp only [List.head?_cons, List.cons_append, hsp2])
      exact absurd (congrArg Char.toNat hce) (by decide)
    · have hce : '0' = '"' := char_eq_of_head spelling
        (by simp only [List.head?_cons, List.cons_append, hsp])
        (by simp only [List.head?_cons, List.cons_append, hsp2])
      exact absurd (congrArg Char.toNat hce) (by decide)
    · have hce : '\'' = '"' := char_eq_of_head spelling
        (by simp only [List.head?_cons, List.cons_append, hsp])
        (by simp only [List.head?_cons, List.cons_append, hsp2])
      exact absurd (congrArg Char.toNat hce) (by decide)
  · obtain ⟨wl, wr, x, pl, hl, hr, hx, hsp⟩ := lexeme_decimal_token h₁
    obtain ⟨-, c, rest, hsp2, hns, -⟩ := lexeme_word_token h₂
    obtain ⟨cw, restw, d, hspw, hd, hdlt, -⟩ := hl
    have hce : cw = c := char_eq_of_head spelling (by simp only [List.head?_cons, List.cons_append, hsp, hspw])
      (by simp only [List.head?_cons, List.cons_append, hsp2])
    subst hce
    exact (nameStart_digitValue10_false hns hd hdlt).elim
  · obtain ⟨-, w, hw, hsp⟩ := lexeme_punctuation_token h₂
    obtain ⟨wl, wr, x, pl, hl, hr, hx, hsp2⟩ := lexeme_decimal_token h₁
    obtain ⟨cw, restw, d, hspw, hd, hdlt, -⟩ := hl
    have hmem : cw ∈ w.toList := by
      rw [← hsp, hsp2, hspw]
      exact List.mem_cons_self
    exact (punct_char_not_digitValue10 hw hmem hd hdlt).elim
  · obtain ⟨wl1, wr1, x1, pl1, hl1, hr1, hx1, hsp1⟩ := lexeme_decimal_token h₁
    rcases lexeme_natural_token h₂ with ⟨v2, p2, hn2, -⟩ | ⟨raw2, v2, p2, hsp2, hn2, -⟩ |
      ⟨raw2, v2, p2, hsp2, hn2, -⟩ | ⟨raw2, ch2, hc2, hsp2, -⟩
    · have hdot : '.' ∈ spelling := by
        rw [hsp1]
        simp only [List.mem_append, List.mem_cons]
        exact Or.inl (Or.inl (Or.inr (Or.inl trivial)))
      exact (numeral10_dot_not_mem hn2 hdot).elim
    · have hdot : '.' ∈ spelling := by
        rw [hsp1]
        simp only [List.mem_append, List.mem_cons]
        exact Or.inl (Or.inl (Or.inr (Or.inl trivial)))
      rw [hsp2] at hdot
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hdot
      rcases hdot with h1 | h1 | h1
      · exact absurd (congrArg Char.toNat h1) (by decide)
      · exact absurd (congrArg Char.toNat h1) (by decide)
      · rcases numeral_chars hn2 '.' h1 with h2 | ⟨d, hd, -⟩
        · exact absurd (congrArg Char.toNat h2) (by decide)
        · exact absurd (digitValue_toNat_ge hd) (by decide)
    · have hdot : '.' ∈ spelling := by
        rw [hsp1]
        simp only [List.mem_append, List.mem_cons]
        exact Or.inl (Or.inl (Or.inr (Or.inl trivial)))
      rw [hsp2] at hdot
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hdot
      rcases hdot with h1 | h1 | h1
      · exact absurd (congrArg Char.toNat h1) (by decide)
      · exact absurd (congrArg Char.toNat h1) (by decide)
      · rcases numeral_chars hn2 '.' h1 with h2 | ⟨d, hd, -⟩
        · exact absurd (congrArg Char.toNat h2) (by decide)
        · exact absurd (digitValue_toNat_ge hd) (by decide)
    · obtain ⟨cw, restw, d, hspw, hd, -, -⟩ := hl1
      have hce : cw = '\'' := char_eq_of_head spelling (by simp only [List.head?_cons, List.cons_append, hsp1, hspw])
        (by simp only [List.head?_cons, List.cons_append, hsp2])
      subst hce
      exact (digitValue_false_of_toNat_lt (by decide) hd).elim
  · rename_i d1 d2
    obtain ⟨w1, f1, p1, e1⟩ := d1
    obtain ⟨w2, f2, p2, e2⟩ := d2
    obtain ⟨wl, wr, x, pl, hl, hr, hx, hsp⟩ := lexeme_decimal_token h₁
    obtain ⟨wl2, wr2, x2, pl2, hl2, hr2, hx2, hsp2⟩ := lexeme_decimal_token h₂
    obtain ⟨hw, hf, hp, he⟩ :=
      decimal_split_unique hl hr hx hl2 hr2 hx2 (hsp.symm.trans hsp2)
    dsimp only at hw hf hp he
    rw [hw, hf, hp, he]
  · obtain ⟨wl, wr, x, pl, hl, hr, hx, hsp⟩ := lexeme_decimal_token h₁
    obtain ⟨raw, -, hsp2⟩ := lexeme_string_token h₂
    obtain ⟨cw, restw, d, hspw, hd, -, -⟩ := hl
    have hce : cw = '"' := char_eq_of_head spelling (by simp only [List.head?_cons, List.cons_append, hsp, hspw])
      (by simp only [List.head?_cons, List.cons_append, hsp2])
    subst hce
    exact (digitValue_false_of_toNat_lt (by decide) hd).elim
  · obtain ⟨-, c, rest, hsp, hns, -⟩ := lexeme_word_token h₂
    obtain ⟨raw, -, hsp2⟩ := lexeme_string_token h₁
    have hce : '"' = c := char_eq_of_head spelling (by simp only [List.head?_cons, List.cons_append, hsp2])
      (by simp only [List.head?_cons, List.cons_append, hsp])
    subst hce
    rcases isNameStart_toNat_ge65_or hns with h1 | h1 | h1 <;> exact absurd h1 (by decide)
  · obtain ⟨-, w, hw, hsp⟩ := lexeme_punctuation_token h₂
    obtain ⟨raw, -, hsp2⟩ := lexeme_string_token h₁
    have hmem : '"' ∈ w.toList := by
      rw [← hsp, hsp2]
      exact List.mem_cons_self
    exact ((punct_char_ne_quote_apos hw hmem).1 rfl).elim
  · rcases lexeme_natural_token h₂ with ⟨v, p, hn, -⟩ | ⟨raw, v, p, hsp2, hn, -⟩ |
      ⟨raw, v, p, hsp2, hn, -⟩ | ⟨raw, ch, hc, hsp2, -⟩
    · obtain ⟨raw1, -, hsp1⟩ := lexeme_string_token h₁
      obtain ⟨c, rest, d, hspn, hd, -, -⟩ := hn
      have hce : '"' = c := char_eq_of_head spelling (by simp only [List.head?_cons, List.cons_append, hsp1])
        (by simp only [List.head?_cons, List.cons_append, hspn])
      subst hce
      exact (digitValue_false_of_toNat_lt (by decide) hd).elim
    · obtain ⟨raw1, -, hsp1⟩ := lexeme_string_token h₁
      have hce : '"' = '0' := char_eq_of_head spelling (by simp only [List.head?_cons, List.cons_append, hsp1])
        (by simp only [List.head?_cons, List.cons_append, hsp2])
      exact absurd (congrArg Char.toNat hce) (by decide)
    · obtain ⟨raw1, -, hsp1⟩ := lexeme_string_token h₁
      have hce : '"' = '0' := char_eq_of_head spelling (by simp only [List.head?_cons, List.cons_append, hsp1])
        (by simp only [List.head?_cons, List.cons_append, hsp2])
      exact absurd (congrArg Char.toNat hce) (by decide)
    · obtain ⟨raw1, -, hsp1⟩ := lexeme_string_token h₁
      have hce : '"' = '\'' := char_eq_of_head spelling (by simp only [List.head?_cons, List.cons_append, hsp1])
        (by simp only [List.head?_cons, List.cons_append, hsp2])
      exact absurd (congrArg Char.toNat hce) (by decide)
  · obtain ⟨wl, wr, x, pl, hl, hr, hx, hsp⟩ := lexeme_decimal_token h₂
    obtain ⟨raw, -, hsp2⟩ := lexeme_string_token h₁
    obtain ⟨cw, restw, d, hspw, hd, -, -⟩ := hl
    have hce : '"' = cw := char_eq_of_head spelling (by simp only [List.head?_cons, List.cons_append, hsp2])
      (by simp only [List.head?_cons, List.cons_append, hsp, hspw])
    subst hce
    exact (digitValue_false_of_toNat_lt (by decide) hd).elim
  · obtain ⟨raw1, hc1, hsp1⟩ := lexeme_string_token h₁
    obtain ⟨raw2, hc2, hsp2⟩ := lexeme_string_token h₂
    have hraw : raw1 = raw2 := by
      have h := hsp1.symm.trans hsp2
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨-, h2⟩ := h
      exact List.append_cancel_right h2
    subst hraw
    rw [stringContent_unique hc1 hc2]

end Gabbro.Core.Text
