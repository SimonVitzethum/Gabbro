module

public import Core.Trusted.Proofs.Decl.LexedAtUnique
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Text

open Gabbro.Core.Ref

/-
  No spelling is both semantic and trivia, and a text lexes to one sequence of semantic
  tokens; hence `SameTokens` is transitive.
-/

theorem punct_toList_ne_nil {w : String} (hw : w ∈ punctuation) : w.toList ≠ [] := by
  simp only [punctuation, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;>
    simp only [String.reduceToList] <;> exact List.cons_ne_nil _ _

theorem punct_eq_slash_of_head {w : String} (hw : w ∈ punctuation)
    (hhead : w.toList.head? = some '/') : w = "/" := by
  simp only [punctuation, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;>
    simp only [String.reduceToList, List.head?_cons] at hhead <;>
    first | rfl | exact absurd (congrArg Char.toNat (Option.some.inj hhead)) (by decide)

theorem punct_char_not_isSpace {w : String} (hw : w ∈ punctuation) {c : Char}
    (hc : c ∈ w.toList) : ¬ isSpace c := by
  simp only [punctuation, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;>
    simp only [String.reduceToList, List.mem_cons, List.not_mem_nil, or_false] at hc <;>
    (first | (rcases hc with rfl | rfl | rfl) | (rcases hc with rfl | rfl) |
      (rcases hc with rfl)) <;>
    simp only [isSpace, List.mem_cons, List.not_mem_nil, or_false] <;>
    rintro (h1 | h1 | h1 | h1) <;> exact absurd (congrArg Char.toNat h1) (by decide)

theorem isSpace_not_nameStart {c : Char} (hm : isSpace c) (hns : isNameStart c) : False := by
  simp only [isSpace, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl <;>
    rcases isNameStart_toNat_ge65_or hns with h1 | h1 | h1 <;> exact absurd h1 (by decide)

theorem isSpace_not_digitValue {c : Char} {d : Nat} (hm : isSpace c)
    (hd : digitValue c d) : False := by
  have hge := digitValue_toNat_ge hd
  simp only [isSpace, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl <;> exact absurd hge (by decide)

theorem semantic_whitespace_false {sp : List Char} {t : Token}
    (h1 : Lexeme sp (.semantic t)) (hall : ∀ c ∈ sp, isSpace c) : False := by
  cases t with
  | word wt =>
    obtain ⟨-, c, rest, hsp, hns, -⟩ := lexeme_word_token h1
    exact isSpace_not_nameStart (hall c (by rw [hsp]; exact List.mem_cons_self)) hns
  | punctuation wt =>
    obtain ⟨-, w, hw, hsp⟩ := lexeme_punctuation_token h1
    have hspne : sp ≠ [] := by rw [hsp]; exact punct_toList_ne_nil hw
    obtain ⟨c, rest, hspc⟩ := List.exists_cons_of_ne_nil hspne
    exact punct_char_not_isSpace hw (by rw [← hsp, hspc]; exact List.mem_cons_self)
      (hall c (by rw [hspc]; exact List.mem_cons_self))
  | natural n =>
    rcases lexeme_natural_token h1 with ⟨v, p, hn, -⟩ | ⟨raw, v, p, hsp, hn, -⟩ |
      ⟨raw, v, p, hsp, hn, -⟩ | ⟨raw, ch, hc, hsp, -⟩
    · obtain ⟨c, rest, d, hspn, hd, -, -⟩ := hn
      exact isSpace_not_digitValue (hall c (by rw [hspn]; exact List.mem_cons_self)) hd
    · have hm := hall '0' (by rw [hsp]; exact List.mem_cons_self)
      simp only [isSpace, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h1 | h1 | h1 | h1 <;> exact absurd (congrArg Char.toNat h1) (by decide)
    · have hm := hall '0' (by rw [hsp]; exact List.mem_cons_self)
      simp only [isSpace, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h1 | h1 | h1 | h1 <;> exact absurd (congrArg Char.toNat h1) (by decide)
    · have hm := hall '\'' (by rw [hsp]; exact List.mem_cons_self)
      simp only [isSpace, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with h1 | h1 | h1 | h1 <;> exact absurd (congrArg Char.toNat h1) (by decide)
  | decimal d =>
    obtain ⟨wl, wr, x, pl, hl, hr, hx, hsp⟩ := lexeme_decimal_token h1
    obtain ⟨c, rest, dd, hspw, hd, -, -⟩ := hl
    exact isSpace_not_digitValue (hall c (by rw [hsp, hspw]; exact List.mem_cons_self)) hd
  | string t =>
    obtain ⟨raw, hc, hsp⟩ := lexeme_string_token h1
    have hm := hall '"' (by rw [hsp]; exact List.mem_cons_self)
    simp only [isSpace, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h1 | h1 | h1 | h1 <;> exact absurd (congrArg Char.toNat h1) (by decide)

theorem semantic_slash_false {sp : List Char} {t : Token}
    (h1 : Lexeme sp (.semantic t)) (hhead : sp.head? = some '/') (hlen : 2 ≤ sp.length) :
    False := by
  cases t with
  | word wt =>
    obtain ⟨-, c, rest, hsp, hns, -⟩ := lexeme_word_token h1
    have hc : c = '/' := char_eq_of_head sp (by simp only [List.head?_cons, List.cons_append, hsp]) hhead
    subst hc
    rcases isNameStart_toNat_ge65_or hns with h1 | h1 | h1 <;> exact absurd h1 (by decide)
  | punctuation wt =>
    obtain ⟨-, w, hw, hsp⟩ := lexeme_punctuation_token h1
    have hw2 : w = "/" := punct_eq_slash_of_head hw (by rw [← hsp]; exact hhead)
    subst hw2
    simp only [hsp, String.reduceToList, List.length_cons, List.length_nil] at hlen
    exact absurd hlen (by decide)
  | natural n =>
    rcases lexeme_natural_token h1 with ⟨v, p, hn, -⟩ | ⟨raw, v, p, hsp, hn, -⟩ |
      ⟨raw, v, p, hsp, hn, -⟩ | ⟨raw, ch, hc, hsp, -⟩
    · obtain ⟨c, rest, d, hspn, hd, -, -⟩ := hn
      have hce : c = '/' := char_eq_of_head sp (by simp only [List.head?_cons, List.cons_append, hspn]) hhead
      subst hce
      exact absurd (digitValue_toNat_ge hd) (by decide)
    · have hc : '0' = '/' := char_eq_of_head sp (by simp only [List.head?_cons, List.cons_append, hsp]) hhead
      exact absurd (congrArg Char.toNat hc) (by decide)
    · have hc : '0' = '/' := char_eq_of_head sp (by simp only [List.head?_cons, List.cons_append, hsp]) hhead
      exact absurd (congrArg Char.toNat hc) (by decide)
    · have hc : '\'' = '/' := char_eq_of_head sp (by simp only [List.head?_cons, List.cons_append, hsp]) hhead
      exact absurd (congrArg Char.toNat hc) (by decide)
  | decimal d =>
    obtain ⟨wl, wr, x, pl, hl, hr, hx, hsp⟩ := lexeme_decimal_token h1
    obtain ⟨cw, restw, dd, hspw, hd, -, -⟩ := hl
    have hce : cw = '/' := char_eq_of_head sp (by simp only [List.head?_cons, List.cons_append, hsp, hspw]) hhead
    subst hce
    exact absurd (digitValue_toNat_ge hd) (by decide)
  | string t =>
    obtain ⟨raw, hc, hsp⟩ := lexeme_string_token h1
    have hce : '"' = '/' := char_eq_of_head sp (by simp only [List.head?_cons, List.cons_append, hsp]) hhead
    exact absurd (congrArg Char.toNat hce) (by decide)

theorem lexeme_semantic_trivia_disjoint {sp : List Char} {t : Token} {k : Trivia}
    (h1 : Lexeme sp (.semantic t)) (h2 : Lexeme sp (.trivia k)) : False := by
  cases h2 with
  | whitespace hhead htail =>
    refine semantic_whitespace_false h1 ?_
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | hc
    · exact hhead
    · exact htail c hc
  | line _ _ =>
    exact semantic_slash_false h1 rfl (by simp only [List.length_cons]; exact Nat.le_add_left 2 _)
  | doc _ _ =>
    exact semantic_slash_false h1 rfl (by simp only [List.length_cons]; exact Nat.le_add_left 2 _)
  | extendedLine _ =>
    exact semantic_slash_false h1 rfl (by simp only [List.length_cons]; exact Nat.le_add_left 2 _)
  | block _ =>
    exact semantic_slash_false h1 rfl (by
      simp only [List.length_append, List.length_cons, List.length_nil]
      exact Nat.le_add_right 2 _)

theorem LexedAt.inversion {start : Nat} {text : RawText} {pieces : List Piece}
    (h : LexedAt start text pieces) :
    (text = [] ∧ pieces = []) ∨
    ∃ spelling kind rest tail, text = spelling ++ rest ∧ spelling ≠ [] ∧
      Lexeme spelling kind ∧ Maximal spelling rest ∧ Boundary spelling rest kind ∧
      LexedAt (start + spelling.length) rest tail ∧ pieces = ⟨start, spelling, kind⟩ :: tail := by
  cases h with
  | endOfText _ => exact Or.inl ⟨rfl, rfl⟩
  | next hne hlex hmax hbnd htail =>
    exact Or.inr ⟨_, _, _, _, rfl, hne, hlex, hmax, hbnd, htail, rfl⟩

theorem LexedAt.tokensOf_unique {start : Nat} {text : RawText} {pieces₁ pieces₂ : List Piece}
    (h₁ : LexedAt start text pieces₁) (h₂ : LexedAt start text pieces₂) :
    tokensOf pieces₁ = tokensOf pieces₂ := by
  induction hlen : text.length using Nat.strong_induction_on
      generalizing start text pieces₁ pieces₂ with
  | _ n ihlen =>
    obtain (⟨htext1, rfl⟩ | ⟨sp1, k1, r1, p1, heq1, hne1, hlex1, hmax1, hbnd1, htail1, rfl⟩) :=
      LexedAt.inversion h₁
    · obtain (⟨htext, rfl⟩ | ⟨sp2, k2, r2, p2, heq2, hne2, -, -, -, -, -⟩) := LexedAt.inversion h₂
      · rfl
      · cases sp2 with
        | nil => exact absurd rfl hne2
        | cons a rest =>
          have hlen2 := congrArg List.length heq2
          simp only [htext1, List.length_append, List.length_cons, List.length_nil] at hlen2
          exact absurd (Nat.add_eq_zero_iff.mp hlen2.symm).1 (Nat.succ_ne_zero _)
    · obtain (⟨htext, -⟩ | ⟨sp2, k2, r2, p2, heq2, hne2, hlex2, hmax2, hbnd2, htail2, rfl⟩) :=
        LexedAt.inversion h₂
      · have hlen0 : text.length = sp1.length + r1.length := by
          rw [heq1, List.length_append]
        rw [htext] at hlen0
        cases sp1 with
        | nil => exact absurd rfl hne1
        | cons a rest =>
          simp only [List.length_cons] at hlen0
          exact absurd (Nat.add_eq_zero_iff.mp hlen0.symm).1 (Nat.succ_ne_zero _)
      · have hlenEq : sp1.length = sp2.length :=
          Nat.le_antisymm (hmax2 sp1 r1 k1 (heq2.symm.trans heq1) hlex1)
            (hmax1 sp2 r2 k2 (heq1.symm.trans heq2) hlex2)
        have hsp : sp1 = sp2 := by
          have htake := congrArg (List.take sp1.length) (heq1.symm.trans heq2)
          rw [List.take_left] at htake
          have h2take : (sp2 ++ r2).take sp1.length = sp2 := by
            rw [hlenEq]
            exact List.take_left
          rw [h2take] at htake
          exact htake
        subst hsp
        have hrest : r1 = r2 := List.append_cancel_left (heq1.symm.trans heq2)
        subst hrest
        have hlt : r1.length < n := by
          rw [← hlen, heq1, List.length_append]
          exact Nat.lt_add_of_pos_left (List.length_pos_iff.mpr hne1)
        have ih := ihlen r1.length hlt htail1 htail2 rfl
        cases k1 <;> cases k2
        · have ht : _ = _ := lexeme_semantic_unique hlex1 hlex2
          subst ht
          show _ :: tokensOf p1 = _ :: tokensOf p2
          rw [ih]
        · exact (lexeme_semantic_trivia_disjoint hlex1 hlex2).elim
        · exact (lexeme_semantic_trivia_disjoint hlex2 hlex1).elim
        · show tokensOf p1 = tokensOf p2
          exact ih

end Gabbro.Core.Text

namespace Gabbro.Core.Ref

open Gabbro.Core.Text

/-- `SameTokens` is transitive: two texts tokenising to the same semantic tokens as an
    intermediate text tokenise alike (the semantic reading of a text is unique). -/
theorem SameTokens.trans {a b c : RawText} (h₁ : SameTokens a b) (h₂ : SameTokens b c) :
    SameTokens a c := by
  obtain ⟨pa, pb, ha, hb, ht1⟩ := h₁
  obtain ⟨pb', pc, hb', hc, ht2⟩ := h₂
  have htok : tokensOf pb = tokensOf pb' := Gabbro.Core.Text.LexedAt.tokensOf_unique hb hb'
  exact ⟨pa, pc, ha, hc, ht1.trans (htok.trans ht2)⟩

end Gabbro.Core.Ref
