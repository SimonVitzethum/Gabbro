import WriteTokens
/-!
# The reading of a text gives the tokens of the text
-/
open Gab' Spec Lexer

theorem letterAt_end (B : List Int) (e k : Int) (h : e ≤ k) : letterAt B e k = 0 := by
  unfold letterAt; rw [ite_eq_left (.inl h)]

/-- The kind that the reading makes from the letters of a sign. -/
theorem sign_code {b : Int → Int} {i : Int} : ∀ {s : List Char} (_ : s.length ≤ 3) (_ : s ≠ []) (_ : Spells b i s),
    (if (s.length : Int) = 3 then (if (s.length : Int) ≥ 2 then b i + 256 * b (i + 1) else b i) + 65536 * b (i + 2)
      else if (s.length : Int) ≥ 2 then b i + 256 * b (i + 1) else b i) = Grammar.code s
  | [], _, h, _ => absurd rfl h
  | [c], _, _, ⟨h1, _⟩ => by
    rw [ite_eq_right (by simp only [List.length_cons, List.length_nil]; omega : ¬ (([c].length : Nat) : Int) = 3), ite_eq_right (by simp only [List.length_cons, List.length_nil]; omega : ¬ (([c].length : Nat) : Int) ≥ 2)]
    simp only [Grammar.code]; omega
  | [c, d], _, _, ⟨h1, h2, _⟩ => by
    rw [ite_eq_right (by simp only [List.length_cons, List.length_nil]; omega : ¬ (([c, d].length : Nat) : Int) = 3), ite_eq_left (by simp only [List.length_cons, List.length_nil]; omega : (([c, d].length : Nat) : Int) ≥ 2)]
    simp only [Grammar.code]; omega
  | [c, d, f], _, _, ⟨h1, h2, h3, _⟩ => by
    rw [ite_eq_left (by simp only [List.length_cons, List.length_nil]; omega : (([c, d, f].length : Nat) : Int) = 3), ite_eq_left (by simp only [List.length_cons, List.length_nil]; omega : (([c, d, f].length : Nat) : Int) ≥ 2)]
    rw [show i + 1 + 1 = i + 2 by omega] at h3
    simp only [Grammar.code]; omega
  | _ :: _ :: _ :: _ :: _, h, _, _ => by simp only [List.length_cons] at h; omega

theorem ends_one (b : Int → Int) (i : Int) : ends b i (i + 1) = if b i = 10 then 1 else 0 := by
  by_cases h : b i = 10
  · rw [ite_eq_left h]; unfold ends
    rw [show (i + 1 - i).toNat = 1 by omega, show List.range 1 = [0] from rfl, List.filter_cons_of_pos (by
      rw [show i + ((0 : Nat) : Int) = i by omega]; exact decide_eq_true h)]; rfl
  · rw [ite_eq_right h]; exact ends_none fun k h1 h2 => by rw [show k = i by omega]; exact h

theorem ends_le (b : Int → Int) {i j : Int} (h : i ≤ j) : ends b i j ≤ j - i := by
  unfold ends
  have h1 := List.length_filter_le (fun n : Nat => decide (b (i + n) = 10)) (List.range (j - i).toNat)
  rw [List.length_range] at h1; omega

theorem quote_kind_eq (c : Int) : Prog.lex.quote_kind c = if c = 34 then Prog.desk.STRING else Prog.desk.LETTER := by
  unfold Prog.lex.quote_kind
  refine body_of (Q := fun y => y = if c = 34 then Prog.desk.STRING else Prog.desk.LETTER) ?_
  rw [wp_ite]; exact ⟨fun h => by rw [ite_eq_left h]; exact rfl, fun h => by rw [ite_eq_right h]; exact rfl⟩

/-- **The tokens of a text.** If the reading ends well, they stand behind those that were there. -/
theorem read_lexed (T : Tables') (h0 : 0 ≤ T.tokens) {a e : Int} (ha : 0 ≤ a) (hae : a ≤ e) (he : e ≤ Prog.desk.BYTES) :
    (Prog.lex.read T a e).1 = .ok () → ∃ ts, LexAt (letterAt T.bytes e) e a a ts ∧ Added T (Prog.lex.read T a e).2 ts := by
  have hw := fun (d : Tables') (hd : d.bytes = T.bytes) (i j : Int) (h1 : 0 ≤ i) (h2 : i ≤ j) (h3 : j ≤ e) =>
    (word_kind_eq d h1 h2 h3 he).trans (by rw [hd])
  have hq := fun (d : Tables') (hd : d.bytes = T.bytes) (i j : Int) (h : Prog.lex.quoted d i e = .ok j) => hd ▸ quoted_eq d i e h
  have hl := fun (d : Tables') (hd : d.bytes = T.bytes) (i : Int) => (letter_eq d i e).trans (by rw [hd])
  have ht := token_wrote
  have hs := sign_longest (letterAt T.bytes e)
  have hz := letterAt_end T.bytes e
  unfold Prog.lex.read
  obtain ⟨token, hf⟩ : ∃ f, f = Prog.lex.token := ⟨_, rfl⟩
  rw [← hf] at ht ⊢; clear hf
  obtain ⟨quoted, hf⟩ : ∃ f, f = Prog.lex.quoted := ⟨_, rfl⟩
  rw [← hf] at hq ⊢; clear hf
  obtain ⟨word, hf⟩ : ∃ f, f = Prog.lex.word_kind := ⟨_, rfl⟩
  rw [← hf] at hw ⊢; clear hf
  obtain ⟨letter, hf⟩ : ∃ f, f = Prog.lex.letter := ⟨_, rfl⟩
  rw [← hf] at hl ⊢; clear hf
  obtain ⟨sign, hf⟩ : ∃ f, f = Prog.lex.sign := ⟨_, rfl⟩
  rw [← hf] at hs ⊢; clear hf
  generalize letterAt T.bytes e = b at *
  refine body_of (Q := fun y : Except _ Unit × Tables' => y.1 = .ok () → ∃ ts, LexAt b e a a ts ∧ Added T y.2 ts) ?_
  dsimp only
  let J := fun (l i : Int) (d : Tables') => a ≤ i ∧ i ≤ e ∧ l = 1 + ends b a i ∧ ∃ ts, Added T d ts ∧ ∀ us, LexAt b e a i us → LexAt b e a a (ts ++ us)
  let I := fun y : Int × Int × Tables' => J y.1 y.2.1 y.2.2
  have start : J 1 a T := ⟨Int.le_refl _, hae, by rw [ends_none fun k h1 h2 => by omega]; rfl, [], .none h0, fun _ h => h⟩
  -- One step over what stands between tokens, and one over a token.
  have skip : ∀ {l i j : Int} {d : Tables'}, J l i d → Between b e i j → j ≤ e → J (l + ends b i j) j d := by
    intro l i j d ⟨h1, h2, h3, ts, h4, h5⟩ hb hj
    have hij : i ≤ j := by cases hb with | blank => omega | comment _ _ _ h => exact h.1
    exact ⟨by omega, hj, by rw [ends_add h1 hij]; omega, ts, h4, fun us hu => h5 us (.skip hb hu)⟩
  have more : ∀ {l i j k : Int} {d : Tables'}, J l i d → TokAt b e i k j → i ≤ j → j ≤ e → ends b i j = 0 →
      (token d k i j l).1 = .ok () → J l j (token d k i j l).2 := by
    intro l i j k d ⟨h1, h2, h3, ts, h4, h5⟩ hk hij hj hn ho
    have h6 := ht d (by have := h4.count; omega) k i j l ho
    refine ⟨by omega, hj, by rw [ends_add h1 hij]; omega, _, h4.trans h6, fun us hu => ?_⟩
    rw [List.append_assoc]
    subst h3
    exact h5 _ (.tok hk hu)
  refine next_of (fun y => I y ∧ e ≤ y.2.1) (loop_wp I start ?_ fun _ h k => ⟨h, Int.not_lt.mp (of_decide_eq_false k)⟩)
    fun ⟨l, i, d⟩ ⟨⟨h1, h2, h3, ts, h4, h5⟩, h6⟩ _ => ⟨ts, by have := h5 [] (.stop h6); rwa [List.append_nil] at this, h4⟩
  intro ⟨l, i, d⟩ hJ hc
  have hc : i < e := of_decide_eq_true hc
  have hJ : J l i d := hJ
  have hi : 0 ≤ i := Int.le_trans ha hJ.1
  have hd : d.bytes = T.bytes := by obtain ⟨_, _, _, _, h, _⟩ := hJ; exact h.bytes
  have hl := hl d hd
  dsimp only
  simp only [hl, quote_kind_eq]
  have hm : (if b i = 10 ∧ l < 1 <<< 31 then l + 1 else l) = l + ends b i (i + 1) := by
    rw [ends_one]
    have h1 : l < 1 <<< 31 := by
      obtain ⟨h1, h2, h3, _⟩ := hJ
      have h4 := ends_le b h1
      have h5 : Prog.desk.BYTES + 1 < 1 <<< 31 := by decide
      omega
    by_cases h2 : b i = 10
    · rw [ite_eq_left ⟨h2, h1⟩, ite_eq_left h2]
    · rw [ite_eq_right (fun h => h2 h.1), ite_eq_right h2, Int.add_zero]
  rw [hm]
  rw [wp_ite]; refine ⟨fun h1 => ⟨skip (j := i + 1) hJ (.blank hc h1) (by omega), by dsimp only; omega⟩, fun h1 => ?_⟩
  have hn : ends b i (i + 1) = 0 := by rw [ends_one, ite_eq_right (fun h => h1 (.inr (.inl h)))]
  rw [hn, Int.add_zero]
  rw [wp_ite]; refine ⟨fun h2 => ?_, fun h2 => ?_⟩
  · have hr := run_eq (b := b) (e := e) (P := (· ≠ 10)) (c := fun i => dec (i < e ∧ b i ≠ 10)) (fun i => decide_eq_true_iff) (Int.le_of_lt hc)
    generalize Gab'.while i _ _ _ = j at hr ⊢
    rw [wp_ite]; refine ⟨fun _ h => (nomatch h), fun h3 => ?_⟩
    have h4 := skip hJ (.comment hc h2.1 h2.2 hr) hr.2.1
    rw [ends_none hr.2.2.1, Int.add_zero] at h4
    exact ⟨h4, by have := hr.1; dsimp only; omega⟩
  have hr := run_eq (b := b) (e := e) (P := fun c => Letter c ∨ Digit c)
    (c := fun i => dec (i < e ∧ (Prog.lex.is_letter (b i) = true ∨ Prog.lex.is_digit (b i) = true)))
    (fun i => by rw [decide_eq_true_iff, is_letter_eq, is_digit_eq]) (Int.le_of_lt hc)
  generalize Gab'.while i _ _ _ = j at hr ⊢
  have hj : ends b i j = 0 := ends_none fun k k1 k2 => by
    have := hr.2.2.1 k k1 k2
    unfold Letter Digit at this
    omega
  rw [wp_ite]; refine ⟨fun h3 => ?_, fun h3 => ?_⟩
  · rw [wp_ite]; refine ⟨fun _ h => (nomatch h), fun h4 => ?_⟩
    rw [hw d hd i j hi hr.1 hr.2.1]
    rw [wp_must]; refine ⟨fun _ _ h => (nomatch h), fun _ h5 => ?_⟩
    exact ⟨more hJ (.word hc ((is_letter_eq _).mp h3) hr) hr.1 hr.2.1 hj h5, by have := hr.1; dsimp only; omega⟩
  rw [wp_ite]; refine ⟨fun h3 => ?_, fun h3 => ?_⟩
  · rw [wp_ite]; refine ⟨fun _ h => (nomatch h), fun h4 => ?_⟩
    rw [wp_must]; refine ⟨fun _ _ h => (nomatch h), fun _ h5 => ?_⟩
    exact ⟨more hJ (.number hc ((is_digit_eq _).mp h3) hr) hr.1 hr.2.1 hj h5, by have := hr.1; dsimp only; omega⟩
  clear hr hj
  rw [wp_ite]; refine ⟨fun h4 => ?_, fun h4 => ?_⟩
  · rw [wp_must]; refine ⟨fun _ _ h => (nomatch h), fun j h5 => ?_⟩
    have h6 := hq d hd i j h5
    have h7 := h6.before
    have h8 : ends b i j = 0 := by
      rw [ends_add (Int.le_of_lt (Int.lt_succ i)) (by omega : i + 1 ≤ j), hn, ends_none (h6.line (by omega))]; rfl
    rw [wp_must]; refine ⟨fun _ _ h => (nomatch h), fun _ h9 => ?_⟩
    refine ⟨more (j := j) hJ ?_ (by omega) h7.2 h8 h9, by dsimp only; omega⟩
    by_cases h10 : b i = 34
    · rw [ite_eq_left h10]; rw [h10] at h6; exact .string hc h10 h6
    · have h11 : b i = 39 := h4.resolve_left h10
      rw [ite_eq_right h10]; rw [h11] at h6; exact .letter hc h11 h6
  have hs := hs i
  generalize sign (b i) (b (i + 1)) (b (i + 2)) = n at hs ⊢
  rw [wp_ite]; refine ⟨fun _ h => (nomatch h), fun h5 => ?_⟩
  obtain ⟨h6, h7⟩ := not_or.mp h5
  cases hs with
  | inl hs => exact absurd hs.1 h6
  | inr hs =>
    obtain ⟨s, s1, s2, s3, s4⟩ := hs
    subst s2
    have s5 : s.length ≤ 3 ∧ s ≠ [] ∧ ∀ c ∈ s, c ≠ '\n' := (by decide : ∀ s ∈ signs, s.length ≤ 3 ∧ s ≠ [] ∧ ∀ c ∈ s, c ≠ '\n') s s1
    rw [sign_code s5.1 s5.2.1 s3]
    rw [wp_must]; refine ⟨fun _ _ h => (nomatch h), fun _ h9 => ?_⟩
    exact ⟨more (j := i + s.length) hJ (.sign hc s1 s3 s4 h2) (by omega) (by omega) (ends_none (s3.line s5.2.2)) h9, by dsimp only; omega⟩

#print axioms read_lexed
