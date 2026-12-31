import ReadTokens
/-!
# The desk after the reading of a text

The tokens of the text stand behind those that were there before; everything else is what it was.
-/
open Gab' Spec Lexer

abbrev Tables' := Prog.desk.Tables

/-- The desk without its tokens. -/
def bare (T : Tables') : Tables' := { T with kind := [], start := [], stop := [], line := [], tokens := 0 }

/-- Token `k` of the desk. -/
def tokenOf (T : Tables') (k : Int) : Tok := ⟨T.kind[k]!, T.start[k]!, T.stop[k]!, T.line[k]!⟩

/-- Behind the tokens of `T` stand `ts`. -/
structure Added (T d : Tables') (ts : List Tok) : Prop where
  same : bare d = bare T
  from0 : 0 ≤ T.tokens
  count : d.tokens = T.tokens + ts.length
  old : ∀ k, 0 ≤ k → k < T.tokens → tokenOf d k = tokenOf T k
  new : ∀ (n : Nat) t, ts[n]? = some t → tokenOf d (T.tokens + n) = t
  rest : ∀ k, d.tokens ≤ k → tokenOf d k = tokenOf T k

theorem Added.none {T : Tables'} (h : 0 ≤ T.tokens) : Added T T [] :=
  ⟨rfl, h, by rw [List.length_nil]; omega, fun _ _ _ => rfl, fun _ _ h => (by rw [List.getElem?_nil] at h; cases h), fun _ _ => rfl⟩

theorem Added.bytes {T d : Tables'} {ts : List Tok} (h : Added T d ts) : d.bytes = T.bytes := by
  have g : (bare d).bytes = (bare T).bytes := by rw [h.same]
  exact g

theorem Added.trans {T d e : Tables'} {ts us : List Tok} (h : Added T d ts) (g : Added d e us) : Added T e (ts ++ us) := by
  have h1 := h.from0
  have h2 := h.count
  have h3 := g.count
  refine ⟨g.same.trans h.same, h.from0, by rw [List.length_append]; omega, fun k k0 k1 => (g.old k k0 (by omega)).trans (h.old k k0 k1),
    fun n t hn => ?_, fun k hk => (g.rest k hk).trans (h.rest k (by omega))⟩
  by_cases hl : n < ts.length
  · rw [List.getElem?_append_left hl] at hn
    exact (g.old _ (by omega) (by omega)).trans (h.new n t hn)
  · rw [List.getElem?_append_right (by omega)] at hn
    have h4 := g.new _ t hn
    rwa [show d.tokens + ((n - ts.length : Nat) : Int) = T.tokens + n by omega] at h4

theorem token_wrote (T : Tables') (h0 : 0 ≤ T.tokens) (k i j l : Int) :
    (Prog.lex.token T k i j l).1 = .ok () → Added T (Prog.lex.token T k i j l).2 [⟨k, i, j, l⟩] := by
  unfold Prog.lex.token
  refine body_of (Q := fun y : Except _ Unit × Tables' => y.1 = .ok () → Added T y.2 [⟨k, i, j, l⟩]) ?_
  dsimp only
  rw [wp_ite]; refine ⟨fun _ h => (nomatch h), fun _ => ?_⟩
  rw [wp_ite]; refine ⟨fun _ h => (nomatch h), fun hl _ => ?_⟩
  refine ⟨rfl, h0, rfl, fun k k0 k1 => ?_, fun n t hn => ?_, fun k (hk : T.tokens + 1 ≤ k) => ?_⟩
  rotate_left 2
  · unfold tokenOf
    dsimp only
    rw [set_other _ _ h0 (by omega) (by omega), set_other _ _ h0 (by omega) (by omega), set_other _ _ h0 (by omega) (by omega),
      set_other _ _ h0 (by omega) (by omega)]
  · unfold tokenOf
    dsimp only
    rw [set_other _ _ h0 k0 (by omega), set_other _ _ h0 k0 (by omega), set_other _ _ h0 k0 (by omega), set_other _ _ h0 k0 (by omega)]
  · cases n with
    | succ n => rw [List.getElem?_cons_succ, List.getElem?_nil] at hn; cases hn
    | zero =>
      cases hn
      unfold tokenOf
      dsimp only
      rw [show T.tokens + ((0 : Nat) : Int) = T.tokens by omega, set_same _ _ h0 (by omega), set_same _ _ h0 (by omega),
        set_same _ _ h0 (by omega), set_same _ _ h0 (by omega)]

section
variable {b : Int → Int} {e : Int}

theorem Lexer.Quoted.before {q i j : Int} (h : Quoted b e q i j) : i < j ∧ j ≤ e := by
  induction h with
  | stop => omega
  | plain => omega
  | escaped => omega

theorem quoted_eq (T : Tables') (i e : Int) {j : Int} :
    Prog.lex.quoted T i e = .ok j → Quoted (letterAt T.bytes e) e (letterAt T.bytes e i) (i + 1) j := by
  unfold Prog.lex.quoted
  simp only [letter_eq]
  generalize letterAt T.bytes e = b
  refine body_of (Q := fun y : Except _ Int => y = .ok j → Quoted b e (b i) (i + 1) j) ?_
  let I := fun k : Int => ∀ j, Quoted b e (b i) k j → Quoted b e (b i) (i + 1) j
  refine next_of I (loop_wp I (fun _ h => h) ?_ fun _ h _ => h) fun _ _ h => nomatch h
  intro k hk hc
  have hc := of_decide_eq_true hc
  rw [wp_ite]; refine ⟨fun h1 h2 => ?_, fun h1 => ?_⟩
  · cases h2; exact hk _ (.stop hc h1)
  rw [wp_ite]; refine ⟨fun _ h => (nomatch h), fun h2 => ?_⟩
  refine next_of (fun m => (∀ j, Quoted b e (b i) (m + 1) j → Quoted b e (b i) (i + 1) j) ∧ k ≤ m) ?_ fun m hm => ⟨hm.1, by omega⟩
  rw [wp_ite]; refine ⟨fun h3 => ?_, fun h3 => ⟨fun j h => hk j (.plain hc h1 h2 h3 h), Int.le_refl _⟩⟩
  rw [wp_ite]; refine ⟨fun _ h => (nomatch h), fun h4 => ⟨fun j h => ?_, by omega⟩⟩
  have h5 := h.before
  rw [show k + 1 + 1 = k + 2 by omega] at h h5
  exact hk j (.escaped (by omega) h1 h3 h4 h)

theorem run_eq {P : Int → Prop} {c : Int → Bool} (hc : ∀ i, c i = true ↔ i < e ∧ P (b i)) {i : Int} (h : i ≤ e) :
    Run b e P i (Gab'.while i (fun i => e - i) c fun i => i + 1) := by
  refine while_wp (fun j => i ≤ j ∧ j ≤ e ∧ ∀ k, i ≤ k → k < j → P (b k)) ⟨Int.le_refl _, h, fun k h1 h2 => by omega⟩ ?_ ?_
  · intro j ⟨h1, h2, h3⟩ h4
    obtain ⟨h5, h6⟩ := (hc j).mp h4
    refine ⟨⟨by omega, by omega, fun k h7 h8 => ?_⟩, by omega⟩
    by_cases h9 : k = j
    · rw [h9]; exact h6
    · exact h3 k h7 (by omega)
  · intro j ⟨h1, h2, h3⟩ h4
    exact ⟨h1, h2, h3, fun h5 h6 => by rw [(hc j).mpr ⟨h5, h6⟩] at h4; cases h4⟩

theorem ends_add {a i j : Int} (h1 : a ≤ i) (h2 : i ≤ j) : ends b a j = ends b a i + ends b i j := by
  obtain ⟨n, hn⟩ : ∃ n : Nat, n = (j - i).toNat := ⟨_, rfl⟩
  induction n generalizing j with
  | zero =>
    have : j = i := by omega
    subst this
    unfold ends
    rw [show (j - j).toNat = 0 by omega]; exact (Int.add_zero _).symm
  | succ n ih =>
    have h3 := ih (j := j - 1) (by omega) (by omega)
    have step : ∀ x, x ≤ j - 1 → ends b x j = ends b x (j - 1) + if b (j - 1) = 10 then 1 else 0 := fun x hx => by
      unfold ends
      rw [show (j - x).toNat = (j - 1 - x).toNat + 1 by omega, List.range_succ, List.filter_append, List.length_append,
        List.filter_cons, List.filter_nil, show x + ((j - 1 - x).toNat : Int) = j - 1 by omega]
      split
      · next h => rw [ite_eq_left (of_decide_eq_true h)]; rfl
      · next h => rw [ite_eq_right (fun k => h (decide_eq_true k))]; rfl
    rw [step a (by omega), step i (by omega)]; omega

theorem ends_none {i j : Int} (h : ∀ k, i ≤ k → k < j → b k ≠ 10) : ends b i j = 0 := by
  unfold ends
  rw [List.filter_eq_nil_iff.mpr fun n hn => ?_]
  · rfl
  · have h1 := List.mem_range.mp hn
    rw [decide_eq_true_iff]; exact h _ (by omega) (by omega)

theorem Lexer.Quoted.line {q i j : Int} (hq : q ≠ 10) (h : Quoted b e q i j) : ∀ k, i ≤ k → k < j → b k ≠ 10 := by
  induction h with
  | @stop i _ h => intro k h1 h2; rw [show k = i by omega, h]; exact hq
  | @plain i j _ _ h _ _ ih =>
    intro k h1 h2
    by_cases h3 : k = i
    · rw [h3]; exact h
    · exact ih k (by omega) h2
  | @escaped i j _ _ h g _ ih =>
    intro k h1 h2
    by_cases h3 : k = i
    · rw [h3, h]; decide
    by_cases h4 : k = i + 1
    · rw [h4]; exact g
    · exact ih k (by omega) h2

theorem Lexer.Spells.line : ∀ {s : List Char} {i : Int} (_ : ∀ c ∈ s, c ≠ '\n') (_ : Spells b i s), ∀ k, i ≤ k → k < i + s.length → b k ≠ 10
  | [], i, _, _ => fun k h1 h2 => by rw [List.length_nil] at h2; omega
  | c :: cs, i, h, ⟨h1, h2⟩ => fun k h3 h4 => by
    rw [List.length_cons] at h4
    by_cases h5 : k = i
    · rw [h5, h1]
      intro h6
      exact h c (List.mem_cons_self ..) (Char.toNat_inj.mp (by show c.toNat = 10; omega))
    · exact Spells.line (fun c hc => h c (List.mem_cons_of_mem _ hc)) h2 k (by omega) (by omega)

theorem Lexer.Spells.inside (hb : ∀ k, e ≤ k → b k = 0) : ∀ {s : List Char} {i : Int} (_ : ∀ c ∈ s, c ≠ '\x00') (_ : Spells b i s) (_ : i ≤ e),
    i + s.length ≤ e
  | [], i, _, _, h => by rw [List.length_nil]; omega
  | c :: cs, i, h, ⟨h1, h2⟩, h3 => by
    rw [List.length_cons]
    have h4 : i < e := Classical.byContradiction fun h5 => by
      rw [hb i (by omega)] at h1
      exact h c (List.mem_cons_self ..) (Char.toNat_inj.mp (by show c.toNat = 0; omega))
    have h6 := Spells.inside hb (fun c hc => h c (List.mem_cons_of_mem _ hc)) h2 (by omega)
    omega
end
