import Lexer
import Order
/-!
# The tokens on the desk are those of the text
-/
open Gab' Spec Lexer

/-- The letter at place `i` of a text that ends at `e`; 0 behind the end. -/
def letterAt (B : List Int) (e i : Int) : Int := if i ≥ e ∨ i ≥ Prog.desk.BYTES then 0 else B[i]!

theorem letter_eq (T : Prog.desk.Tables) (i e : Int) : Prog.lex.letter T i e = letterAt T.bytes e i := by
  unfold Prog.lex.letter
  refine body_of (Q := fun y => y = letterAt T.bytes e i) ?_
  unfold letterAt
  rw [wp_ite]; exact ⟨fun h => by rw [ite_eq_left h]; exact rfl, fun h => by rw [ite_eq_right h]; exact rfl⟩

theorem is_letter_eq (c : Int) : Prog.lex.is_letter c = true ↔ Letter c := by
  unfold Prog.lex.is_letter
  refine body_of (Q := fun y => y = true ↔ Letter c) ?_
  show decide _ = true ↔ _
  rw [decide_eq_true_iff]; unfold Letter; omega

theorem is_digit_eq (c : Int) : Prog.lex.is_digit c = true ↔ Digit c := by
  unfold Prog.lex.is_digit
  refine body_of (Q := fun y => y = true ↔ Digit c) ?_
  show decide _ = true ↔ _
  rw [decide_eq_true_iff]; unfold Digit; omega

/-- Place by place. -/
theorem spells_iff (b : Int → Int) : ∀ (s : List Char) (i : Int),
    Spells b i s ↔ ∀ n : Nat, n < s.length → b (i + n) = (s.map fun c => (c.toNat : Int))[(n : Int)]!
  | [], i => ⟨fun _ n h => (by cases h), fun _ => trivial⟩
  | c :: cs, i => by
    have ih := spells_iff b cs (i + 1)
    unfold Spells
    rw [ih]
    constructor
    · intro ⟨h1, h2⟩ n hn
      cases n with
      | zero => rw [show i + ((0 : Nat) : Int) = i by omega]; exact h1
      | succ n =>
        have h3 := h2 n (by rw [List.length_cons] at hn; omega)
        rw [show i + ((n + 1 : Nat) : Int) = i + 1 + n by omega, h3]; rfl
    · intro h
      refine ⟨?_, fun n hn => ?_⟩
      · have h3 := h 0 (by rw [List.length_cons]; omega)
        rw [show i + ((0 : Nat) : Int) = i by omega] at h3; exact h3
      · have h3 := h (n + 1) (by rw [List.length_cons]; omega)
        rw [show i + ((n + 1 : Nat) : Int) = i + 1 + n by omega] at h3; rw [h3]; rfl

theorem is_eq (T : Prog.desk.Tables) {i j e : Int} (h0 : 0 ≤ i) (h1 : i ≤ j) (h2 : j ≤ e) (h3 : e ≤ Prog.desk.BYTES)
    (s : List Char) : Prog.desk.is T i j (s.map fun c => (c.toNat : Int)) = true ↔
      j - i = s.length ∧ Spells (letterAt T.bytes e) i s := by
  unfold Prog.desk.is
  have hl : (s.map fun c => (c.toNat : Int)).len = s.length := by unfold List.len; rw [List.length_map]
  have hb : ∀ k : Int, k < j → letterAt T.bytes e k = T.bytes[k]! := fun k hk => by
    unfold letterAt; rw [ite_eq_right (by omega)]
  refine body_of (Q := fun y => y = true ↔ j - i = s.length ∧ Spells (letterAt T.bytes e) i s) ?_
  rw [wp_ite]; refine ⟨fun h => ⟨fun h => (nomatch h), fun ⟨h4, _⟩ => by omega⟩, fun h => ?_⟩
  have h4 : j - i = s.length := by omega
  refine next_of (fun _ => Spells (letterAt T.bytes e) i s) (eachFlow_wp (fun (k : Int) _ => ∀ n : Nat, (n : Int) < k → n < s.length →
      letterAt T.bytes e (i + n) = (s.map fun c => (c.toNat : Int))[(n : Int)]!) (fun n hn => by omega) ?_ ?_) ?_
  · intro k _ k1 k2 ih
    rw [hl] at k2
    rw [wp_ite]; refine ⟨fun k3 => ⟨fun h => (nomatch h), fun ⟨_, k4⟩ => ?_⟩, fun k3 n hn hs => ?_⟩
    · have k5 := (spells_iff _ _ _).mp k4 k.toNat (by omega)
      rw [show i + ((k.toNat : Nat) : Int) = i + k by omega, show ((k.toNat : Nat) : Int) = k by omega, hb _ (by omega)] at k5
      exact absurd k5 k3
    · by_cases hk : (n : Int) = k
      · rw [hk, hb _ (by omega)]; exact Classical.not_not.mp k3
      · exact ih n (by omega) hs
  · intro _ ih
    exact (spells_iff _ _ _).mpr fun n hn => ih n (by rw [hl]; omega) hn
  · intro _ k
    exact ⟨fun _ => ⟨h4, k⟩, fun _ => rfl⟩

theorem pick_one {p : List Char → Prop} [DecidablePred p] {c : Prop} [Decidable c] {s : List Char} {v : Int}
    {ws : List (List Char × Int)} {y : Flow Empty Empty Int} (hc : c ↔ p s)
    (hy : y.wp Empty.elim Empty.elim Empty.elim (· = pick p ws)) :
    (if c then Flow.ret v else y).wp Empty.elim Empty.elim Empty.elim (· = pick p ((s, v) :: ws)) := by
  unfold pick
  rw [wp_ite]
  exact ⟨fun h => by rw [ite_eq_left (hc.mp h)]; exact rfl, fun h => by rw [ite_eq_right (fun k => h (hc.mpr k))]; exact hy⟩

/-- One of several words with the same kind. -/
theorem pick_or {p : List Char → Prop} [DecidablePred p] {c d : Prop} [Decidable c] [Decidable d] {s : List Char} {v : Int}
    {ws : List (List Char × Int)} {y : Flow Empty Empty Int} (hc : c ↔ p s)
    (hy : (if d then Flow.ret v else y).wp Empty.elim Empty.elim Empty.elim (· = pick p ws)) :
    (if c ∨ d then Flow.ret v else y).wp Empty.elim Empty.elim Empty.elim (· = pick p ((s, v) :: ws)) := by
  unfold pick
  by_cases h : c
  · rw [ite_eq_left (hc.mp h), ite_eq_left (Or.inl h)]; exact rfl
  · rw [ite_eq_right (fun k => h (hc.mpr k))]
    rw [wp_ite] at hy ⊢
    exact ⟨fun k => hy.1 (k.resolve_left h), fun k => hy.2 fun l => k (.inr l)⟩

theorem word_kind_eq (T : Prog.desk.Tables) {i j e : Int} (h0 : 0 ≤ i) (h1 : i ≤ j) (h2 : j ≤ e) (h3 : e ≤ Prog.desk.BYTES) :
    Prog.lex.word_kind T i j = wordKind (letterAt T.bytes e) i j := by
  have h := is_eq T h0 h1 h2 h3
  unfold wordKind Prog.lex.word_kind
  obtain ⟨f, hf⟩ : ∃ f, f = Prog.desk.is := ⟨_, rfl⟩
  rw [← hf] at h ⊢; clear hf
  have g : ∀ (s : List Char) (l : List Int), (s.map fun c => (c.toNat : Int)) = l →
      (f T i j l = true ↔ j - i = s.length ∧ Spells (letterAt T.bytes e) i s) := fun s l k => k ▸ h s
  refine body_of (Q := fun y => y = pick _ words) ?_
  unfold words
  repeat (first | exact pick_one (by exact g _ _ rfl) rfl | refine pick_one (by exact g _ _ rfl) ?_ | refine pick_or (by exact g _ _ rfl) ?_)

/-- The longest of these signs that starts at `i` has `n` letters, or none starts there. -/
def Longest (b : Int → Int) (i : Int) (ws : List (List Char)) (n : Int) : Prop :=
  (n = 0 ∧ ∀ t ∈ ws, ¬ Spells b i t) ∨ ∃ s ∈ ws, (s.length : Int) = n ∧ Spells b i s ∧ ∀ t ∈ ws, Spells b i t → t.length ≤ s.length

/-- The signs of a list from the longest to the shortest: those in front of the others with the same length. -/
theorem longest_step {b : Int → Int} {i : Int} (us ws : List (List Char)) (n : Nat) {c : Prop} [Decidable c]
    {y : Flow Empty Empty Int} (hu : ∀ t ∈ us, t.length = n) (hw : ∀ t ∈ ws, t.length ≤ n)
    (hc : c ↔ ∃ t ∈ us, Spells b i t) (hy : y.wp Empty.elim Empty.elim Empty.elim (Longest b i ws)) :
    (if c then Flow.ret (n : Int) else y).wp Empty.elim Empty.elim Empty.elim (Longest b i (us ++ ws)) := by
  rw [wp_ite]; refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨s, h1, h2⟩ := hc.mp h
    refine .inr ⟨s, List.mem_append_left _ h1, by rw [hu s h1], h2, fun t ht _ => ?_⟩
    rw [hu s h1]
    cases List.mem_append.mp ht with
    | inl ht => rw [hu t ht]; exact Nat.le_refl _
    | inr ht => exact hw t ht
  · have hn : ∀ t ∈ us, ¬ Spells b i t := fun t ht k => h (hc.mpr ⟨t, ht, k⟩)
    refine Flow.wp_mono hy (fun _ h => h) (fun _ h => h) (fun _ h => h) fun m hm => ?_
    cases hm with
    | inl hm => exact .inl ⟨hm.1, fun t ht => (List.mem_append.mp ht).elim (hn t) (hm.2 t)⟩
    | inr hm =>
      obtain ⟨s, h1, h2, h3, h4⟩ := hm
      exact .inr ⟨s, List.mem_append_right _ h1, h2, h3, fun t ht k =>
        (List.mem_append.mp ht).elim (fun ht => absurd k (hn t ht)) fun ht => h4 t ht k⟩

theorem sign_longest (b : Int → Int) (i : Int) : Longest b i signs (Prog.lex.sign (b i) (b (i + 1)) (b (i + 2))) := by
  unfold Prog.lex.sign
  have e : i + 1 + 1 = i + 2 := by omega
  refine body_of (Q := Longest b i signs) ?_
  let two := fun a c : Char => [a, c]
  let one := fun a : Char => [a]
  refine longest_step [['.', '.', '<'], ['.', '.', '=']] (signs.drop 2) 3 (by decide) (by decide) ?_ ?_
  rotate_left
  refine longest_step [['.', '.']] (signs.drop 3) 2 (by decide) (by decide) ?_ ?_
  rotate_left
  refine longest_step ((signs.drop 3).take 8) (signs.drop 11) 2 (by decide) (by decide) ?_ ?_
  rotate_left
  refine longest_step ((signs.drop 11).take 4) (signs.drop 15) 2 (by decide) (by decide) ?_ ?_
  rotate_left
  refine longest_step ((signs.drop 15).take 2) (signs.drop 17) 2 (by decide) (by decide) ?_ ?_
  rotate_left
  refine longest_step ((signs.drop 17).take 6) (signs.drop 23) 2 (by decide) (by decide) ?_ ?_
  rotate_left
  refine longest_step ((signs.drop 23).take 9) (signs.drop 32) 1 (by decide) (by decide) ?_ ?_
  rotate_left
  refine longest_step ((signs.drop 32).take 9) (signs.drop 41) 1 (by decide) (by decide) ?_ ?_
  rotate_left
  refine longest_step ((signs.drop 41).take 7) [] 1 (by decide) (by decide) ?_ (.inl ⟨rfl, fun _ h => nomatch h⟩)
  all_goals
    simp only [signs, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero, List.mem_cons, exists_eq_or_imp,
      List.not_mem_nil, false_and, exists_false, or_false, Spells, and_true, exists_eq_left, e, Char.reduceToNat]
    omega
