import Around
/-! # What a call gives back for the places that it writes -/
open Gab' Spec Source

theorem lent_words (p : Spot) : (Arg.lent p).tree.words.len = 9 + (forest (stepTrees (p.ways.map Way.step))).len := by
  unfold Arg.tree Spot.tree Spot.place Place.tree
  dsimp only
  rw [words_len, forest_one, words_len, forest_cons, len_append]
  show 3 + (3 + (3 + _)) = _; omega

theorem ways_len (p : Spot) : (forest (stepTrees (p.ways.map Way.step))).len = 0 ↔ p.ways.isEmpty = true := by
  cases p.ways with
  | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | cons w ws =>
    rw [stepTrees_map, List.map_cons, List.map_cons, forest_cons, len_append]
    have := words_pos w.step.tree
    have := len_nonneg (forest ((ws.map Way.step).map Step.tree))
    exact ⟨fun h => by omega, fun h => by cases h⟩

theorem value_row {s : Wds} {i : Int} {e : Expr} (hs : Good s) (h : At s.all i (Arg.value e).tree.words) :
    Prog.tree.at s i = Prog.source.EXPRESSION := by
  obtain ⟨ps⟩ := e; exact (node_at (ks := partTrees ps) hs h).1

theorem lent_at {s : Wds} {i : Int} {p : Spot} (hs : Good s) (h : At s.all i (Arg.lent p).tree.words) :
    Prog.tree.at s i = Prog.source.LENT ∧ At s.all (i + 3) p.tree.words ∧ Prog.tree.second s (i + 6) = p.name := by
  obtain ⟨h1, -, -, -, h2⟩ := node_at (ks := [p.tree]) hs h
  rw [forest_one] at h2
  refine ⟨h1, h2, ?_⟩
  unfold Spot.tree Spot.place Place.tree at h2
  obtain ⟨-, -, -, -, h3⟩ := node_at hs h2
  rw [forest_cons] at h3
  obtain ⟨-, h4, -⟩ := node_at (ks := []) hs h3.left
  rwa [show i + 3 + 3 = i + 6 by omega] at h4

def backOf (n : Nat) : Arg → List Int
  | .value _ => []
  | .lent p => (if p.ways.isEmpty then Lower.name p.name else leaf Prog.pattern.BACK n).words

theorem givenBack_words (n : Nat) (xs : List Arg) : forest (Lower.givenBack n xs) = numbered backOf n xs := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | value e => unfold Lower.givenBack numbered; rw [ih]; rfl
    | lent p => unfold Lower.givenBack numbered; rw [forest_cons, ih]; rfl

theorem given_back_adds {s o : Wds} {k v : Int} (xs : List Arg) (hs : Good s) (ho : Good o) (h : At s.all k (callTree v xs).words) :
    Adds o (forest (Lower.givenBack 0 xs)) (Prog.«lower.lines».given_back s k o) := by
  unfold Prog.«lower.lines».given_back
  refine body_of ?_
  rw [wp_ite]
  refine ⟨fun _ => (by intro _ h; cases h), fun _ => ?_⟩
  obtain ⟨-, -, h2, -, h3⟩ := node_at hs h
  rw [words_len] at h2
  tidy
  rw [h2]
  refine count_loop (low := backOf) o ho xs (k + 3) h3 (by omega) ?_ ?_
  · intro x o n i ho h he
    obtain ⟨h4, h5, h6⟩ := past_at hs h
    tidy
    rw [wp_ite]
    refine ⟨fun _ => (by intro _ h; cases h), fun _ => ?_⟩
    tidy
    refine wp_join (P := fun q => Since o (backOf n x) q) ?_ fun q1 s1 => ?_
    · cases x with
      | value e =>
        have h7 := value_row hs h
        rw [h7]; other
        exact Since.start ho
      | lent p =>
        obtain ⟨h7, -, h8⟩ := lent_at hs h
        have h9 := lent_words p
        have h10 := ways_len p
        rw [h7]; this
        rw [h4, h8]
        refine wp_join (P := fun q => Since o (backOf n (.lent p)) q) ?_ fun q1 s1 => s1
        tidy
        rw [wp_ite]
        unfold backOf
        dsimp only
        have := len_nonneg (forest (stepTrees (p.ways.map Way.step)))
        refine ⟨fun hc => ?_, fun hc => ?_⟩
        · build leaf_adds o _ p.name on Since.start ho with x' q1 s1
          rw [ite_eq_left (h10.1 (by omega))]; exact s1
        · build leaf_adds o _ n on Since.start ho with x' q1 s1
          rw [ite_eq_right (fun h => hc (by have := h10.2 h; omega))]; exact s1
    · tidy
      rw [h4, ite_eq_right (by omega)]
      exact ⟨s1, rfl, rfl⟩
  · intro q n hq _ _ h; cases h
    rw [givenBack_words]; exact hq

def laterOf (D : Desk) (M : Lower.Me) (n : Nat) : Arg → List Int
  | .value _ => []
  | .lent p => forest (if p.ways.isEmpty then [] else [Lower.put D M p (leaf Prog.pattern.BACK n)])

theorem putBack_words (D : Desk) (M : Lower.Me) (n : Nat) (xs : List Arg) :
    forest (Lower.putBack D M n xs) = numbered (laterOf D M) n xs := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | value e => unfold Lower.putBack numbered; rw [ih]; rfl
    | lent p => unfold Lower.putBack numbered; rw [forest_append, ih]; rfl

theorem put_back_adds (D : Desk) (M : Self) {s o : Wds} {k v : Int} (xs : List Arg) (hs : Good s) (ho : Good o)
    (h : At s.all k (callTree v xs).words) :
    Adds o (forest (Lower.putBack D M.me 0 xs)) (Prog.«lower.lines».put_back D M s k o) := by
  have hp := fun p (n : Nat) o (ho : Good o) i (h : At s.all i (Spot.tree p).words) =>
    put_adds D M p hs ho (given_leaf D M s Prog.pattern.BACK n (by decide)) h
  unfold Prog.«lower.lines».put_back
  obtain ⟨F, hF⟩ : ∃ F, F = Prog.«lower.lines».put := ⟨_, rfl⟩
  rw [← hF] at hp ⊢
  refine body_of ?_
  rw [wp_ite]
  refine ⟨fun _ => (by intro _ h; cases h), fun _ => ?_⟩
  obtain ⟨-, -, h2, -, h3⟩ := node_at hs h
  rw [words_len] at h2
  tidy
  rw [h2]
  refine count_loop (low := laterOf D M.me) o ho xs (k + 3) h3 (by omega) ?_ ?_
  · intro x o n i ho h he
    obtain ⟨h4, h5, h6⟩ := past_at hs h
    tidy
    rw [wp_ite]
    refine ⟨fun _ => (by intro _ h; cases h), fun _ => ?_⟩
    tidy
    refine wp_join (P := fun q => Since o (laterOf D M.me n x) q) ?_ fun q1 s1 => ?_
    · cases x with
      | value e =>
        have h7 := value_row hs h
        rw [h7, ite_eq_right (fun h => absurd h.1 (by decide))]
        exact Since.start ho
      | lent p =>
        obtain ⟨h7, h8, -⟩ := lent_at hs h
        have h9 := lent_words p
        have h10 := ways_len p
        have := len_nonneg (forest (stepTrees (p.ways.map Way.step)))
        rw [h7, h4, wp_ite]
        unfold laterOf
        dsimp only
        refine ⟨fun hc => ?_, fun hc => ?_⟩
        · tidy
          build hp p n o ho _ h8 on Since.start ho with x' q1 s1
          rw [ite_eq_right (fun h => by have := h10.2 h; have := hc.2; omega), forest_one]; exact s1
        · rw [ite_eq_left (h10.1 (Decidable.byContradiction fun h => hc ⟨rfl, by omega⟩))]; exact Since.start ho
    · tidy
      rw [h4, ite_eq_right (by omega)]
      exact ⟨s1, rfl, rfl⟩
  · intro q n hq _ _ h; cases h
    rw [putBack_words]; exact hq

theorem lending_eq {s : Wds} {k v : Int} (xs : List Arg) (hs : Good s) (h : At s.all k (callTree v xs).words) :
    Prog.«lower.lines».is_lending s k = xs.any Arg.isLent := by
  unfold Prog.«lower.lines».is_lending
  refine body_of (Q := fun b => b = _) ?_
  obtain ⟨-, -, h2, h0, h3⟩ := node_at hs h
  rw [words_len] at h2
  rw [ite_eq_right (by omega)]
  tidy
  rw [h2]
  refine scan_loop (P := fun x => x.isLent = false) xs (k + 3) h3 (by omega) ?_ ?_
  · intro a x b i h1 _ h he
    obtain ⟨h4, h5, h6⟩ := past_at hs h
    cases x with
    | value e =>
      have h7 := value_row hs h
      rw [h7]; other
      tidy
      rw [h4, ite_eq_right (by omega)]
      exact ⟨rfl, rfl⟩
    | lent p =>
      rw [(lent_at hs h).1]; this
      tidy
      rw [h1, List.any_append, List.any_cons]
      show true = (_ || (true || _)); rw [Bool.true_or, Bool.or_true]
  · intro hall
    tidy
    symm; rw [List.any_eq_false]
    intro y hy h; rw [hall y hy] at h; cases h
