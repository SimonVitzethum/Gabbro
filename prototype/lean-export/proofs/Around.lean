import Ends
import Prog.lower.lines
/-! # The lines that a function gives, hands on and gets back -/
open Gab' Spec Source

/-- Nothing may compute with `t` here, a large number or a function that counts down from it: from now on it is `d`. -/
macro "hide " d:ident " := " t:term : tactic => `(tactic|
  (obtain ⟨$d:ident, hd⟩ : ∃ d, d = $t := ⟨_, rfl⟩
   rw [← hd]
   clear hd))

theorem put_adds (D : Desk) (M : Self) {s o : Wds} {k : Int} {new : Prog.«lower.values».New} {t : Tree} (p : Spot)
    (hs : Good s) (ho : Good o) (hg : Given D M s new t) (h : At s.all k p.tree.words) :
    Adds o (Lower.put D M.me p t).words (Prog.«lower.lines».put D M s k new o) := by
  unfold Prog.«lower.lines».put
  hide deep := Prog.tree.DEEPEST
  refine body_of ?_
  rw [wp_ite]
  refine ⟨fun _ => (by intro _ h; cases h), fun _ => ?_⟩
  have hc := fun q hq => changed_adds D M (o := q) p deep hs hq hg h
  unfold Spot.tree Spot.place Place.tree at h
  obtain ⟨-, -, -, -, h2⟩ := node_at hs h
  rw [forest_cons] at h2
  obtain ⟨-, h3, -⟩ := node_at (ks := []) hs h2.left
  node on Since.start ho with n q hn s0
  rw [h3]
  build leaf_adds q _ p.name on s0 with x q1 s1
  have ho1 := s1.1
  build hc q1 ho1 on s1 with x q2 s2
  build close_adds _ 0 hn s2 on Since.start ho with x q3 s3
  intro _ h; cases h
  unfold Lower.put Tree.words; rw [forest_cons, forest_one]; exact s3

/-- The words that the function that is written gives back to its caller. -/
def Backs (s : Wds) (M : Self) (B : List Tree) : Prop :=
  ∀ o, Good o → Adds o (forest B) (Prog.«lower.names».backs s M.parameters o)

theorem give_adds (D : Desk) (M : Self) {s o : Wds} {new : Prog.«lower.values».New} {t : Tree} {B : List Tree} (row : Int)
    (ho : Good o) (hg : Given D M s new t) (hb : Backs s M B) :
    Adds o (Lower.give M.me B row t).words (Prog.«lower.lines».give D M s row new o) := by
  unfold Prog.«lower.lines».give
  hide deep := Prog.tree.DEEPEST
  refine body_of ?_
  node on Since.start ho with n q hn s0
  have hq := s0.1
  unfold Lower.give Prog.«lower.names».Self_.me
  dsimp only
  refine wp_join (P := fun q1 => Since q (if M.fails then Tree.node (if row = Prog.source.FAIL then Prog.pattern.ERROR else
    Prog.pattern.OK) 0 [t] else t).words q1) ?_ fun q1 s1 => ?_
  · cases M.fails with
    | true =>
      rw [ite_eq_left rfl, ite_eq_left rfl]
      node on Since.start hq with n' q' hn' s0'
      have hq' := s0'.1
      build hg q' _ hq' on s0' with x q1 s1
      rw [wp_ite]
      constructor <;> intro hr
      · build close_adds _ 0 hn' s1 on Since.start hq with x q2 s2
        rw [ite_eq_left hr]; unfold Tree.words; rw [forest_one]; exact s2
      · build close_adds _ 0 hn' s1 on Since.start hq with x q2 s2
        rw [ite_eq_right hr]; unfold Tree.words; rw [forest_one]; exact s2
    | false =>
      rw [ite_eq_right (by decide), wp_ite]
      refine ⟨fun _ => (by intro _ h; cases h), fun _ => ?_⟩
      build hg q _ hq on s0 with x q1 s1
      rw [ite_eq_right (by decide)]; exact s1
  · have ho1 := s1.1
    tidy
    build hb q1 ho1 on s1 with x q2 s2
    build close_adds _ 0 hn s2 on Since.start ho with x q3 s3
    intro _ h; cases h; exact s3

/-- What `from ..< to` hands on. -/
def Hands (D : Desk) (s : Wds) (a e : Int) (t : Tree) : Prop :=
  ∀ o, Good o → Adds o t.words (Prog.«lower.names».state D s a e o)

theorem leave_adds (D : Desk) {s o : Wds} {a e : Int} {t : Tree} (row : Int) (ho : Good o) (hh : Hands D s a e t) :
    Adds o (Tree.node row 0 [t]).words (Prog.«lower.lines».leave D s row a e o) := by
  unfold Prog.«lower.lines».leave
  refine body_of ?_
  node on Since.start ho with n q hn s0
  have hq := s0.1
  build hh q hq on s0 with x q1 s1
  build close_adds _ 0 hn s1 on Since.start ho with x q2 s2
  intro _ h; cases h
  unfold Tree.words; rw [forest_one]; exact s2

/-- The program and the description know the same of where a block stands. -/
structure Stands (D : Desk) (M : Self) (s : Wds) (f : Prog.«lower.lines».Frame) (A : Lower.Around) : Prop where
  tail : ∀ o, Good o → Adds o A.tail.words (Prog.«lower.lines».tail D M s f o)
  loop : Hands D s f.loop_from f.loop_to A.loop
  backs : Backs s M A.backs

/-- A block that hands on what `a ..< e` writes. -/
theorem Stands.inner {D : Desk} {M : Self} {s : Wds} {B : List Tree} {t l : Tree}
    {a e b c : Int} (hb : Backs s M B) (hh : Hands D s a e t) (hl : Hands D s b c l) (leaves : Bool) :
    Stands D M s (if leaves then Prog.«lower.lines».Frame.set'tail ⟨Prog.pattern.TUPLE, a, e, b, c⟩ Prog.pattern.GO else
      ⟨Prog.pattern.TUPLE, a, e, b, c⟩) ⟨Lower.onward leaves t, l, B⟩ := by
  cases leaves with
  | true =>
    refine ⟨?_, hl, hb⟩
    intro o ho
    unfold Prog.«lower.lines».tail
    refine body_of ?_
    dsimp only
    rw [ite_eq_left rfl]
    unfold Prog.«lower.lines».Frame.set'tail
    dsimp only
    this
    build leave_adds D _ ho hh on Since.start ho with x q1 s1
    intro _ h; cases h; exact s1
  | false =>
    refine ⟨?_, hl, hb⟩
    intro o ho
    rw [ite_eq_right (show ¬ false = true by decide)]
    unfold Prog.«lower.lines».tail
    refine body_of ?_
    dsimp only
    this
    build hh o ho on Since.start ho with x q1 s1
    intro _ h; cases h; exact s1

theorem state_hands (D : Desk) {s : Wds} {a e : Int} {ws : List Int} {w m : List Name} {l : Bool} (hs : Good s)
    (h : At s.all a ws) (he : a + ws.len = e) (hf : Finds ws w m l) : Hands D s a e (Lower.state D w m) := by
  intro o ho
  have h1 := hf []
  simp only [List.append_nil] at h1
  have h2 : pass writeOf [] = [] := rfl
  have h3 : pass makeOf [] = [] := rfl
  rw [h2, h3, List.append_nil, List.append_nil] at h1
  have := state_adds D hs ho h he (h1.1 trivial)
  rw [h1.2.1, h1.2.2.1] at this; exact this

theorem finds_leaves {s : Wds} {a e : Int} {ws : List Int} {w m : List Name} {l : Bool} (hs : Good s)
    (h : At s.all a ws) (he : a + ws.len = e) (hf : Finds ws w m l) : Prog.source.leaves s a e = l := by
  have h1 := hf []
  simp only [List.append_nil] at h1
  rw [leaves_eq hs h he (h1.1 trivial), h1.2.2.2]; exact Bool.or_false _

/-- One after the other, each with its number. -/
def numbered {β : Type} (low : Nat → β → List Int) : Nat → List β → List Int
  | _, [] => []
  | n, x :: xs => low n x ++ numbered low (n + 1) xs

theorem count_loop {β ρ σ : Type} {s : Wds} {enc : β → Tree} {low : Nat → β → List Int} {e : Int} {R : ρ → Prop} {S A : σ → Prop}
    {G : Wds × Int × Int → Prop} {f : Wds × Int × Int → Flow (Wds × Int × Int) (Wds × Int × Int) ρ} (o : Wds) (ho : Good o)
    (xs : List β) (i : Int) (h : At s.all i (forest (xs.map enc))) (he : i + (forest (xs.map enc)).len = e)
    (step : ∀ x o (n : Nat) i, Good o → At s.all i (enc x).words → i + (enc x).words.len ≤ e →
      (f (o, n, i)).wp (fun t => Since o (low n x) t.1 ∧ t.2.1 = n + 1 ∧ t.2.2 = i + (enc x).words.len) (fun _ => False)
        (fun _ => False) R)
    (out : ∀ q (n : Nat), Since o (numbered low 0 xs) q → n = xs.length → G (q, n, e)) :
    (Gab'.loop (o, 0, i) (fun t => e - t.2.2) (fun t => Gab'.dec (t.2.2 < e)) f).wp G S A R := by
  refine loop_wp (fun t => ∃ (n : Nat) (d : List Int) (b : List β), (t.2.1 = n ∧ n + b.length = xs.length) ∧ numbered low 0 xs = d ++ numbered low n b ∧
    Since o d t.1 ∧ At s.all t.2.2 (forest (b.map enc)) ∧ t.2.2 + (forest (b.map enc)).len = e)
    ⟨0, [], xs, ⟨rfl, Nat.zero_add _⟩, rfl, .start ho, h, he⟩ ?_ ?_
  · rintro ⟨q, n', j⟩ ⟨n, d, b, ⟨h0, h01⟩, h1, h2, h3, h4⟩ hc
    have hj : j < e := of_decide_eq_true hc
    dsimp only at h0 h2 h3 h4
    subst h0
    cases b with
    | nil => have : (forest (List.map enc [])).len = 0 := rfl; omega
    | cons x b =>
      rw [List.map_cons, forest_cons] at h3 h4
      rw [len_append] at h4
      have h5 := words_pos (enc x)
      have h6 := len_nonneg (forest (b.map enc))
      refine Flow.wp_mono (step x q n j h2.1 h3.left (by omega)) ?_ (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => h)
      rintro ⟨q', n', j'⟩ ⟨h7, h8, h9⟩
      dsimp only at h7 h8 h9
      subst h8 h9
      refine ⟨⟨n + 1, d ++ low n x, b, ⟨by dsimp only; omega, by rw [List.length_cons] at h01; omega⟩, by rw [h1, List.append_assoc]; rfl, h2.trans h7, h3.right,
        by dsimp only; omega⟩, by dsimp only; omega⟩
  · rintro ⟨q, n', j⟩ ⟨n, d, b, ⟨h0, h01⟩, h1, h2, h3, h4⟩ hc
    have hj : ¬ j < e := of_decide_eq_false hc
    dsimp only at h0 h2 h3 h4
    cases b with
    | nil =>
      have h5 : (forest (List.map enc [])).len = 0 := rfl
      have : j = e := by omega
      subst this
      have h6 : numbered low n ([] : List β) = [] := rfl
      rw [h6, List.append_nil] at h1; rw [← h1] at h2; subst h0; exact out q n h2 h01
    | cons x b =>
      rw [List.map_cons, forest_cons, len_append] at h4
      have h5 := words_pos (enc x); have h6 := len_nonneg (forest (b.map enc)); omega
