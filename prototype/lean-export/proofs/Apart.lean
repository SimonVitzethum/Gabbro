import ReadSmall
import Nodes
import Prog.parse.apart
/-! # The check of the places that a call writes -/
open Gab' Spec Source

mutual
theorem nodes_len : ∀ t : Tree, t.words.len = 3 * ((nodes t).length : Int)
  | .node r v ks => by
    have := nodesOf_len ks
    rw [words_len]; unfold nodes; rw [List.length_cons]; omega
theorem nodesOf_len : ∀ ts : List Tree, (forest ts).len = 3 * ((nodesOf ts).length : Int)
  | [] => rfl
  | t :: ts => by
    have h1 := nodes_len t
    have h2 := nodesOf_len ts
    rw [forest_cons, len_append]; unfold nodesOf; rw [List.length_append]; omega
end

mutual
/-- Each tree in a tree stands in the words, a multiple of three words behind the start. -/
theorem node_place : ∀ (t : Tree) {xs : List Int} {i : Int}, At xs i t.words → ∀ u ∈ nodes t,
    ∃ m : Nat, m < (nodes t).length ∧ At xs (i + 3 * m) u.words
  | .node r v ks, xs, i, h, u, hu => by
    unfold nodes at hu ⊢
    rw [List.length_cons]
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ⟨0, by omega, by rw [show i + 3 * ((0 : Nat) : Int) = i by omega]; exact h⟩
    · obtain ⟨m, h1, hm⟩ := nodeOf_at ks h.node.2.2.2 hu
      exact ⟨m + 1, by omega, by rw [show i + 3 * ((m + 1 : Nat) : Int) = i + 3 + 3 * m by omega]; exact hm⟩
theorem nodeOf_at : ∀ (ts : List Tree) {xs : List Int} {i : Int}, At xs i (forest ts) → ∀ {u}, u ∈ nodesOf ts →
    ∃ m : Nat, m < (nodesOf ts).length ∧ At xs (i + 3 * m) u.words
  | [], _, _, _, _, hu => nomatch hu
  | t :: ts, xs, i, h, u, hu => by
    unfold nodesOf at hu ⊢
    rw [List.length_append]
    rw [forest_cons] at h
    rcases List.mem_append.mp hu with hu | hu
    · obtain ⟨m, h1, hm⟩ := node_place t h.left u hu
      exact ⟨m, by omega, hm⟩
    · obtain ⟨m, h1, hm⟩ := nodeOf_at ts h.right hu
      have := nodes_len t
      exact ⟨(nodes t).length + m, by omega, by rw [show i + 3 * (((nodes t).length + m : Nat) : Int) = i + t.words.len + 3 * m by omega]; exact hm⟩
end

/-- A loop over the words in steps of one node each that gives `b` where `c` holds. -/
theorem triples_wp {o : Wds} (hs : Good o) {e : Int} {c : Int → Prop} [DecidablePred c] {a b : Bool} {R : Bool → Prop} {G : Int → Prop} {S A : Empty → Prop}
    {i : Int} (i0 : 0 ≤ i) (he : e ≤ o.used) (ha : R a) (hb : ∀ m : Nat, i + 3 * m < e → c (i + 3 * m) → R b)
    (out : (∀ m : Nat, i + 3 * m < e → ¬ c (i + 3 * m)) → ∀ j, G j) :
    (loop (τ := Empty) i (fun j => e - j) (fun j => dec (j < e)) fun j =>
      if j ≥ Prog.tree.WORDS then .ret a else if c j then .ret b else .go (j + 3)).wp G S A R := by
  refine loop_wp (fun j => ∃ n : Nat, j = i + 3 * n ∧ ∀ m : Nat, m < n → ¬ c (i + 3 * m)) ⟨0, by omega, fun m hm => by omega⟩ ?_ ?_
  · intro j ⟨n, hn, h⟩ hj
    have hj : j < e := of_decide_eq_true hj
    rw [wp_ite]; refine ⟨fun _ => ha, fun _ => ?_⟩
    rw [wp_ite]; refine ⟨fun h1 => hb n (hn ▸ hj) (hn ▸ h1), fun h1 => ⟨⟨n + 1, by omega, fun m hm => ?_⟩, by omega⟩⟩
    by_cases h2 : m = n
    · rw [h2, ← hn]; exact h1
    · exact h m (by omega)
  · intro j ⟨n, hn, h⟩ hj
    have hj : ¬ j < e := of_decide_eq_false hj
    exact out (fun m hm => h m (by omega)) j

section
variable {o : Wds} (hs : Good o) (T : Prog.desk.Tables)

/-- At `j` stands a place that is written. -/
def HoldsPlace (o : Wds) (j : Int) : Prop := Prog.tree.at o j = Prog.source.LENT ∨ Prog.tree.at o j = Prog.source.TO

theorem holds_place_iff (o : Wds) (j : Int) : Prog.«parse.apart».holds_place o j = true ↔ HoldsPlace o j := decide_eq_true_iff

include hs in
theorem is_written_no {i : Int} (i0 : 0 ≤ i) (n : Int) (h : Prog.«parse.apart».is_written T o i n ≠ true) :
    ∀ m : Nat, i + 3 * m < o.used → HoldsPlace o (i + 3 * m) → Prog.desk.same T (Prog.tree.second o (i + 3 * m + 6)) n = false := by
  revert h
  unfold Prog.«parse.apart».is_written
  refine body_of (Q := fun y => y ≠ true → _) ?_
  refine next_of (fun _ => ∀ m : Nat, i + 3 * m < o.used → ¬ (Prog.«parse.apart».holds_place o (i + 3 * m) = true ∧
    Prog.desk.same T (Prog.tree.second o (i + 3 * m + 6)) n = true)) (triples_wp hs i0 (Int.le_refl _) (fun h => absurd rfl h)
      (fun _ _ _ h => absurd rfl h) fun h _ => h) fun _ h _ m m1 m2 => ?_
  exact Bool.eq_false_iff.mpr fun h1 => h m m1 ⟨(holds_place_iff _ _).mpr m2, h1⟩

include hs in
theorem is_lent_again_no {i : Int} (i0 : 0 ≤ i) (j n : Int) (h : Prog.«parse.apart».is_lent_again T o i j n ≠ true) :
    ∀ m : Nat, i + 3 * m < o.used → i + 3 * m ≠ j → Prog.tree.at o (i + 3 * m) = Prog.source.LENT →
      Prog.desk.same T (Prog.tree.second o (i + 3 * m + 6)) n = false := by
  revert h
  unfold Prog.«parse.apart».is_lent_again
  refine body_of (Q := fun y => y ≠ true → _) ?_
  refine next_of (fun _ => ∀ m : Nat, i + 3 * m < o.used → ¬ (i + 3 * m ≠ j ∧ Prog.tree.at o (i + 3 * m) = Prog.source.LENT ∧
    Prog.desk.same T (Prog.tree.second o (i + 3 * m + 6)) n = true)) (triples_wp hs i0 (Int.le_refl _) (fun h => absurd rfl h)
      (fun _ _ _ h => absurd rfl h) fun h _ => h) fun _ h _ m m1 m2 m3 => ?_
  exact Bool.eq_false_iff.mpr fun h1 => h m m1 ⟨m2, m3, h1⟩

/-- What the check says of the place at `j`. -/
structure PlaceApart (o : Wds) (i j : Int) : Prop where
  whole : Prog.tree.past o j ≤ j + 9 → Prog.tree.at o j = Prog.source.LENT → ∀ m : Nat, i + 3 * m < o.used → i + 3 * m ≠ j →
    Prog.tree.at o (i + 3 * m) = Prog.source.LENT → Prog.desk.same T (Prog.tree.second o (i + 3 * m + 6)) (Prog.tree.second o (j + 6)) = false
  way : ∀ k : Nat, j + 9 + 3 * k < Prog.tree.past o j → Prog.tree.at o (j + 9 + 3 * k) = Prog.source.VARIABLE →
    ∀ m : Nat, i + 3 * m < o.used → HoldsPlace o (i + 3 * m) →
      Prog.desk.same T (Prog.tree.second o (i + 3 * m + 6)) (Prog.tree.second o (j + 9 + 3 * k)) = false

include hs in
theorem is_place_apart_yes {i j : Int} (i0 : 0 ≤ i) (j0 : 0 ≤ j) (hp : Prog.tree.past o j ≤ o.used)
    (h : Prog.«parse.apart».is_place_apart T o i j = true) : PlaceApart T o i j := by
  have h1 := fun n => is_written_no hs T i0 n
  have h2 := fun n => is_lent_again_no hs T i0 j n
  revert h
  unfold Prog.«parse.apart».is_place_apart
  cover written := Prog.«parse.apart».is_written at h1
  cover again := Prog.«parse.apart».is_lent_again at h2
  refine body_of (Q := fun y => y = true → PlaceApart T o i j) ?_
  dsimp only
  rw [wp_ite]; refine ⟨fun _ h => (nomatch h), fun h3 => ?_⟩
  refine next_of (fun _ => ∀ k : Nat, j + 9 + 3 * k < Prog.tree.past o j → ¬ (Prog.tree.at o (j + 9 + 3 * k) = Prog.source.VARIABLE ∧
    written T o i (Prog.tree.second o (j + 9 + 3 * k)) = true)) (triples_wp hs (by omega) hp (fun h => nomatch h)
      (fun _ _ _ h => nomatch h) fun h _ => h) fun _ h _ => ⟨fun g1 g2 => h2 _ fun g3 => h3 ⟨g1, g2, g3⟩, fun k k1 k2 => h1 _ fun g => h k k1 ⟨k2, g⟩⟩

include hs in
theorem is_apart_yes {n : Int} (n0 : 0 ≤ n) (hp : ∀ m : Nat, n + 3 + 3 * m < o.used → Prog.tree.past o (n + 3 + 3 * m) ≤ o.used)
    (h : Prog.«parse.apart».is_apart T o n = true) : ∀ m : Nat, n + 3 + 3 * m < o.used → HoldsPlace o (n + 3 + 3 * m) →
      PlaceApart T o (n + 3) (n + 3 + 3 * m) := by
  have h1 := fun j j0 hj => is_place_apart_yes hs T (i := n + 3) (j := j) (by omega) j0 hj
  revert h
  unfold Prog.«parse.apart».is_apart
  cover one := Prog.«parse.apart».is_place_apart at h1
  refine body_of (Q := fun y => y = true → _) ?_
  rw [wp_ite]; refine ⟨fun _ h => (nomatch h), fun h3 => ?_⟩
  dsimp only
  refine next_of (fun _ => ∀ m : Nat, n + 3 + 3 * m < o.used → ¬ (Prog.«parse.apart».holds_place o (n + 3 + 3 * m) = true ∧
    ¬ one T o (n + 3) (n + 3 + 3 * m) = true)) (triples_wp hs (by omega) (Int.le_refl _) (fun h => nomatch h)
      (fun _ _ _ h => nomatch h) fun h _ => h) fun _ h _ m m1 m2 => h1 _ (by omega) (hp m m1)
        (Classical.not_not.mp fun g => h m m1 ⟨(holds_place_iff _ _).mpr m2, g⟩)
end

mutual
/-- What stands a multiple of three words behind the start is a tree. -/
theorem place_node : ∀ (t : Tree) {xs : List Int} {i : Int} (m : Nat), At xs i t.words → m < (nodes t).length → ∃ u : Tree, At xs (i + 3 * m) u.words
  | .node r v ks, xs, i, 0, h, _ => ⟨_, by rw [show i + 3 * ((0 : Nat) : Int) = i by omega]; exact h⟩
  | .node r v ks, xs, i, m + 1, h, hm => by
    unfold nodes at hm; rw [List.length_cons] at hm
    obtain ⟨u, hu⟩ := place_nodeOf ks m h.node.2.2.2 (by omega)
    exact ⟨u, by rw [show i + 3 * ((m + 1 : Nat) : Int) = i + 3 + 3 * m by omega]; exact hu⟩
theorem place_nodeOf : ∀ (ts : List Tree) {xs : List Int} {i : Int} (m : Nat), At xs i (forest ts) → m < (nodesOf ts).length → ∃ u : Tree, At xs (i + 3 * m) u.words
  | [], _, _, _, _, hm => absurd hm (Nat.not_lt_zero _)
  | t :: ts, xs, i, m, h, hm => by
    unfold nodesOf at hm; rw [List.length_append] at hm
    rw [forest_cons] at h
    by_cases h1 : m < (nodes t).length
    · exact place_node t m h.left h1
    · have h2 := nodes_len t
      obtain ⟨u, hu⟩ := place_nodeOf ts (m - (nodes t).length) h.right (by omega)
      exact ⟨u, by rw [show i + 3 * (m : Int) = i + t.words.len + 3 * ((m - (nodes t).length : Nat) : Int) by omega]; exact hu⟩
end

theorem stepTrees_ways : ∀ ws : List Way, stepTrees (ws.map Way.step) = ws.map fun w => w.step.tree
  | [] => rfl
  | w :: ws => by rw [List.map_cons, List.map_cons, ← stepTrees_ways ws]; rfl

theorem nodesOf_append : ∀ a b : List Tree, nodesOf (a ++ b) = nodesOf a ++ nodesOf b
  | [], _ => rfl
  | t :: a, b => by
    show nodes t ++ nodesOf (a ++ b) = nodes t ++ nodesOf a ++ nodesOf b
    rw [nodesOf_append a b, List.append_assoc]

theorem self_nodes (t : Tree) : t ∈ nodes t := by
  cases t; unfold nodes; exact List.mem_cons_self

theorem nodesOf_mem {t u : Tree} {ts : List Tree} (h : t ∈ ts) (hu : u ∈ nodes t) : u ∈ nodesOf ts := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem h
  rw [nodesOf_append]; refine List.mem_append_right _ ?_
  unfold nodesOf; exact List.mem_append_left _ hu

/-- The words of a place that is written, at `j`. -/
theorem written_at {o : Wds} (hs : Good o) {j r : Int} {p : Spot} (h : At o.all j (Tree.node r 0 [p.tree]).words) :
    Prog.tree.at o j = r ∧ Prog.tree.second o (j + 6) = p.name ∧
      Prog.tree.past o j = j + 9 + (forest (p.ways.map fun w => w.step.tree)).len ∧ At o.all (j + 9) (forest (p.ways.map fun w => w.step.tree)) := by
  obtain ⟨h1, -, h2, -, h3⟩ := node_at hs h
  rw [forest_cons, forest_nil, List.append_nil] at h3
  have h4 : p.tree = .node Prog.source.PLACE 0 (leaf Prog.source.VARIABLE p.name :: p.ways.map fun w => w.step.tree) := by
    unfold Spot.tree Spot.place Place.tree; rw [stepTrees_ways]; rfl
  have h5 := words_len Prog.source.PLACE 0 (leaf Prog.source.VARIABLE p.name :: p.ways.map fun w => w.step.tree)
  rw [h4] at h3 h2
  obtain ⟨-, -, -, -, h6⟩ := node_at hs h3
  have h7 : (leaf Prog.source.VARIABLE p.name).words.len = 3 := rfl
  rw [forest_cons] at h6
  obtain ⟨-, h8, -⟩ := node_at hs h6.left
  have h9 := h6.right
  rw [h7] at h9
  rw [words_len, forest_cons, forest_nil, List.append_nil, h5, forest_cons, len_append, h7] at h2
  refine ⟨h1, by rw [show j + 6 = j + 3 + 3 by omega]; exact h8, by omega, by rw [show j + 9 = j + 3 + 3 + 3 by omega]; exact h9⟩

/-- Where a variable is named in trees, there it stands. -/
theorem variable_at {o : Wds} (hs : Good o) {i x : Int} {ts : List Tree} (h : At o.all i (forest ts)) (hx : x ∈ variablesOf ts) :
    ∃ k : Nat, i + 3 * k < i + (forest ts).len ∧ Prog.tree.at o (i + 3 * k) = Prog.source.VARIABLE ∧ Prog.tree.second o (i + 3 * k) = x := by
  unfold variablesOf at hx
  obtain ⟨u, h1, h2⟩ := List.mem_filterMap.mp hx
  obtain ⟨r, v, ks⟩ := u
  dsimp only at h2
  split at h2
  case isFalse => exact nomatch h2
  case isTrue h3 =>
  obtain rfl := Option.some.inj h2
  obtain ⟨m, hm, h5⟩ := nodeOf_at ts h h1
  obtain ⟨h6, h7, -⟩ := node_at hs h5
  exact ⟨m, by have := nodesOf_len ts; omega, h6.trans h3, h7⟩

/-- A call that the check lets pass writes places that are apart. -/
theorem places_apart {o : Wds} (hs : Good o) {T : Prog.desk.Tables} {n : Int} (n0 : 0 ≤ n) {t : Target} {f : Item} {as : List Arg}
    (h : At o.all (n + 3) (forest [t.tree, callTree f as])) (hu : o.used = n + 3 + (forest [t.tree, callTree f as]).len)
    (hc : Prog.«parse.apart».is_apart T o n = true) : Separate T t as := by
  have hl := nodesOf_len [t.tree, callTree f as]
  have hp := is_apart_yes hs T n0 (fun m hm => by
    obtain ⟨u, hu⟩ := place_nodeOf _ m h (by omega)
    rw [(past_at hs hu).1, ← hs.len]; exact hu.len) hc
  have spot : ∀ p ∈ t.spots ++ lentOf as, ∃ m : Nat, n + 3 + 3 * m < o.used ∧ HoldsPlace o (n + 3 + 3 * m) ∧
      ∃ r, At o.all (n + 3 + 3 * m) (Tree.node r 0 [p.tree]).words := by
    intro p hp
    have : ∃ r, (r = Prog.source.LENT ∨ r = Prog.source.TO) ∧ Tree.node r 0 [p.tree] ∈ nodesOf [t.tree, callTree f as] := by
      rcases List.mem_append.mp hp with hp | hp
      · cases t with
        | «to» p' =>
          obtain rfl := List.mem_singleton.mp hp
          exact ⟨_, .inr rfl, nodesOf_mem List.mem_cons_self (self_nodes _)⟩
        | _ => exact nomatch hp
      · obtain ⟨a, h1, h2⟩ := List.mem_filterMap.mp hp
        cases a with
        | lent p' =>
          obtain rfl := Option.some.inj h2
          refine ⟨_, .inl rfl, nodesOf_mem (List.mem_cons_of_mem _ List.mem_cons_self) ?_⟩
          unfold callTree nodes
          exact List.mem_cons_of_mem _ (nodesOf_mem (List.mem_map_of_mem h1) (self_nodes _))
        | value _ => exact nomatch h2
    obtain ⟨r, h1, h2⟩ := this
    obtain ⟨m, hm, h3⟩ := nodeOf_at _ h h2
    exact ⟨m, by omega, by unfold HoldsPlace; rw [(written_at hs h3).1]; exact h1, r, h3⟩
  refine ⟨fun p hp1 x hx q hq => ?_, fun A B C p q e => ?_⟩
  · obtain ⟨m, m1, m2, r, m3⟩ := spot p hp1
    obtain ⟨m', k1, k2, r', k3⟩ := spot q hq
    obtain ⟨-, -, a3, a4⟩ := written_at hs m3
    obtain ⟨-, b2, -⟩ := written_at hs k3
    obtain ⟨k, c1, c2, c3⟩ := variable_at hs a4 hx
    have := (hp m m1 m2).way k (by omega) c2 m' k1 k2
    rwa [b2, c3] at this
  · have h1 : At o.all (n + 3 + t.tree.words.len + 3) (forest (as.map Arg.tree)) := by
      rw [forest_cons, forest_cons, forest_nil, List.append_nil] at h
      exact (node_at hs h.right).2.2.2.2
    have e1 : as.map Arg.tree = A.map Arg.tree ++ (Arg.lent p).tree :: (B.map Arg.tree ++ (Arg.lent q).tree :: C.map Arg.tree) := by
      rw [e]; simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
    rw [e1, forest_append, forest_cons, forest_append, forest_cons] at h1
    have h2 := h1.right.left
    have h3 := h1.right.right.right.left
    have l1 := nodes_len t.tree
    have l2 := nodesOf_len (A.map Arg.tree)
    have l3 := nodesOf_len (B.map Arg.tree)
    have l4 := nodes_len (Arg.lent p).tree
    have l5 := words_pos (Arg.lent p).tree
    have l6 := h2.len
    have l7 := h3.len
    have l8 := words_pos (Arg.lent q).tree
    rw [hs.len] at l6 l7
    obtain ⟨m, hm⟩ : ∃ m : Nat, n + 3 + t.tree.words.len + 3 + (forest (A.map Arg.tree)).len = n + 3 + 3 * m :=
      ⟨(nodes t.tree).length + 1 + (nodesOf (A.map Arg.tree)).length, by omega⟩
    obtain ⟨m', hm'⟩ : ∃ m' : Nat, n + 3 + t.tree.words.len + 3 + (forest (A.map Arg.tree)).len + (Arg.lent p).tree.words.len + (forest (B.map Arg.tree)).len =
      n + 3 + 3 * m' := ⟨m + (nodes (Arg.lent p).tree).length + (nodesOf (B.map Arg.tree)).length, by omega⟩
    have hb := len_nonneg (forest (B.map Arg.tree))
    rw [hm'] at h3 l7
    rw [hm] at h2 l6
    obtain ⟨a1, a2, a3, -⟩ := written_at hs h2
    obtain ⟨b1, b2, b3, -⟩ := written_at hs h3
    refine ⟨fun w => ?_, fun w => ?_⟩
    · have := (hp m (by omega) (.inl a1)).whole (by rw [a3, w]; exact Int.le_of_eq (Int.add_zero _)) a1 m' (by omega) (by omega) b1
      rwa [a2, b2] at this
    · have := (hp m' (by omega) (.inl b1)).whole (by rw [b3, w]; exact Int.le_of_eq (Int.add_zero _)) b1 m (by omega) (by omega) a1
      rwa [a2, b2] at this

/-- The same, where the node was opened on `o`. -/
theorem opened_apart {o q p : Wds} (hs : Good o) {T : Prog.desk.Tables} {n : Int} {t : Target} {f : Item} {as : List Arg} {s : List Int}
    (hn : Opened o n q) (h : Since q s p) (e : s = forest [t.tree, callTree f as]) (hc : Prog.«parse.apart».is_apart T p n = true) :
    Separate T t as := by
  obtain ⟨rfl, hn⟩ := hn
  rw [e] at h
  have h1 := (hn.trans h).at hs
  have h2 := h1.right
  have h3 := congrArg List.len (hn.trans h).2
  have h4 := hs.len
  have h5 := h.1.len
  rw [len_append, len_append, h4, h5, show List.len [(0 : Int), 0, 0] = 3 from rfl] at h3
  exact places_apart h.1 hs.2.1 h2 (by omega) hc
