import Names
import Prog.lower.types
/-! # Types, names, what leaves, and what a place becomes that gets a new value -/
open Gab' Spec Source

theorem leaves_eq {s : Wds} {a e : Int} {ws : List Int} (hs : Good s) (h : At s.all a ws) (he : a + ws.len = e)
    (hn : Neat ws) : Prog.source.leaves s a e = leavesIn ws := by
  unfold Prog.source.leaves
  refine body_of (Q := fun b => b = _) ?_
  tidy
  refine any_loop (p := leavesIn) h he hn rfl ?_ rfl ?_
  · intro k r v n ws h hn he
    rw [(row_at hs h).1]
    have h3 : leavesIn (r :: v :: n :: ws) = (isLeave r || leavesIn ws) := rfl
    rw [h3]; unfold isLeave
    tidy
    rw [wp_ite]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · tidy; rw [decide_eq_true h]; rfl
    · rw [decide_eq_false h, Bool.false_or, ite_eq_right (by have := len_nonneg ws; omega)]
      exact ⟨rfl, rfl⟩
  · intro h; exact h.symm

theorem binder_adds {s o : Wds} {k : Int} (x : Option Name) (hs : Good s) (ho : Good o) (h : At s.all k (Source.binder x).words) :
    Adds o (Lower.binder x).words (Prog.«lower.names».binder s k o) := by
  unfold Prog.«lower.names».binder
  refine body_of ?_
  cases x with
  | none =>
    obtain ⟨h1, -⟩ := node_at (ks := []) hs h
    rw [h1]; this
    build leaf_adds o _ 0 on Since.start ho with x q1 s1
    intro _ h; cases h; exact s1
  | some x =>
    obtain ⟨h1, h2, -⟩ := node_at (ks := []) hs h
    rw [h1, h2]; other
    build leaf_adds o _ x on Since.start ho with x q1 s1
    intro _ h; cases h; exact s1

theorem backs_adds {s o : Wds} {k : Int} (ps : List Param) (hs : Good s) (ho : Good o)
    (h : At s.all k (Tree.node Prog.source.PARAMETERS 0 (ps.map Param.tree)).words) :
    Adds o (forest (Lower.lentTo ps)) (Prog.«lower.names».backs s k o) := by
  unfold Prog.«lower.names».backs
  refine body_of ?_
  rw [wp_ite]
  refine ⟨fun _ => (by intro _ h; cases h), fun _ => ?_⟩
  obtain ⟨-, -, h2, -, h3⟩ := node_at hs h
  rw [words_len] at h2
  tidy
  rw [h2]
  refine kids_loop (low := fun p => forest (if p.lent then [Lower.name p.name] else [])) o ho ps (k + 3) h3 (by omega) ?_ ?_
  · intro p o i ho h he
    obtain ⟨h4, h5, h6, -⟩ := node_at hs h
    obtain ⟨-, h7, -⟩ := past_at hs h
    rw [h4, h5, h6]
    tidy
    refine wp_join (P := fun q => Since o (forest (if p.lent then [Lower.name p.name] else [])) q) ?_ fun q1 s1 => ?_
    · cases p.lent with
      | true =>
        this
        build leaf_adds o _ p.name on Since.start ho with x q1 s1
        rw [ite_eq_left trivial, forest_one]; exact s1
      | false =>
        rw [ite_eq_right (by decide)]; exact Since.start ho
    · tidy
      rw [ite_eq_right (by unfold Param.tree at h7; omega)]
      exact ⟨s1, rfl⟩
  · intro q hq _ h; cases h
    have : ps.flatMap (fun p => forest (if p.lent then [Lower.name p.name] else [])) = forest (Lower.lentTo ps) := by
      clear hq h3 h2 h
      unfold Lower.lentTo
      induction ps with
      | nil => rfl
      | cons p ps ih =>
        rw [List.flatMap_cons, ih, List.filter_cons]
        cases p.lent <;> rfl
    rw [this] at hq; exact hq

theorem type_tie (D : Desk) (m : Nat) : ∀ (t : Ty) (s o : Wds) (k deep : Int), Good s → Good o → At s.all k t.tree.words →
    Adds o (Lower.type D t).words (Prog.«lower.types».one.tie' m D s k o deep) := by
  induction m with
  | zero => intros; intro _ h; cases h
  | succ m ih =>
    intro t s o k deep hs ho h
    unfold Prog.«lower.types».one.tie'
    dsimp only
    refine body_of ?_
    rw [wp_ite]
    refine ⟨fun _ => (by intro _ h; cases h), fun _ => ?_⟩
    tidy
    cases t with
    | list t =>
      obtain ⟨h1, -, -, -, h2⟩ := node_at (ks := [t.tree]) hs h
      rw [forest_one] at h2
      rw [h1]; other
      node on Since.start ho with n q hn s0
      build ih t s q (k + 3) (deep - 1) hs s0.1 h2 on s0 with x q1 s1
      build close_adds _ 0 hn s1 on Since.start ho with x q2 s2
      intro _ h; cases h
      unfold Lower.type Tree.words; rw [forest_one]; exact s2
    | named i =>
      obtain ⟨h1, h2, -⟩ := node_at (ks := []) hs h
      rw [h1, h2]; this
      build global_adds D i _ o on Since.start ho with x q1 s1
      intro _ h; cases h; exact s1
    | integer | bool | unit =>
      obtain ⟨h1, -⟩ := node_at (ks := []) hs h
      rw [h1]; this
      build leaf_adds o _ 0 on Since.start ho with x q1 s1
      intro _ h; cases h; exact s1

theorem type_adds (D : Desk) (t : Ty) {s o : Wds} {k : Int} (deep : Int) (hs : Good s) (ho : Good o)
    (h : At s.all k t.tree.words) : Adds o (Lower.type D t).words (Prog.«lower.types».one D s k o deep) :=
  type_tie D _ t s o k deep hs ho h

section
variable (D : Desk) (M : Self) {s o : Wds} {k : Int} (deep : Int) (hs : Good s) (ho : Good o)
include hs ho

theorem plain_adds (e : Expr) (h : At s.all k e.tree.words) :
    Adds o (Lower.plain D M.me e).words (Prog.«lower.values».plain D M s k o deep) :=
  (values_owe D M _).plain s o k deep e hs ho h

theorem value_adds (e : Expr) (h : At s.all k e.tree.words) :
    Adds o (Lower.value D M.me e).words (Prog.«lower.values».value D M s k o deep) :=
  (values_owe D M _).value s o k deep e hs ho h

theorem call_adds (f : Item) (args : List Arg) (h : At s.all k (callTree f args).words) :
    Adds o (Lower.called D M.me f args).words (Prog.«lower.values».call D M s k o deep) :=
  (values_owe D M _).call s o k deep f args hs ho h
end

/-- `new` says that the value is `t`. -/
def Given (D : Desk) (M : Self) (s : Wds) (new : Prog.«lower.values».New) (t : Tree) : Prop :=
  ∀ o deep, Good o → Adds o t.words (Prog.«lower.values».given D M s new o deep)

theorem given_value (D : Desk) (M : Self) {s : Wds} {k : Int} (e : Expr) (hs : Good s) (h : At s.all k e.tree.words) :
    Given D M s { row := Prog.pattern.SPACED, «at» := k } (Lower.value D M.me e) := by
  intro o deep ho
  unfold Prog.«lower.values».given
  refine body_of ?_
  rw [wp_ite]
  refine ⟨fun _ => (by intro _ h; cases h), fun _ => ?_⟩
  this
  build value_adds D M (deep - 1) hs ho e h on Since.start ho with x q1 s1
  intro _ h; cases h; exact s1

theorem given_leaf (D : Desk) (M : Self) (s : Wds) (r n : Int) (hr : r ≠ Prog.pattern.SPACED) :
    Given D M s { row := r, «at» := n } (Source.leaf r n) := by
  intro o deep ho
  unfold Prog.«lower.values».given
  refine body_of ?_
  rw [wp_ite]
  refine ⟨fun _ => (by intro _ h; cases h), fun _ => ?_⟩
  rw [ite_eq_right hr, wp_ite]
  refine ⟨fun _ => (by intro _ h; cases h), fun _ => ?_⟩
  build leaf_adds o r n on Since.start ho with x q1 s1
  intro _ h; cases h; exact s1

theorem steps_append (x : Name) (a b : List Way) : (Spot.place ⟨x, a ++ b⟩).tree = (Place.of false x (a.map Way.step ++ b.map Way.step)).tree := by
  unfold Spot.place; rw [List.map_append]

theorem changed_tie (D : Desk) (M : Self) (new : Prog.«lower.values».New) (t : Tree) (x : Name) (m : Nat) :
    ∀ (ws a : List Way) (s o : Wds) (k i deep : Int), Good s → Good o → Given D M s new t →
      At s.all k (Spot.place ⟨x, a ++ ws⟩).tree.words → i = k + 6 + (forest ((a.map Way.step).map Step.tree)).len →
      Adds o (Lower.changed D M.me x t a ws).words (Prog.«lower.values».changed.tie' m D M s k i new o deep) := by
  induction m with
  | zero => intros; intro _ h; cases h
  | succ m ih =>
    intro ws a s o k i deep hs ho hg h hi
    unfold Prog.«lower.values».changed.tie'
    dsimp only
    refine body_of ?_
    rw [wp_ite]
    refine ⟨fun _ => (by intro _ h; cases h), fun _ => ?_⟩
    have h0 := h
    rw [steps_append] at h
    unfold Place.tree at h
    obtain ⟨-, -, h1, -, h2⟩ := node_at hs h
    rw [words_len, forest_cons, len_append, stepTrees_map, List.map_append, forest_append, len_append] at h1
    have h1' : Prog.tree.past s k = i + (forest ((ws.map Way.step).map Step.tree)).len := by
      rw [h1, hi]; show k + (3 + (3 + _)) = _; omega
    rw [forest_cons, stepTrees_map, List.map_append, forest_append] at h2
    have h3 := h2.right.right
    have h3' : At s.all i (forest ((ws.map Way.step).map Step.tree)) := by
      rw [hi]
      have e : ∀ z : Int, k + 3 + 3 + z = k + 6 + z := fun z => by omega
      rw [← e]; exact h3
    rw [h1']
    tidy
    cases ws with
    | nil =>
      rw [ite_eq_left (by show i ≥ i + 0; omega)]
      build hg o (deep - 1) ho on Since.start ho with x' q1 s1
      intro _ h; cases h; exact s1
    | cons w ws =>
      rw [List.map_cons, List.map_cons, forest_cons] at h3'
      rw [List.map_cons, List.map_cons, forest_cons, len_append]
      have h4 := words_pos w.step.tree
      have h5 := len_nonneg (forest ((ws.map Way.step).map Step.tree))
      rw [ite_eq_right (by omega)]
      node on Since.start ho with n q hn s0
      have hp : Adds q (Lower.place D M.me (Spot.place ⟨x, a⟩)).words (Prog.«lower.values».place D M s k i q (deep - 1)) :=
        (values_owe D M ((deep - 1).toNat + 1)).place s q k i (deep - 1) false x (a.map Way.step) ((w :: ws).map Way.step)
        hs s0.1 (by rw [← steps_append]; exact h0) hi.symm
      build hp on s0 with x' q1 s1
      have ho1 := s1.1
      obtain ⟨h6, -, -⟩ := past_at hs h3'.left
      have h7 := ih ws (a ++ [w]) s
      have h8 : At s.all k (Spot.place ⟨x, (a ++ [w]) ++ ws⟩).tree.words := by
        rw [List.append_assoc]; exact h0
      have h9 : Prog.tree.past s i = k + 6 + (forest (((a ++ [w]).map Way.step).map Step.tree)).len := by
        rw [h6, List.map_append, List.map_append, forest_append, len_append, hi]
        show _ = k + 6 + (_ + (forest [w.step.tree]).len); rw [forest_one]; omega
      cases w with
      | field f =>
        obtain ⟨g1, g2, -⟩ := node_at (ks := []) hs h3'.left
        rw [g1, g2]; this
        build h7 q1 k _ (deep - 1) hs ho1 hg h8 h9 on s1 with x' q2 s2
        build close_adds _ f hn s2 on Since.start ho with x' q3 s3
        intro _ h; cases h
        unfold Lower.changed Tree.words; rw [forest_cons, forest_one]; exact s3
      | index e =>
        obtain ⟨g1, -, -, -, g2⟩ := node_at (ks := [e.tree]) hs h3'.left
        rw [forest_one] at g2
        rw [g1]; other
        build plain_adds D M (deep - 1) hs ho1 e g2 on s1 with x' q2 s2
        have ho2 := s2.1
        build h7 q2 k _ (deep - 1) hs ho2 hg h8 h9 on s2 with x' q3 s3
        build close_adds _ 0 hn s3 on Since.start ho with x' q4 s4
        intro _ h; cases h
        unfold Lower.changed Tree.words; rw [forest_cons, forest_cons, forest_one, ← List.append_assoc]; exact s4

theorem changed_adds (D : Desk) (M : Self) {s o : Wds} {k : Int} {new : Prog.«lower.values».New} {t : Tree} (p : Spot) (deep : Int)
    (hs : Good s) (ho : Good o) (hg : Given D M s new t) (h : At s.all k p.tree.words) :
    Adds o (Lower.changed D M.me p.name t [] p.ways).words (Prog.«lower.values».changed D M s k (k + 6) new o deep) :=
  changed_tie D M new t p.name _ p.ways [] s o k (k + 6) deep hs ho hg h (by show k + 6 = k + 6 + 0; omega)
