import Small
/-! # What runs behind a statement -/
open Gab' Spec Source

theorem stmtTrees_map (xs : List Stmt) : stmtTrees xs = xs.map Stmt.tree := by
  induction xs with | nil => rfl | cons x xs ih => unfold stmtTrees; rw [ih]; rfl

theorem lastEnds_append (a : List Stmt) (x y : Stmt) (b : List Stmt) : lastEnds (a ++ x :: y :: b) = lastEnds (a ++ y :: b) := by
  induction a with
  | nil => rfl
  | cons z a ih => cases a <;> exact ih

theorem lastEnds_last (a : List Stmt) (x : Stmt) : lastEnds (a ++ [x]) = x.ends := by
  induction a with
  | nil => rfl
  | cons z a ih => cases a <;> exact ih

theorem ends_gives (m : Nat) (s : Wds) (hs : Good s) :
    (∀ (x : Stmt) k d, At s.all k x.tree.words → Gives (· = x.ends) (Prog.source.ends.tie' m s k d)) ∧
    (∀ (b : Block) k d, At s.all k b.tree.words → Gives (· = b.ends) (Prog.source.ends.tie' m s k d)) := by
  induction m with
  | zero => exact ⟨fun _ _ _ _ => (by intro _ h; cases h), fun _ _ _ _ => (by intro _ h; cases h)⟩
  | succ m ih =>
    unfold Prog.source.ends.tie'
    constructor
    · intro x k d h
      refine body_of ?_
      rw [wp_ite]
      refine ⟨fun _ => (by intro _ h; cases h), fun _ => ?_⟩
      tidy
      cases x with
      | ret e =>
        obtain ⟨h1, -⟩ := node_at hs h
        rw [h1]; this; intro _ h; cases h; rfl
      | fail e =>
        obtain ⟨h1, -⟩ := node_at hs h
        rw [h1]; this; intro _ h; cases h; rfl
      | stop =>
        obtain ⟨h1, -⟩ := node_at (ks := []) hs h
        rw [h1]; this; intro _ h; cases h; rfl
      | again =>
        obtain ⟨h1, -⟩ := node_at (ks := []) hs h
        rw [h1]; this; intro _ h; cases h; rfl
      | effect t f xs g =>
        obtain ⟨h1, -, -, -, h2⟩ := node_at hs h
        rw [h1]; other; this
        rw [forest_cons] at h2
        have h3 : Prog.tree.at s (k + 3) = Prog.source.RETURNED ↔ t.isReturned = true := by
          cases t <;> (obtain ⟨h4, -⟩ := node_at (ks := _) hs h2.left; rw [h4]; exact of_decide_eq_true rfl)
        intro _ h; cases h
        have h4 : (Stmt.effect t f xs g).ends = t.isReturned := by cases t <;> rfl
        rw [h4]
        cases ht : t.isReturned with
        | true => exact decide_eq_true (h3.2 ht)
        | false => exact decide_eq_false (fun h => by rw [h3.1 h] at ht; cases ht)
      | when c a =>
        obtain ⟨h1, -, h2, h0, h3⟩ := node_at (ks := [c.tree, a.tree]) hs h
        rw [words_len, forest_cons, forest_one, len_append] at h2
        rw [forest_cons, forest_one] at h3
        obtain ⟨h4, -⟩ := past_at hs h3.left
        obtain ⟨h5, -⟩ := past_at hs h3.right
        rw [h1]; other; this
        rw [h4, h5, h2, ite_eq_left (by omega)]
        intro _ h; cases h; rfl
      | choose c a b =>
        obtain ⟨h1, -, h2, h0, h3⟩ := node_at (ks := [c.tree, a.tree, b.tree]) hs h
        rw [words_len, forest_cons, forest_cons, forest_one, len_append, len_append] at h2
        rw [forest_cons, forest_cons, forest_one] at h3
        obtain ⟨h4, -⟩ := past_at hs h3.left
        obtain ⟨h5, -⟩ := past_at hs h3.right.left
        have h6 := words_pos b.tree
        rw [h1]; other; this
        rw [h4, h5, h2, ite_eq_right (by omega)]
        have h7 := ih.2 a _ (d - 1) h3.right.left
        have h8 := ih.2 b _ (d - 1) h3.right.right
        have h9 : (Stmt.choose c a b).ends = (a.ends && b.ends) := by unfold Stmt.ends; rfl
        rw [wp_must]
        refine ⟨fun _ _ => (by intro _ h; cases h), fun b1 e1 => ?_⟩
        rw [h7 b1 e1, wp_ite]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · intro _ h'; cases h'; rw [h9, Bool.eq_false_iff.2 h]; rfl
        · rw [wp_must]
          refine ⟨fun _ _ => (by intro _ h; cases h), fun b2 e2 => ?_⟩
          intro _ h'; cases h'; rw [h9, h8 b2 e2, Decidable.not_not.1 h]; rfl
      | bind x e t =>
        obtain ⟨h1, -⟩ := node_at hs h
        rw [h1]; other; this; intro _ h; cases h; rfl
      | set p e =>
        obtain ⟨h1, -⟩ := node_at hs h
        rw [h1]; other; this; intro _ h; cases h; rfl
      | «while» c m b =>
        obtain ⟨h1, -⟩ := node_at hs h
        rw [h1]; other; this; intro _ h; cases h; rfl
      | «for» x a z b =>
        obtain ⟨h1, -⟩ := node_at hs h
        rw [h1]; other; this; intro _ h; cases h; rfl
      | each x xs b =>
        obtain ⟨h1, -⟩ := node_at hs h
        rw [h1]; other; this; intro _ h; cases h; rfl
    · rintro ⟨xs⟩ k d h
      obtain ⟨h1, -, h2, -, h3⟩ := node_at (ks := stmtTrees xs) hs h
      rw [words_len, stmtTrees_map] at h2
      rw [stmtTrees_map] at h3
      refine body_of ?_
      rw [wp_ite]
      refine ⟨fun _ => (by intro _ h; cases h), fun _ => ?_⟩
      tidy
      rw [h1]; other
      rw [h2]
      tidy
      refine loop_wp (fun t => ∃ (a b : List Stmt), xs = a ++ b ∧ (b = [] → a = []) ∧ At s.all t (forest (b.map Stmt.tree)) ∧
        t + (forest (b.map Stmt.tree)).len = k + (3 + (forest (xs.map Stmt.tree)).len)) ⟨[], xs, rfl, fun _ => rfl, h3, by omega⟩ ?_ ?_
      · rintro j ⟨a, b, g1, g0, g2, g3⟩ hc
        have hj := of_decide_eq_true hc
        cases b with
        | nil => have : (forest (List.map Stmt.tree [])).len = 0 := rfl; omega
        | cons x b =>
          rw [List.map_cons, forest_cons] at g2 g3
          rw [len_append] at g3
          obtain ⟨g4, g5, -⟩ := past_at hs g2.left
          rw [g4, ite_eq_right (by omega), wp_ite]
          refine ⟨fun h => ?_, fun h => ?_⟩
          · cases b with
            | cons y b =>
              rw [List.map_cons, forest_cons, len_append] at g3
              have := words_pos y.tree; have := len_nonneg (forest (b.map Stmt.tree)); omega
            | nil =>
              rw [wp_must]
              refine ⟨fun _ _ => (by intro _ h; cases h), fun b1 e1 => ?_⟩
              intro _ h'; cases h'
              rw [ih.1 x _ (d - 1) g2.left b1 e1, g1]
              unfold Block.ends; rw [lastEnds_last]
          · refine ⟨⟨a ++ [x], b, by rw [g1, List.append_assoc]; rfl, ?_, g2.right, by omega⟩, by omega⟩
            rintro rfl
            have : (forest (List.map Stmt.tree [])).len = 0 := rfl; omega
      · rintro j ⟨a, b, g1, g0, g2, g3⟩ hc
        have hj := of_decide_eq_false hc
        cases b with
        | nil => rw [g0 rfl] at g1; subst g1; intro _ h; cases h; rfl
        | cons x b =>
          rw [List.map_cons, forest_cons, len_append] at g3
          have := words_pos x.tree; have := len_nonneg (forest (b.map Stmt.tree)); omega
