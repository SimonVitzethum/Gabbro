import Lines
/-! # `if`, and what happens when a call fails -/
open Gab' Spec Source

variable (D : Desk) (M : Self) {s : Wds} (hs : Good s) (m : Nat)

theorem ends_block {k : Int} (d : Int) (b : Block) (hs : Good s) (h : At s.all k b.tree.words) :
    Gives (· = b.ends) (Prog.source.ends s k d) := (ends_gives _ s hs).2 b k d h

/-- What both parts of an `if` are given. -/
theorem if_block {k e : Int} {f : Frame} {A : Lower.Around} {ws : List Int} {w n : List Name} {l : Bool} (hf : Stands D M s f A)
    (hs : Good s) (h : At s.all k ws) (he : k + ws.len = e) (h1 : Finds ws w n l) :
    Prog.source.leaves s k e = l ∧ Hands D s k e (Lower.state D w n) ∧
      Stands D M s (if l then Prog.«lower.lines».Frame.set'tail ⟨Prog.pattern.TUPLE, k, e, f.loop_from, f.loop_to⟩
        Prog.pattern.GO else ⟨Prog.pattern.TUPLE, k, e, f.loop_from, f.loop_to⟩)
        { A with tail := Lower.onward l (Lower.state D w n) } := by
  have h2 := state_hands D hs h he h1
  exact ⟨finds_leaves hs h he h1, h2, Stands.inner hf.backs h2 hf.loop l⟩

include hs in
theorem choice_step (ih : LinesOwe D M s (Prog.«lower.lines».repeated.tie' m)) :
    ∀ o k f A deep (x : Stmt), x.isIf = true → Good o → Stands D M s f A → At s.all k x.tree.words →
      Adds o (forest (Lower.stmt D M.me A x)) ((Prog.«lower.lines».repeated.tie' (m + 1)).2.1 D M s k f o deep) := by
  intro o k f A deep x hx ho hf h
  have hblock := ih.block
  have hnothing := ih.nothing
  conv in Prog.«lower.lines».repeated.tie' (m + 1) => whnf
  generalize Prog.«lower.lines».repeated.tie' m = F at hblock hnothing ⊢
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := F
  dsimp only at hblock hnothing ⊢
  hide deepest := Prog.tree.DEEPEST
  refine body_of ?_
  rw [wp_ite]
  refine ⟨fun _ => (by intro _ h; cases h), fun _ => ?_⟩
  cases x with
  | when c a =>
    obtain ⟨h1, -, h2, -, h3⟩ := node_at (ks := [c.tree, a.tree]) hs h
    rw [words_len, forest_cons, forest_one, len_append] at h2
    rw [forest_cons, forest_one] at h3
    obtain ⟨h4, -⟩ := past_at hs h3.left
    obtain ⟨h5, -⟩ := past_at hs h3.right
    have he : k + (3 + (c.tree.words.len + a.tree.words.len)) = k + 3 + c.tree.words.len + a.tree.words.len := by omega
    obtain ⟨g1, g2, g3⟩ := if_block D M hf hs h3.right rfl (block_finds a)
    have hends := ends_block deepest a hs h3.right
    rw [h2, he, h4, h5, g1]
    have hd : Gab'.dec (k + 3 + c.tree.words.len + a.tree.words.len < k + 3 + c.tree.words.len + a.tree.words.len) = false :=
      decide_eq_false (by omega)
    rw [hd]
    node on Since.start ho with n q hn s0
    have hq := s0.1
    build plain_adds D M deepest hs hq c h3.left on s0 with x' q1 s1
    have hq1 := s1.1
    build hblock q1 _ _ _ (deep - 1) a hq1 g3 h3.right on s1 with x' q2 s2
    have hq2 := s2.1
    rw [wp_must]
    refine ⟨fun _ _ => (by intro _ h; cases h), fun b1 e1 => ?_⟩
    rw [hends b1 e1]
    unfold Lower.stmt
    dsimp only
    cases a.ends with
    | true =>
      this
      tidy
      build close_adds _ 0 hn s2 on Since.start ho with x' q3 s3
      intro _ h; cases h
      rw [ite_eq_left trivial]
      simp only [Tree.words, forest_cons, forest_nil, List.append_nil, List.append_assoc, List.nil_append] at s3 ⊢
      exact s3
    | false =>
      other
      build hnothing q2 _ _ _ (deep - 1) hq2 g3 on s2 with x' q3 s3
      have hq3 := s3.1
      other
      tidy
      build g2 q3 hq3 on s3 with x' q4 s4
      generalize a.leaves = l at s4 ⊢
      cases l with
      | true =>
        this
        build close_adds _ 0 hn s4 on Since.start ho with x' q5 s5
        intro _ h; cases h
        simp only [Tree.words, forest_cons, forest_nil, List.append_nil, List.append_assoc, List.nil_append] at s5 ⊢
        exact s5
      | false =>
        other
        build close_adds _ 0 hn s4 on Since.start ho with x' q5 s5
        intro _ h; cases h
        simp only [Tree.words, forest_cons, forest_nil, List.append_nil, List.append_assoc, List.nil_append] at s5 ⊢
        exact s5
  | choose c a b =>
    obtain ⟨h1, -, h2, -, h3⟩ := node_at (ks := [c.tree, a.tree, b.tree]) hs h
    rw [words_len, forest_cons, forest_cons, forest_one, len_append, len_append] at h2
    rw [forest_cons, forest_cons, forest_one] at h3
    obtain ⟨h4, -⟩ := past_at hs h3.left
    obtain ⟨h5, -⟩ := past_at hs h3.right.left
    have he : k + (3 + (c.tree.words.len + (a.tree.words.len + b.tree.words.len))) =
      k + 3 + c.tree.words.len + a.tree.words.len + b.tree.words.len := by omega
    obtain ⟨g1, g2, g3⟩ := if_block D M hf hs h3.right (by rw [len_append, ← Int.add_assoc]) ((block_finds a).append (block_finds b))
    have hends := ends_block deepest a hs h3.right.left
    have hends' := ends_block deepest b hs h3.right.right
    have hp := words_pos b.tree
    rw [h2, he, h4, h5, g1]
    have hd : Gab'.dec (k + 3 + c.tree.words.len + a.tree.words.len < k + 3 + c.tree.words.len + a.tree.words.len +
      b.tree.words.len) = true := decide_eq_true (by omega)
    rw [hd]
    node on Since.start ho with n q hn s0
    have hq := s0.1
    build plain_adds D M deepest hs hq c h3.left on s0 with x' q1 s1
    have hq1 := s1.1
    build hblock q1 _ _ _ (deep - 1) a hq1 g3 h3.right.left on s1 with x' q2 s2
    have hq2 := s2.1
    rw [wp_must]
    refine ⟨fun _ _ => (by intro _ h; cases h), fun b1 e1 => ?_⟩
    rw [hends b1 e1, ite_eq_right (fun h => h.2 trivial)]
    build hblock q2 _ _ _ (deep - 1) b hq2 g3 h3.right.right on s2 with x' q3 s3
    have hq3 := s3.1
    unfold Lower.stmt
    dsimp only
    refine wp_join (P := fun q => q = q3 ∧ (a.ends && b.ends) = false) ?_ ?_
    · cases a.ends with
      | false => other; exact ⟨rfl, rfl⟩
      | true =>
        this
        rw [wp_must]
        refine ⟨fun _ _ => (by intro _ h; cases h), fun b2 e2 => ?_⟩
        rw [hends' b2 e2]
        cases b.ends with
        | false => other; exact ⟨rfl, rfl⟩
        | true =>
          this
          tidy
          build close_adds _ 0 hn s3 on Since.start ho with x' q4 s4
          intro _ h; cases h
          rw [ite_eq_left (show (true && true) = true from rfl)]
          simp only [Tree.words, forest_cons, forest_nil, List.append_nil, List.append_assoc, List.nil_append] at s4 ⊢
          exact s4
    · rintro _ ⟨rfl, hboth⟩
      rw [hboth, ite_eq_right (show ¬ false = true by decide)]
      tidy
      build g2 _ hq3 on s3 with x' q4 s4
      generalize (a.leaves || b.leaves) = l at s4 ⊢
      cases l with
      | true =>
        this
        build close_adds _ 0 hn s4 on Since.start ho with x' q5 s5
        intro _ h; cases h
        simp only [Tree.words, forest_cons, forest_nil, List.append_nil, List.append_assoc, List.nil_append] at s5 ⊢
        exact s5
      | false =>
        other
        build close_adds _ 0 hn s4 on Since.start ho with x' q5 s5
        intro _ h; cases h
        simp only [Tree.words, forest_cons, forest_nil, List.append_nil, List.append_assoc, List.nil_append] at s5 ⊢
        exact s5
  | _ => cases hx
