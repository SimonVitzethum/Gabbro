import Effect
/-! # Every statement and every block -/
open Gab' Spec Source

variable (D : Desk) (M : Self) {s : Wds} (hs : Good s) (m : Nat)

theorem option_expr {k e : Int} (x : Option Expr) (h : At s.all k (forest (x.map Expr.tree).toList))
    (he : e = k + (forest (x.map Expr.tree).toList).len) : (e > k ↔ x.isSome = true) := by
  cases x with
  | none => have : (forest (Option.map Expr.tree none).toList).len = 0 := rfl; exact ⟨fun h => by omega, fun h => by cases h⟩
  | some x =>
    have h1 : forest (Option.map Expr.tree (some x)).toList = x.tree.words := forest_one _
    rw [h1] at he; have := words_pos x.tree; exact ⟨fun _ => rfl, fun _ => by omega⟩

include hs in
theorem statement_step (ih : LinesOwe D M s (Prog.«lower.lines».repeated.tie' m)) :
    ∀ o k f A deep (x : Stmt), Good o → Stands D M s f A → At s.all k x.tree.words →
      Adds o (forest (Lower.stmt D M.me A x)) ((Prog.«lower.lines».repeated.tie' (m + 1)).2.2.2.2.1 D M s k f o deep) := by
  intro o k f A deep x ho hf h
  have hloop := ih.loop
  have hchoice := ih.choice
  have heffect := ih.effect
  conv in Prog.«lower.lines».repeated.tie' (m + 1) => whnf
  have hput := fun p new t (hg : Given D M s new t) k (h : At s.all k (Spot.tree p).words) => put_adds D M p hs ho hg h
  obtain ⟨put, hd⟩ : ∃ d, d = Prog.«lower.lines».put := ⟨_, rfl⟩
  rw [← hd] at hput ⊢
  clear hd
  have hgive := fun row new t (hg : Given D M s new t) => give_adds D M row ho hg hf.backs
  obtain ⟨give, hd⟩ : ∃ d, d = Prog.«lower.lines».give := ⟨_, rfl⟩
  rw [← hd] at hgive ⊢
  clear hd
  hide deepest := Prog.tree.DEEPEST
  generalize Prog.«lower.lines».repeated.tie' m = F at hloop hchoice heffect ⊢
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := F
  dsimp only at hloop hchoice heffect ⊢
  refine body_of ?_
  rw [wp_ite]
  refine ⟨fun _ => (by intro _ h; cases h), fun _ => ?_⟩
  cases x with
  | effect t g xs h' =>
    rw [(node_at (ks := [t.tree, callTree g xs, h'.tree]) hs h).1]; this
    build heffect o k f A (deep - 1) _ rfl ho hf h on Since.start ho with x' q1 s1
    intro _ h; cases h; exact s1
  | set p e =>
    obtain ⟨h1, -, -, -, h3⟩ := node_at (ks := [p.tree, e.tree]) hs h
    rw [forest_cons, forest_one] at h3
    rw [h1, (past_at hs h3.left).1]; this
    tidy
    build hput p _ _ (given_value D M e hs h3.right) _ h3.left on Since.start ho with x' q1 s1
    intro _ h; cases h; unfold Lower.stmt; rw [forest_one]; exact s1
  | ret e =>
    obtain ⟨h1, -, h2, -, h3⟩ := node_at (ks := (e.map Expr.tree).toList) hs h
    have h4 := option_expr (s := s) (e := Prog.tree.past s k) e h3 (by rw [h2, words_len]; omega)
    rw [h1]; this
    unfold Lower.stmt
    cases e with
    | none =>
      rw [ite_eq_right (fun h => by have := h4.1 h; cases this)]
      tidy
      build hgive _ _ _ (given_leaf D M s Prog.pattern.UNIT_VALUE 0 (by decide)) on Since.start ho with x' q1 s1
      intro _ h; cases h; rw [forest_one]; exact s1
    | some e =>
      have h5 : At s.all (k + 3) e.tree.words := by have := h3; rwa [show forest (Option.map Expr.tree (some e)).toList = e.tree.words from forest_one _] at this
      rw [ite_eq_left (h4.2 rfl)]
      tidy
      build hgive _ _ _ (given_value D M e hs h5) on Since.start ho with x' q1 s1
      intro _ h; cases h; rw [forest_one]; exact s1
  | fail e =>
    obtain ⟨h1, -, -, -, h3⟩ := node_at (ks := [e.tree]) hs h
    rw [forest_one] at h3
    rw [h1]; this
    tidy
    build hgive _ _ _ (given_value D M e hs h3) on Since.start ho with x' q1 s1
    intro _ h; cases h; unfold Lower.stmt; rw [forest_one]; exact s1
  | stop =>
    rw [(node_at (ks := []) hs h).1]; this
    build leave_adds D _ ho hf.loop on Since.start ho with x' q1 s1
    intro _ h; cases h; unfold Lower.stmt; rw [forest_one]; exact s1
  | again =>
    rw [(node_at (ks := []) hs h).1]; this
    build leave_adds D _ ho hf.loop on Since.start ho with x' q1 s1
    intro _ h; cases h; unfold Lower.stmt; rw [forest_one]; exact s1
  | when c a =>
    rw [(node_at (ks := [c.tree, a.tree]) hs h).1]; this
    build hchoice o k f A (deep - 1) _ rfl ho hf h on Since.start ho with x' q1 s1
    intro _ h; cases h; exact s1
  | choose c a b =>
    rw [(node_at (ks := [c.tree, a.tree, b.tree]) hs h).1]; this
    build hchoice o k f A (deep - 1) _ rfl ho hf h on Since.start ho with x' q1 s1
    intro _ h; cases h; exact s1
  | «while» c d b =>
    rw [(node_at (ks := [c.tree, d.tree, b.tree]) hs h).1]; this
    build hloop o k (deep - 1) A _ rfl ho hf.backs h on Since.start ho with x' q1 s1
    intro _ h; cases h; exact s1
  | «for» x a z b =>
    rw [(node_at (ks := [Source.binder x, a.tree, z.tree, b.tree]) hs h).1]; this
    build hloop o k (deep - 1) A _ rfl ho hf.backs h on Since.start ho with x' q1 s1
    intro _ h; cases h; exact s1
  | each x xs b =>
    rw [(node_at (ks := [Source.binder x, xs.tree, b.tree]) hs h).1]; this
    build hloop o k (deep - 1) A _ rfl ho hf.backs h on Since.start ho with x' q1 s1
    intro _ h; cases h; exact s1
  | bind x e t =>
    obtain ⟨h1, -, h2, -, h3⟩ := node_at (ks := Source.binder x :: e.tree :: (t.map Ty.tree).toList) hs h
    rw [words_len, forest_cons, forest_cons, len_append, len_append] at h2
    rw [forest_cons, forest_cons] at h3
    obtain ⟨h4, -⟩ := past_at hs h3.left
    obtain ⟨h5, -⟩ := past_at hs h3.right.left
    have h6 := h3.right.right
    rw [h1]; other
    node on Since.start ho with n q hn s0
    have hq := s0.1
    build binder_adds x hs hq h3.left on s0 with x' q1 s1
    have hq1 := s1.1
    rw [h4]
    build value_adds D M deepest hs hq1 e h3.right.left on s1 with x' q2 s2
    have hq2 := s2.1
    rw [h5, h2]
    unfold Lower.stmt
    cases t with
    | none =>
      have : (forest (Option.map Ty.tree none).toList).len = 0 := rfl
      rw [ite_eq_right (by omega)]
      build close_adds _ 0 hn s2 on Since.start ho with x' q3 s3
      intro _ h; cases h
      simp only [Tree.words, forest_cons, forest_nil, List.append_nil, List.append_assoc, List.nil_append] at s3 ⊢
      exact s3
    | some t =>
      have h7 : forest (Option.map Ty.tree (some t)).toList = t.tree.words := forest_one _
      rw [h7] at h6 ⊢
      have := words_pos t.tree
      rw [ite_eq_left (by omega)]
      tidy
      build type_adds D t deepest hs hq2 h6 on s2 with x' q3 s3
      build close_adds _ 0 hn s3 on Since.start ho with x' q4 s4
      intro _ h; cases h
      simp only [Tree.words, forest_cons, forest_nil, List.append_nil, List.append_assoc, List.nil_append] at s4 ⊢
      exact s4

theorem stmts_flat (A : Lower.Around) (ss : List Stmt) :
    forest (Lower.stmts D M.me A ss) = ss.flatMap fun x => forest (Lower.stmt D M.me A x) := by
  induction ss with
  | nil => rfl
  | cons x ss ih => unfold Lower.stmts; rw [forest_append, ih]; rfl

include hs in
theorem block_step (ih : LinesOwe D M s (Prog.«lower.lines».repeated.tie' m)) :
    ∀ o k f A deep (b : Block), Good o → Stands D M s f A → At s.all k b.tree.words →
      Adds o (Lower.block D M.me A b).words ((Prog.«lower.lines».repeated.tie' (m + 1)).2.2.2.2.2 D M s k true f o deep) := by
  intro o k f A deep b ho hf h
  have hstatement := ih.statement
  conv in Prog.«lower.lines».repeated.tie' (m + 1) => whnf
  have htail := hf.tail
  obtain ⟨tail, hd⟩ : ∃ d, d = Prog.«lower.lines».tail := ⟨_, rfl⟩
  rw [← hd] at htail ⊢
  clear hd
  hide deepest := Prog.tree.DEEPEST
  generalize Prog.«lower.lines».repeated.tie' m = F at hstatement ⊢
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := F
  dsimp only at hstatement ⊢
  refine body_of ?_
  rw [wp_ite]
  refine ⟨fun _ => (by intro _ h; cases h), fun _ => ?_⟩
  have hends := ends_block deepest b hs h
  obtain ⟨ss⟩ := b
  obtain ⟨-, -, h2, -, h3⟩ := node_at (ks := stmtTrees ss) hs h
  rw [words_len, stmtTrees_map] at h2
  rw [stmtTrees_map] at h3
  node on Since.start ho with n q hn s0
  have hq := s0.1
  rw [h2]
  refine wp_join (P := fun p => Since q (forest (Lower.stmts D M.me A ss)) p.1 ∧ p.2 = lastEnds ss) ?_ ?_
  · this
    tidy
    refine kids_loop (low := fun x => forest (Lower.stmt D M.me A x)) q hq ss (k + 3) h3 (by omega) ?_ ?_
    · intro x o i ho h he
      obtain ⟨h4, h5, -⟩ := past_at hs h
      tidy
      build hstatement o i f A (deep - 1) x ho hf h on Since.start ho with x' q1 s1
      rw [h4, ite_eq_right (by omega)]
      exact ⟨s1, rfl⟩
    · intro q1 s1
      tidy
      rw [wp_must]
      refine ⟨fun _ _ => (by intro _ h; cases h), fun b1 e1 => ?_⟩
      exact ⟨by rw [stmts_flat]; exact s1, hends b1 e1⟩
  · rintro ⟨q1, b1⟩ ⟨s1, h1⟩
    dsimp only at s1 h1
    subst h1
    have hq1 := s1.1
    tidy
    unfold Lower.block
    refine wp_join (P := fun q2 => Since q (forest (Lower.stmts D M.me A ss ++ if lastEnds ss = true then [] else [A.tail])) q2) ?_ ?_
    · cases lastEnds ss with
      | true => other; rw [ite_eq_left rfl, List.append_nil]; exact s1
      | false =>
        this
        build htail q1 hq1 on s1 with x' q2 s2
        rw [ite_eq_right (show ¬ false = true by decide), forest_append, forest_one]; exact s2
    · intro q2 s2
      tidy
      build close_adds _ 0 hn s2 on Since.start ho with x' q3 s3
      intro _ h; cases h; exact s3

theorem nothing_step : ∀ o k f A deep, Good o → Stands D M s f A →
      Adds o (Tree.node Prog.pattern.LINES 0 [A.tail]).words
        ((Prog.«lower.lines».repeated.tie' (m + 1)).2.2.2.2.2 D M s k false f o deep) := by
  intro o k f A deep ho hf
  conv in Prog.«lower.lines».repeated.tie' (m + 1) => whnf
  have htail := hf.tail
  obtain ⟨tail, hd⟩ : ∃ d, d = Prog.«lower.lines».tail := ⟨_, rfl⟩
  rw [← hd] at htail ⊢
  clear hd
  hide deepest := Prog.tree.DEEPEST
  generalize Prog.«lower.lines».repeated.tie' m = F
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := F
  dsimp only
  refine body_of ?_
  rw [wp_ite]
  refine ⟨fun _ => (by intro _ h; cases h), fun _ => ?_⟩
  node on Since.start ho with n q hn s0
  have hq := s0.1
  other
  tidy
  this
  build htail q hq on s0 with x' q1 s1
  build close_adds _ 0 hn s1 on Since.start ho with x' q2 s2
  intro _ h; cases h; unfold Tree.words; rw [forest_one]; exact s2

include hs in
/-- All six functions write just what `Lower` says, however deep. -/
theorem lines_owe : LinesOwe D M s (Prog.«lower.lines».repeated.tie' m) := by
  induction m with
  | zero => constructor <;> intros <;> (intro _ h; cases h)
  | succ m ih =>
    exact ⟨loop_step D M hs m ih, choice_step D M hs m ih, handler_step D M hs m ih, effect_step D M hs m ih,
      statement_step D M hs m ih, block_step D M hs m ih, nothing_step D M m⟩

theorem block_adds {k : Int} {o : Wds} {f : Frame} {A : Lower.Around} (deep : Int) (b : Block) (hs : Good s) (ho : Good o)
    (hf : Stands D M s f A) (h : At s.all k b.tree.words) :
    Adds o (Lower.block D M.me A b).words (Prog.«lower.lines».block D M s k true f o deep) :=
  (lines_owe D M hs _).block o k f A deep b ho hf h
