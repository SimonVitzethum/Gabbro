import Back
/-! # Statements become the lines that `Lower` says -/
open Gab' Spec Source

abbrev Out := Except Trouble Unit × Wds
abbrev Frame := Prog.«lower.lines».Frame
abbrev LoopF := Desk → Self → Wds → Int → Wds → Int → Out
abbrev FrameF := Desk → Self → Wds → Int → Frame → Wds → Int → Out
abbrev BlockF := Desk → Self → Wds → Int → Bool → Frame → Wds → Int → Out

def Source.Stmt.isIf : Stmt → Bool | .when .. | .choose .. => true | _ => false
def Source.Stmt.isLoop : Stmt → Bool | .while .. | .for .. | .each .. => true | _ => false
def Source.Stmt.isEffect : Stmt → Bool | .effect .. => true | _ => false

/-- What the six functions owe that call each other. -/
structure LinesOwe (D : Desk) (M : Self) (s : Wds) (F : LoopF × FrameF × FrameF × FrameF × FrameF × BlockF) : Prop where
  loop : ∀ o k deep A (x : Stmt), x.isLoop = true → Good o → Backs s M A.backs → At s.all k x.tree.words →
    Adds o (forest (Lower.stmt D M.me A x)) (F.1 D M s k o deep)
  choice : ∀ o k f A deep (x : Stmt), x.isIf = true → Good o → Stands D M s f A → At s.all k x.tree.words →
    Adds o (forest (Lower.stmt D M.me A x)) (F.2.1 D M s k f o deep)
  handler : ∀ o k f A deep (h : Handler), h.isNone = false → Good o → Stands D M s f A → At s.all k h.tree.words →
    Adds o (Lower.handler D M.me A h).words (F.2.2.1 D M s k f o deep)
  effect : ∀ o k f A deep (x : Stmt), x.isEffect = true → Good o → Stands D M s f A → At s.all k x.tree.words →
    Adds o (forest (Lower.stmt D M.me A x)) (F.2.2.2.1 D M s k f o deep)
  statement : ∀ o k f A deep (x : Stmt), Good o → Stands D M s f A → At s.all k x.tree.words →
    Adds o (forest (Lower.stmt D M.me A x)) (F.2.2.2.2.1 D M s k f o deep)
  block : ∀ o k f A deep (b : Block), Good o → Stands D M s f A → At s.all k b.tree.words →
    Adds o (Lower.block D M.me A b).words (F.2.2.2.2.2 D M s k true f o deep)
  nothing : ∀ o k f A deep, Good o → Stands D M s f A →
    Adds o (Tree.node Prog.pattern.LINES 0 [A.tail]).words (F.2.2.2.2.2 D M s k false f o deep)

variable (D : Desk) (M : Self) {s : Wds} (hs : Good s) (m : Nat)

/-- The part of all three loops behind what stands in front of the block. -/
theorem loop_block {k : Int} {B : List Tree} (b : Block) (hb : Backs s M B) (hs : Good s) (h : At s.all k b.tree.words) :
    let st := Lower.state D b.writes b.makes
    Prog.source.leaves s k (k + b.tree.words.len) = b.leaves ∧ Hands D s k (k + b.tree.words.len) st ∧
      Stands D M s (if b.leaves then Prog.«lower.lines».Frame.set'tail ⟨Prog.pattern.TUPLE, k, k + b.tree.words.len, k,
        k + b.tree.words.len⟩ Prog.pattern.GO else ⟨Prog.pattern.TUPLE, k, k + b.tree.words.len, k, k + b.tree.words.len⟩)
        ⟨Lower.onward b.leaves st, st, B⟩ := by
  have h1 := block_finds b
  have h2 := state_hands D hs h rfl h1
  exact ⟨finds_leaves hs h rfl h1, h2, Stands.inner hb h2 h2 b.leaves⟩

theorem form_eq (r : Int) (l : Bool) : (if l = true then r + 1 else r) = r + if l = true then 1 else 0 := by
  cases l
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), Int.add_zero]
  · rw [ite_eq_left rfl, ite_eq_left rfl]

include hs in
theorem loop_step (ih : LinesOwe D M s (Prog.«lower.lines».repeated.tie' m)) :
    ∀ o k deep A (x : Stmt), x.isLoop = true → Good o → Backs s M A.backs → At s.all k x.tree.words →
      Adds o (forest (Lower.stmt D M.me A x)) ((Prog.«lower.lines».repeated.tie' (m + 1)).1 D M s k o deep) := by
  intro o k deep A x hx ho hb h
  have hblock := ih.block
  conv in Prog.«lower.lines».repeated.tie' (m + 1) => whnf
  generalize Prog.«lower.lines».repeated.tie' m = F at hblock ⊢
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := F
  dsimp only at hblock ⊢
  hide deepest := Prog.tree.DEEPEST
  refine body_of ?_
  rw [wp_ite]
  refine ⟨fun _ => (by intro _ h; cases h), fun _ => ?_⟩
  cases x with
  | «while» c d b =>
    obtain ⟨h1, -, h2, -, h3⟩ := node_at (ks := [c.tree, d.tree, b.tree]) hs h
    rw [words_len, forest_cons, forest_cons, forest_one, len_append, len_append] at h2
    rw [forest_cons, forest_cons, forest_one] at h3
    obtain ⟨h4, -⟩ := past_at hs h3.left
    obtain ⟨h5, -⟩ := past_at hs h3.right.left
    have h6 := h3.right.right
    have he : k + (3 + (c.tree.words.len + (d.tree.words.len + b.tree.words.len))) =
      k + 3 + c.tree.words.len + d.tree.words.len + b.tree.words.len := by omega
    obtain ⟨g1, g2, g3⟩ := loop_block D M b hb hs h6
    node on Since.start ho with n q hn s0
    have hq := s0.1
    rw [h1, h2, he, h4, h5]
    this
    build plain_adds D M deepest hs hq c h3.left on s0 with x q1 s1
    have hq1 := s1.1
    build plain_adds D M deepest hs hq1 d h3.right.left on s1 with x q2 s2
    have hq2 := s2.1
    other
    tidy
    rw [g1]
    build hblock q2 _ _ _ (deep - 1) b hq2 g3 h6 on s2 with x q3 s3
    have hq3 := s3.1
    build g2 q3 hq3 on s3 with x q4 s4
    build close_adds _ 0 hn s4 on Since.start ho with x q5 s5
    intro _ h; cases h
    unfold Lower.stmt Lower.inLoop
    generalize b.leaves = l at s5 ⊢
    simp only [Tree.words, forest_cons, forest_nil, List.append_nil, List.append_assoc, List.nil_append, ite_true] at s5 ⊢
    rw [form_eq] at s5; exact s5
  | «for» x a z b =>
    obtain ⟨h1, -, h2, -, h3⟩ := node_at (ks := [Source.binder x, a.tree, z.tree, b.tree]) hs h
    rw [words_len, forest_cons, forest_cons, forest_cons, forest_one, len_append, len_append, len_append] at h2
    rw [forest_cons, forest_cons, forest_cons, forest_one] at h3
    obtain ⟨h4, -⟩ := past_at hs h3.left
    obtain ⟨h5, -⟩ := past_at hs h3.right.left
    obtain ⟨h5', -⟩ := past_at hs h3.right.right.left
    have h6 := h3.right.right.right
    have he : k + (3 + ((Source.binder x).words.len + (a.tree.words.len + (z.tree.words.len + b.tree.words.len)))) =
      k + 3 + (Source.binder x).words.len + a.tree.words.len + z.tree.words.len + b.tree.words.len := by omega
    obtain ⟨g1, g2, g3⟩ := loop_block D M b hb hs h6
    node on Since.start ho with n q hn s0
    have hq := s0.1
    rw [h1, h2, he, h4, h5]
    other
    build binder_adds x hs hq h3.left on s0 with x' q0 s0'
    have hq0 := s0'.1
    build plain_adds D M deepest hs hq0 a h3.right.left on s0' with x' q1 s1
    have hq1 := s1.1
    this
    build plain_adds D M deepest hs hq1 z h3.right.right.left on s1 with x' q2 s2
    have hq2 := s2.1
    rw [h5', g1]
    build hblock q2 _ _ _ (deep - 1) b hq2 g3 h6 on s2 with x' q3 s3
    have hq3 := s3.1
    build g2 q3 hq3 on s3 with x' q4 s4
    build close_adds _ 0 hn s4 on Since.start ho with x q5 s5
    intro _ h; cases h
    unfold Lower.stmt Lower.inLoop
    generalize b.leaves = l at s5 ⊢
    simp only [Tree.words, forest_cons, forest_nil, List.append_nil, List.append_assoc, List.nil_append, ite_true] at s5 ⊢
    rw [form_eq] at s5; exact s5
  | each x xs b =>
    obtain ⟨h1, -, h2, -, h3⟩ := node_at (ks := [Source.binder x, xs.tree, b.tree]) hs h
    rw [words_len, forest_cons, forest_cons, forest_one, len_append, len_append] at h2
    rw [forest_cons, forest_cons, forest_one] at h3
    obtain ⟨h4, -⟩ := past_at hs h3.left
    obtain ⟨h5, -⟩ := past_at hs h3.right.left
    have h6 := h3.right.right
    have he : k + (3 + ((Source.binder x).words.len + (xs.tree.words.len + b.tree.words.len))) =
      k + 3 + (Source.binder x).words.len + xs.tree.words.len + b.tree.words.len := by omega
    obtain ⟨g1, g2, g3⟩ := loop_block D M b hb hs h6
    node on Since.start ho with n q hn s0
    have hq := s0.1
    rw [h1, h2, he, h4, h5]
    other
    build binder_adds x hs hq h3.left on s0 with x' q1 s1
    have hq1 := s1.1
    build plain_adds D M deepest hs hq1 xs h3.right.left on s1 with x' q2 s2
    have hq2 := s2.1
    other
    tidy
    rw [g1]
    build hblock q2 _ _ _ (deep - 1) b hq2 g3 h6 on s2 with x' q3 s3
    have hq3 := s3.1
    build g2 q3 hq3 on s3 with x' q4 s4
    build close_adds _ 0 hn s4 on Since.start ho with x q5 s5
    intro _ h; cases h
    unfold Lower.stmt Lower.inLoop
    generalize b.leaves = l at s5 ⊢
    simp only [Tree.words, forest_cons, forest_nil, List.append_nil, List.append_assoc, List.nil_append, ite_true] at s5 ⊢
    rw [form_eq] at s5; exact s5
  | _ => cases hx
