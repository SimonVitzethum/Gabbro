import Decl
/-! # Every declaration -/
open Gab' Spec Source

variable (D : Desk) {s : Wds} (hs : Good s)

theorem numbered_same {β : Type} (f : β → Tree) (n : Nat) (xs : List β) :
    numbered (fun _ x => (f x).words) n xs = forest (xs.map f) := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih => unfold numbered; rw [ih]; rfl

def memberTree (m : Name × Ty) : Tree := .node Prog.source.MEMBER m.1 [m.2.tree]
def memberOf (m : Name × Ty) : Tree := .node Prog.pattern.MEMBER_OF m.1 [Lower.type D m.2]
def setterOf (i : Item) (m : Name × Ty) : Tree := .node Prog.pattern.SETTER m.1
  [Lower.global D i Prog.pattern.DECLARED, Lower.type D m.2, Lower.global D i Prog.pattern.GLOBAL]

include hs in
theorem record_adds {k : Int} {o : Wds} (i : Item) (ms : List (Name × Ty)) (h : At s.all k (Decl.record i ms).tree.words)
    (ho : Good o) : Adds o (Lower.record D i ms).words (Prog.«lower».record_type D s k o) := by
  obtain ⟨-, h1, h2, -, h3⟩ := node_at (ks := ms.map memberTree) hs h
  rw [words_len] at h2
  unfold Prog.«lower».record_type
  hide deep := Prog.tree.DEEPEST
  refine body_of ?_
  rw [wp_ite]
  refine ⟨fun _ => (by intro _ h; cases h), fun _ => ?_⟩
  rw [h1, h2]
  node on Since.start ho with n q hn s0
  build global_adds D i _ q on s0 with x q1 s1
  node on s1 with n' q' hn' s0'
  have hq' := s0'.1
  refine count_loop (low := fun _ m => (memberOf D m).words) q' hq' ms (k + 3) h3 (by omega) ?_ ?_
  · intro m o c j ho h he
    obtain ⟨-, h5, -, -, h6⟩ := node_at (ks := [m.2.tree]) hs h
    obtain ⟨h7, h8, -⟩ := past_at hs h
    rw [forest_one] at h6
    tidy
    rw [wp_ite]
    refine ⟨fun _ => (by intro _ h; cases h), fun _ => ?_⟩
    node on Since.start ho with n q hn s0
    have hq := s0.1
    build type_adds D m.2 deep hs hq h6 on s0 with x q1 s1
    rw [h5]
    build close_adds _ m.1 hn s1 on Since.start ho with x q2 s2
    rw [h7, ite_eq_right (by omega)]
    refine ⟨?_, rfl, rfl⟩
    unfold memberOf; flat at s2; exact s2
  · intro q2 c s2 hc
    rw [numbered_same (memberOf D)] at s2
    tidy
    build close_adds _ 0 hn' s2 on s1 with x q3 s3
    node on s3 with n2 q4 hn2 s4
    have hq4 := s4.1
    refine kids_loop (low := fun m => (setterOf D i m).words) q4 hq4 ms (k + 3) h3 (by omega) ?_ ?_
    · intro m o j ho h he
      obtain ⟨-, h5, -, -, h6⟩ := node_at (ks := [m.2.tree]) hs h
      obtain ⟨h7, h8, -⟩ := past_at hs h
      rw [forest_one] at h6
      tidy
      rw [wp_ite]
      refine ⟨fun _ => (by intro _ h; cases h), fun _ => ?_⟩
      node on Since.start ho with n q hn s0
      build global_adds D i _ q on s0 with x q1 s1
      have hq1 := s1.1
      build type_adds D m.2 deep hs hq1 h6 on s1 with x q2 s2
      build global_adds D i _ q2 on s2 with x q3 s3
      rw [h5]
      build close_adds _ m.1 hn s3 on Since.start ho with x q4 s4
      rw [h7, ite_eq_right (by omega)]
      refine ⟨?_, rfl⟩
      unfold setterOf; flat at s4; exact s4
    · intro q5 s5
      rw [forest_flat] at s5
      tidy
      build close_adds _ 0 hn2 s5 on s3 with x q6 s6
      unfold Lower.record
      have hm : (c : Int) > Prog.«lower».MANY ↔ ms.length > 24 := by
        rw [hc]; show ((ms.length : Nat) : Int) > 24 ↔ _; omega
      rw [wp_ite]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · build close_adds _ 0 hn s6 on Since.start ho with x q7 s7
        intro _ h'; cases h'
        rw [ite_eq_left (hm.1 h)]; flat at s7; exact s7
      · build close_adds _ 0 hn s6 on Since.start ho with x q7 s7
        intro _ h'; cases h'
        rw [ite_eq_right (fun h' => h (hm.2 h'))]; flat at s7; exact s7

def caseTree (c : Name × List Ty) : Tree := .node Prog.source.CASE_OF c.1 (c.2.map Ty.tree)
def carried (t : Ty) : Tree := .node Prog.pattern.CARRIED 0 [Lower.type D t]
def caseOf (c : Name × List Ty) : Tree := .node Prog.pattern.CASE_OF c.1 (c.2.map (carried D))

include hs in
theorem union_adds {k : Int} {o : Wds} (i : Item) (cs : List (Name × List Ty)) (h : At s.all k (Decl.union i cs).tree.words)
    (ho : Good o) : Adds o (Lower.union D i cs).words (Prog.«lower».union_type D s k o) := by
  obtain ⟨-, h1, h2, -, h3⟩ := node_at (ks := cs.map caseTree) hs h
  rw [words_len] at h2
  unfold Prog.«lower».union_type
  hide deep := Prog.tree.DEEPEST
  refine body_of ?_
  rw [wp_ite]
  refine ⟨fun _ => (by intro _ h; cases h), fun _ => ?_⟩
  rw [h1, h2]
  node on Since.start ho with n q hn s0
  build global_adds D i _ q on s0 with x q1 s1
  node on s1 with n' q' hn' s0'
  have hq' := s0'.1
  refine kids_loop (low := fun c => (caseOf D c).words) q' hq' cs (k + 3) h3 (by omega) ?_ ?_
  · intro c o j ho h he
    obtain ⟨-, h5, h9, -, h6⟩ := node_at (ks := c.2.map Ty.tree) hs h
    obtain ⟨h7, h8, -⟩ := past_at hs h
    rw [words_len] at h9
    tidy
    rw [wp_ite]
    refine ⟨fun _ => (by intro _ h; cases h), fun _ => ?_⟩
    rw [ite_eq_right (by omega)]
    node on Since.start ho with n q hn s0
    have hq := s0.1
    refine kids_loop (low := fun t => (carried D t).words) q hq c.2 (j + 3) h6 (by omega) ?_ ?_
    · intro t o j ho h he
      obtain ⟨h7, h8, -⟩ := past_at hs h
      tidy
      rw [wp_ite]
      refine ⟨fun _ => (by intro _ h; cases h), fun _ => ?_⟩
      node on Since.start ho with n q hn s0
      have hq := s0.1
      build type_adds D t deep hs hq h on s0 with x q1 s1
      build close_adds _ 0 hn s1 on Since.start ho with x q2 s2
      rw [h7, ite_eq_right (by omega)]
      refine ⟨?_, rfl⟩
      unfold carried; flat at s2; exact s2
    · intro q2 s2
      rw [forest_flat] at s2
      tidy
      rw [h5]
      build close_adds _ c.1 hn s2 on Since.start ho with x q3 s3
      rw [h7]
      exact ⟨s3, rfl⟩
  · intro q2 s2
    rw [forest_flat] at s2
    tidy
    build close_adds _ 0 hn' s2 on s1 with x q3 s3
    build close_adds _ 0 hn s3 on Since.start ho with x q4 s4
    intro _ h; cases h
    unfold Lower.union; flat at s4; exact s4

include hs in
theorem constant_adds {k : Int} {o : Wds} (i : Item) (t : Ty) (e : Expr) (h : At s.all k (Decl.constant i t e).tree.words)
    (ho : Good o) : Adds o (Lower.constant D i t e).words (Prog.«lower».constant D s k o) := by
  obtain ⟨-, h1, -, -, h3⟩ := node_at (ks := [t.tree, e.tree]) hs h
  rw [forest_cons, forest_one] at h3
  obtain ⟨h4, -⟩ := past_at hs h3.left
  unfold Prog.«lower».constant
  hide deep := Prog.tree.DEEPEST
  refine body_of ?_
  rw [wp_ite]
  refine ⟨fun _ => (by intro _ h; cases h), fun _ => ?_⟩
  rw [h1]
  node on Since.start ho with n q hn s0
  build global_adds D i _ q on s0 with x q1 s1
  have hq1 := s1.1
  build type_adds D t deep hs hq1 h3.left on s1 with x q2 s2
  have hq2 := s2.1
  rw [h4]
  build value_adds D ⟨i, false, 0, false⟩ deep hs hq2 e h3.right on s2 with x q3 s3
  build close_adds _ 0 hn s3 on Since.start ho with x q4 s4
  intro _ h; cases h
  unfold Lower.constant; flat at s4; exact s4

theorem used_all (hs : Good s) {ts : List Tree} (h : s.all = forest ts) : At s.all 0 (forest ts) ∧ 0 + (forest ts).len = s.used := by
  have h1 := hs.len
  refine ⟨⟨Int.le_refl _, len_nonneg _, [], ?_⟩, by rw [← h, h1]; omega⟩
  rw [List.append_nil, h]; rfl

include hs in
/-- What the program writes for one declaration, if it writes anything. -/
theorem trees_adds {o : Wds} (d : Decl) (h : s.all = d.tree.words) (ho : Good o) :
    Adds o (Lower.declaration D d).words (Prog.«lower».trees D s false o) := by
  have h0 := (used_all hs (ts := [d.tree]) (by rw [forest_one]; exact h)).1
  rw [forest_one] at h0
  have hf := fun f (h : At s.all 0 (Function.tree f).words) => function_adds D hs f h ho
  have hr := fun i ms (h : At s.all 0 (Decl.record i ms).tree.words) => record_adds D hs i ms h ho
  have hu := fun i cs (h : At s.all 0 (Decl.union i cs).tree.words) => union_adds D hs i cs h ho
  have hc := fun i t e (h : At s.all 0 (Decl.constant i t e).tree.words) => constant_adds D hs i t e h ho
  unfold Prog.«lower».trees
  cover ff := Prog.«lower».function at hf
  cover fr := Prog.«lower».record_type at hr
  cover fu := Prog.«lower».union_type at hu
  cover fc := Prog.«lower».constant at hc
  refine body_of ?_
  other
  tidy
  cases d with
  | function f =>
    rw [(node_at hs h0).1]; this
    build hf f h0 on Since.start ho with x q1 s1
    intro _ h; cases h; exact s1
  | record i ms =>
    rw [(node_at hs h0).1]; this
    build hr i ms h0 on Since.start ho with x q1 s1
    intro _ h; cases h; exact s1
  | union i cs =>
    rw [(node_at hs h0).1]; this
    build hu i cs h0 on Since.start ho with x q1 s1
    intro _ h; cases h; exact s1
  | constant i t e =>
    rw [(node_at hs h0).1]; other
    build hc i t e h0 on Since.start ho with x q1 s1
    intro _ h; cases h; exact s1
