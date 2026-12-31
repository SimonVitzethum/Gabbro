import Choice
/-! # A call that fails or writes for its caller -/
open Gab' Spec Source

variable (D : Desk) (M : Self) {s : Wds} (hs : Good s) (m : Nat)

include hs in
theorem handler_step (ih : LinesOwe D M s (Prog.«lower.lines».repeated.tie' m)) :
    ∀ o k f A deep (h : Handler), h.isNone = false → Good o → Stands D M s f A → At s.all k h.tree.words →
      Adds o (Lower.handler D M.me A h).words ((Prog.«lower.lines».repeated.tie' (m + 1)).2.2.1 D M s k f o deep) := by
  intro o k f A deep x hx ho hf h
  have hblock := ih.block
  conv in Prog.«lower.lines».repeated.tie' (m + 1) => whnf
  generalize Prog.«lower.lines».repeated.tie' m = F at hblock ⊢
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := F
  dsimp only at hblock ⊢
  have hgive := fun q (hq : Good q) => give_adds D M (B := A.backs) Prog.source.FAIL hq
    (given_leaf D M s Prog.pattern.FAILURE 0 (by decide)) hf.backs
  obtain ⟨give, hd⟩ : ∃ d, d = Prog.«lower.lines».give := ⟨_, rfl⟩
  rw [← hd] at hgive ⊢
  clear hd
  refine body_of ?_
  rw [wp_ite]
  refine ⟨fun _ => (by intro _ h; cases h), fun _ => ?_⟩
  node on Since.start ho with n q hn s0
  have hq := s0.1
  refine wp_join (P := fun q1 => Adds o (Lower.handler D M.me A x).words (Prog.tree.close q1 n Prog.pattern.HANDLER 0)) ?_ ?_
  · cases x with
    | none => cases hx
    | pass =>
      rw [(node_at (ks := []) hs h).1]
      this
      build leaf_adds q _ 0 on s0 with x' q1 s1
      have hq1 := s1.1
      build hgive q1 hq1 on s1 with x' q2 s2
      have := close_adds Prog.pattern.HANDLER 0 hn s2 ho
      unfold Lower.handler
      simp only [Tree.words, forest_cons, forest_nil, List.append_nil, List.append_assoc, List.nil_append] at this ⊢
      exact this
    | other x b =>
      obtain ⟨h1, -, -, -, h3⟩ := node_at (ks := [Source.binder x, b.tree]) hs h
      rw [forest_cons, forest_one] at h3
      obtain ⟨h4, -⟩ := past_at hs h3.left
      rw [h1, h4]
      other
      build binder_adds x hs hq h3.left on s0 with x' q1 s1
      have hq1 := s1.1
      build hblock q1 _ _ _ (deep - 1) b hq1 hf h3.right on s1 with x' q2 s2
      have := close_adds Prog.pattern.HANDLER 0 hn s2 ho
      unfold Lower.handler
      simp only [Tree.words, forest_cons, forest_nil, List.append_nil, List.append_assoc, List.nil_append] at this ⊢
      exact this
  · intro q1 h1
    tidy
    build h1 on Since.start ho with x' q2 s2
    intro _ h; cases h; exact s2

/-- What stands behind the call for its target. -/
def behind (A : Lower.Around) (fails : Bool) : Target → List Tree
  | .bind x => if fails then [] else [.node Prog.pattern.LET 0 [Lower.binder x, Lower.result]]
  | .to p => [Lower.put D M.me p (leaf (if fails then Prog.pattern.VALUE else Prog.pattern.RESULT) 0)]
  | .returned => [Lower.give M.me A.backs Prog.source.RETURN (leaf (if fails then Prog.pattern.VALUE else Prog.pattern.RESULT) 0)]
  | .nobody => []

/-- The variable that a call gives its value to where it may fail. -/
def taken : Target → Tree
  | .bind x => Lower.binder x
  | _ => leaf Prog.pattern.VALUE 0

def written (f : Item) (xs : List Arg) : List Tree :=
  if xs.any Arg.isLent then .node Prog.pattern.LET 0 [.node Prog.pattern.TUPLE 0 (Lower.result :: Lower.givenBack 0 xs),
    Lower.called D M.me f xs] :: Lower.putBack D M.me 0 xs else []

def must' (A : Lower.Around) (t : Target) (f : Item) (xs : List Arg) (h : Handler) : List Tree :=
  if !h.isNone then [.node Prog.pattern.MUST 0 [if xs.any Arg.isLent then Lower.result else Lower.called D M.me f xs,
    Lower.handler D M.me A h, taken t]] else []

theorem effect_parts (A : Lower.Around) (t : Target) (f : Item) (xs : List Arg) (h : Handler) :
    Lower.stmt D M.me A (.effect t f xs h) = written D M f xs ++ must' D M A t f xs h ++ behind D M A (!h.isNone) t := by
  cases t <;> unfold Lower.stmt <;> rfl

theorem handler_row {k : Int} (h : Handler) (hs : Good s) (h1 : At s.all k h.tree.words) :
    Gab'.dec (Prog.tree.at s k ≠ Prog.source.NOTHING) = !h.isNone := by
  cases h with
  | none => rw [(node_at (ks := []) hs h1).1]; rfl
  | pass => rw [(node_at (ks := []) hs h1).1]; rfl
  | other x b => rw [(node_at (ks := [Source.binder x, b.tree]) hs h1).1]; rfl

def Source.Target.row : Target → Int
  | .nobody => Prog.source.NOTHING
  | .bind _ => Prog.source.BIND
  | .to _ => Prog.source.TO
  | .returned => Prog.source.RETURNED

theorem target_row {k : Int} (t : Target) (hs : Good s) (h : At s.all k t.tree.words) : Prog.tree.at s k = t.row := by
  cases t with
  | nobody => exact (node_at (ks := []) hs h).1
  | bind x => exact (node_at (ks := [Source.binder x]) hs h).1
  | to p => exact (node_at (ks := [p.tree]) hs h).1
  | returned => exact (node_at (ks := []) hs h).1

include hs in
theorem effect_step (ih : LinesOwe D M s (Prog.«lower.lines».repeated.tie' m)) :
    ∀ o k f A deep (x : Stmt), x.isEffect = true → Good o → Stands D M s f A → At s.all k x.tree.words →
      Adds o (forest (Lower.stmt D M.me A x)) ((Prog.«lower.lines».repeated.tie' (m + 1)).2.2.2.1 D M s k f o deep) := by
  intro o k f A deep x hx ho hf h
  have hhandler := ih.handler
  conv in Prog.«lower.lines».repeated.tie' (m + 1) => whnf
  have hput := fun p new t (hg : Given D M s new t) q (hq : Good q) k (h : At s.all k (Spot.tree p).words) =>
    put_adds D M p hs hq hg h
  obtain ⟨put, hd⟩ : ∃ d, d = Prog.«lower.lines».put := ⟨_, rfl⟩
  rw [← hd] at hput ⊢
  clear hd
  have hgive := fun new t (hg : Given D M s new t) q (hq : Good q) => give_adds D M Prog.source.RETURN hq hg hf.backs
  obtain ⟨give, hd⟩ : ∃ d, d = Prog.«lower.lines».give := ⟨_, rfl⟩
  rw [← hd] at hgive ⊢
  clear hd
  have hlater := fun v xs q (hq : Good q) k (h : At s.all k (callTree v xs).words) => put_back_adds D M xs hs hq h
  obtain ⟨later, hd⟩ : ∃ d, d = Prog.«lower.lines».put_back := ⟨_, rfl⟩
  rw [← hd] at hlater ⊢
  clear hd
  hide deepest := Prog.tree.DEEPEST
  generalize Prog.«lower.lines».repeated.tie' m = F at hhandler ⊢
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := F
  dsimp only at hhandler ⊢
  refine body_of ?_
  rw [wp_ite]
  refine ⟨fun _ => (by intro _ h; cases h), fun _ => ?_⟩
  cases x with
  | effect t g xs h' =>
    obtain ⟨-, -, -, -, h3⟩ := node_at (ks := [t.tree, callTree g xs, h'.tree]) hs h
    rw [forest_cons, forest_cons, forest_one] at h3
    obtain ⟨h4, -⟩ := past_at hs h3.left
    obtain ⟨h5, -⟩ := past_at hs h3.right.left
    rw [h4, h5, lending_eq xs hs h3.right.left, handler_row h' hs h3.right.right, target_row t hs h3.left, effect_parts]
    have hc := h3.right.left
    have hh := h3.right.right
    have ht := h3.left
    generalize k + 3 + t.tree.words.len + (callTree g xs).words.len = kh at hh ⊢
    generalize k + 3 + t.tree.words.len = kc at hc ⊢
    tidy
    refine wp_join (P := fun q => Since o (forest (written D M g xs)) q) ?_ ?_
    · unfold written
      cases xs.any Arg.isLent with
      | false => other; exact Since.start ho
      | true =>
        this
        node on Since.start ho with n q hn s0
        have hq := s0.1
        node on s0 with n' q' hn' s0'
        have hq' := s0'.1
        build leaf_adds q' _ 0 on s0' with x' q1 s1
        have hq1 := s1.1
        build given_back_adds xs hs hq1 hc on s1 with x' q2 s2
        build close_adds _ 0 hn' s2 on s0 with x' q3 s3
        have hq3 := s3.1
        build call_adds D M deepest hs hq3 g xs hc on s3 with x' q4 s4
        build close_adds _ 0 hn s4 on Since.start ho with x' q5 s5
        have hq5 := s5.1
        build hlater g xs q5 hq5 _ hc on s5 with x' q6 s6
        rw [ite_eq_left (by first | exact rfl | trivial)]
        simp only [Tree.words, forest_cons, forest_nil, List.append_nil, List.append_assoc, List.nil_append] at s6 ⊢
        exact s6
    · intro q1 s1
      have hq1 := s1.1
      tidy
      refine wp_join (P := fun p => Since o (forest (written D M g xs ++ must' D M A t g xs h')) p.1 ∧
        p.2 = ⟨if (!h'.isNone) = true then Prog.pattern.VALUE else Prog.pattern.RESULT, 0⟩) ?_ ?_
      · unfold must'
        cases hn' : h'.isNone with
        | true => other; exact ⟨by dsimp only; rw [List.append_nil]; exact s1, rfl⟩
        | false =>
          this
          node on s1 with n q hn s0
          have hq := s0.1
          refine wp_join (P := fun q2 => Since q (if xs.any Arg.isLent then Lower.result else Lower.called D M.me g xs).words q2)
            ?_ ?_
          · cases xs.any Arg.isLent with
            | true => this; build leaf_adds q _ 0 on s0 with x' q2 s2; exact s2
            | false => other; build call_adds D M deepest hs hq g xs hc on s0 with x' q2 s2; exact s2
          · intro q2 s2
            have hq2 := s2.1
            tidy
            build hhandler q2 _ _ A (deep - 1) h' hn' hq2 hf hh on s2 with x' q3 s3
            have hq3 := s3.1
            refine wp_join (P := fun q4 => Since q3 (taken t).words q4) ?_ ?_
            · cases t with
              | bind x =>
                have hb := (node_at (ks := [Source.binder x]) hs ht).2.2.2.2
                rw [forest_one] at hb
                this
                build binder_adds x hs hq3 hb on Since.start hq3 with x' q4 s4
                exact s4
              | nobody => other; build leaf_adds q3 _ 0 on Since.start hq3 with x' q4 s4; exact s4
              | to p => other; build leaf_adds q3 _ 0 on Since.start hq3 with x' q4 s4; exact s4
              | returned => other; build leaf_adds q3 _ 0 on Since.start hq3 with x' q4 s4; exact s4
            · intro q4 s4
              tidy
              build close_adds _ 0 hn (s3.trans s4) on s1 with x' q5 s5
              refine ⟨?_, rfl⟩
              rw [forest_append, ite_eq_left (show (!false) = true from rfl)]
              simp only [Tree.words, forest_cons, forest_nil, List.append_nil, List.append_assoc, List.nil_append] at s5 ⊢
              exact s5
      · rintro ⟨q2, new⟩ ⟨s2, hnew⟩
        dsimp only at s2 hnew
        have hg : Given D M s new (leaf (if (!h'.isNone) = true then Prog.pattern.VALUE else Prog.pattern.RESULT) 0) := by
          rw [hnew]; exact given_leaf D M s _ 0 (by cases h'.isNone <;> decide)
        clear hnew
        have hq2 := s2.1
        tidy
        rw [forest_append]
        cases t with
        | nobody =>
          rw [ite_eq_right (fun h => absurd h.2 (of_decide_eq_true rfl))]; tidy; other; tidy; other; tidy
          intro _ h; cases h
          show Since o (_ ++ []) _; rw [List.append_nil]; exact s2
        | to p =>
          have hb := (node_at (ks := [p.tree]) hs ht).2.2.2.2
          rw [forest_one] at hb
          rw [ite_eq_right (fun h => absurd h.2 (of_decide_eq_true rfl))]; tidy; this
          build hput p new _ hg q2 hq2 _ hb on s2 with x' q3 s3
          other; tidy
          intro _ h; cases h
          unfold behind; rw [forest_one]; exact s3
        | returned =>
          rw [ite_eq_right (fun h => absurd h.2 (of_decide_eq_true rfl))]; tidy; other; tidy; this
          build hgive new _ hg q2 hq2 on s2 with x' q3 s3
          intro _ h; cases h
          unfold behind; rw [forest_one]; exact s3
        | bind x =>
          have hb := (node_at (ks := [Source.binder x]) hs ht).2.2.2.2
          rw [forest_one] at hb
          refine wp_join (P := fun q => Since o (forest (written D M g xs ++ must' D M A (.bind x) g xs h') ++
            forest (behind D M A (!h'.isNone) (.bind x))) q) ?_ ?_
          · unfold behind
            cases h'.isNone with
            | false => other; show Since o (_ ++ []) _; rw [List.append_nil]; exact s2
            | true =>
              this
              node on s2 with n q hn s0
              have hq := s0.1
              build binder_adds x hs hq hb on s0 with x' q3 s3
              build leaf_adds q3 _ 0 on s3 with x' q4 s4
              build close_adds _ 0 hn s4 on s2 with x' q5 s5
              rw [ite_eq_right (show ¬ (!true) = true by decide)]
              simp only [Tree.words, forest_cons, forest_nil, List.append_nil, List.append_assoc, List.nil_append] at s5 ⊢
              exact s5
          · intro q3 s3
            tidy; other; tidy; other; tidy
            intro _ h; cases h; exact s3
  | _ => cases hx
