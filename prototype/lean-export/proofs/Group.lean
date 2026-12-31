import Trees
/-! # Functions that call each other -/
open Gab' Spec Source

variable (D : Desk) {s : Wds} (hs : Good s)

include hs in
/-- A pass over all functions that are written. -/
theorem all_loop {ρ σ : Type} {fs : List Function} {low : Function → List Int} {R : ρ → Prop} {S A : σ → Prop}
    {G : Wds × Int → Prop} {f : Wds × Int → Flow (Wds × Int) (Wds × Int) ρ} (o : Wds) (ho : Good o)
    (h : s.all = forest (fs.map Function.tree))
    (step : ∀ x o k, Good o → At s.all k x.tree.words → Prog.tree.past s k = k + x.tree.words.len → 3 ≤ x.tree.words.len →
      (f (o, k)).wp (fun t => Since o (low x) t.1 ∧ t.2 = k + x.tree.words.len) (fun _ => False) (fun _ => False) R)
    (out : ∀ q, Since o (fs.flatMap low) q → G (q, s.used)) :
    (Gab'.loop (o, 0) (fun t => s.used - t.2) (fun t => Gab'.dec (t.2 < s.used)) f).wp G S A R := by
  obtain ⟨h1, h2⟩ := used_all hs h
  refine kids_loop o ho fs 0 h1 h2 ?_ out
  intro x o k ho h he
  obtain ⟨h3, h4, -⟩ := past_at hs h
  exact step x o k ho h h3 (by omega)

include hs in
theorem row_of_adds {o : Wds} {fs : List Function} (row : Int) (h : s.all = forest (fs.map Function.tree)) (ho : Good o) :
    Adds o (Tree.node Prog.pattern.TUPLE 0 (fs.map fun _ => leaf row 0)).words (Prog.«lower».row_of s row o) := by
  unfold Prog.«lower».row_of
  refine body_of ?_
  node on Since.start ho with n q hn s0
  have hq := s0.1
  refine all_loop (low := fun _ => (leaf row 0).words) hs q hq h ?_ ?_
  · intro x o k ho h h3 h4
    tidy
    build leaf_adds o row 0 on Since.start ho with x' q1 s1
    rw [h3, ite_eq_right (by omega)]
    exact ⟨s1, rfl⟩
  · intro q1 s1
    rw [forest_flat (fun _ => leaf row 0)] at s1
    tidy
    build close_adds _ 0 hn s1 on Since.start ho with x q2 s2
    intro _ h; cases h; exact s2

theorem measure_row {k : Int} (e : Option Expr) (hs : Good s) (h : At s.all k (orNothing (e.map Expr.tree)).words)
    (h1 : Prog.tree.at s k = Prog.source.EXPRESSION) : ∃ x, e = some x := by
  cases e with
  | none => rw [(node_at (ks := []) hs h).1] at h1; exact absurd h1 (by decide)
  | some x => exact ⟨x, rfl⟩

include hs in
theorem each_adds {o : Wds} {fs : List Function} (first : Int) (h : s.all = forest (fs.map Function.tree)) (ho : Good o) :
    Adds o (forest (Lower.eachTied D first 0 fs)) (Prog.«lower».each D s first o) := by
  obtain ⟨h1, h2⟩ := used_all hs h
  have hparameters := fun k g q m b f (hf : FunctionAt s k f g q m b) o (ho : Good o) => parameters_adds D hs hf ho
  have hresult := fun k g q m b f (hf : FunctionAt s k f g q m b) o (ho : Good o) => result_adds D hs hf ho
  unfold Prog.«lower».each
  cover fp := Prog.«lower».parameters at hparameters
  cover fr := Prog.«lower».result at hresult
  hide deep := Prog.tree.DEEPEST
  refine body_of ?_
  tidy
  refine loop_wp (fun t => ∃ (n : Nat) (c : List Tree) (b : List Function), t.2.2 = n ∧
    Lower.eachTied D first 0 fs = c ++ Lower.eachTied D first n b ∧ Since o (forest c) t.1 ∧
    At s.all t.2.1 (forest (b.map Function.tree)) ∧ t.2.1 + (forest (b.map Function.tree)).len = s.used)
    ⟨0, [], fs, rfl, rfl, Since.start ho, h1, h2⟩ ?_ ?_
  · rintro ⟨q, k, n'⟩ ⟨n, c, b, h0, h1, h2, h3, h4⟩ hc
    have hj : k < s.used := of_decide_eq_true hc
    dsimp only at h0 h2 h3 h4
    subst h0
    cases b with
    | nil => have : (forest (List.map Function.tree [])).len = 0 := rfl; omega
    | cons f b =>
      rw [List.map_cons, forest_cons] at h3 h4
      rw [len_append] at h4
      have h5 := words_pos f.tree
      have h6 := len_nonneg (forest (b.map Function.tree))
      obtain ⟨g, q', m, e, hf⟩ := function_at hs f h3.left
      have h7 := (past_at hs h3.left).1
      have hq := h2.1
      tidy
      rw [self_eq hs hf, h7]
      node on Since.start hq with n0 q0 hn s0
      build global_adds D f.item _ q0 on s0 with x q1 s1
      node on s1 with n1 p1 hn1 r1
      have hp1 := r1.1
      build hparameters k g q' m e f hf p1 hp1 true true on r1 with x q2 s2
      build close_adds _ 0 hn1 s2 on s1 with x q3 s3
      have hq3 := s3.1
      build hresult k g q' m e f hf q3 hq3 on s3 with x q4 s4
      build global_adds D first _ q4 on s4 with x q5 s5
      node on s5 with n2 p2 hn2 r2
      have hp2 := r2.1
      build hparameters k g q' m e f hf p2 hp2 true false on r2 with x q6 s6
      build close_adds _ 0 hn2 s6 on s5 with x q7 s7
      have hq7 := s7.1
      rw [measure_eq hf, wp_ite]
      refine ⟨fun _ => (by intro _ h; cases h), fun hm => ?_⟩
      have hm := Decidable.not_not.1 hm
      have h8 := hf.measure
      obtain ⟨me, hme⟩ := measure_row f.measure hs h8 hm
      rw [hme] at h8
      build plain_adds D ⟨f.item, false, k + 3, f.fails.isSome⟩ deep hs hq7 me h8 on s7 with x q8 s8
      node on s8 with n3 p3 hn3 r3
      have hp3 := r3.1
      refine eachFlow_wp (fun i o => Since p3 (forest (List.replicate i.toNat (leaf Prog.pattern.SECOND 0))) o)
        (Since.start hp3) ?_ ?_
      · intro i o hi _ s1
        tidy
        build leaf_adds o _ 0 on s1 with x o2 s2
        rw [show (i + 1).toNat = i.toNat + 1 by omega, List.replicate_succ', forest_append, forest_one]
        exact s2
      · intro q9 s9
        rw [show (max 0 (n : Int)).toNat = n by omega] at s9
        tidy
        refine wp_join (P := fun o => Since p3 (forest (List.replicate n (leaf Prog.pattern.SECOND 0) ++
          if b.isEmpty then [] else [leaf Prog.pattern.FIRST 0])) o) ?_ ?_
        · rw [wp_ite]
          cases b with
          | nil =>
            have : (forest (List.map Function.tree [])).len = 0 := rfl
            refine ⟨fun h => absurd h (by omega), fun _ => ?_⟩
            show Since p3 (forest (_ ++ [])) _
            rw [List.append_nil]; exact s9
          | cons f' b =>
            rw [List.map_cons, forest_cons, len_append] at h4
            have := words_pos f'.tree; have := len_nonneg (forest (b.map Function.tree))
            refine ⟨fun _ => ?_, fun h => absurd (by omega) h⟩
            build leaf_adds q9 _ 0 on s9 with x q10 s10
            show Since p3 (forest (_ ++ [_])) _
            rw [forest_append, forest_one]; exact s10
        · intro q10 s10
          tidy
          build close_adds _ 0 hn3 s10 on s8 with x q11 s11
          build close_adds _ 0 hn s11 on Since.start hq with x q12 s12
          rw [ite_eq_right (by omega)]
          have s13 : Since q (Lower.tied D first n b.isEmpty f).words q12 := by
            unfold Lower.tied
            rw [parameters_named, parameters_names] at s12
            rw [hme]
            generalize (List.replicate n (leaf Prog.pattern.SECOND 0) ++ if b.isEmpty = true then [] else
              [leaf Prog.pattern.FIRST 0]) = way at s12 ⊢
            flat at s12
            exact s12
          refine ⟨⟨n + 1, c ++ [Lower.tied D first n b.isEmpty f], b, by dsimp only; omega, ?_, ?_, h3.right, by dsimp only; omega⟩,
            by dsimp only; omega⟩
          · rw [h1, List.append_assoc]; rfl
          · rw [forest_append, forest_one]; exact h2.trans s13
  · rintro ⟨q, k, n'⟩ ⟨n, c, b, h0, h1, h2, h3, h4⟩ hc
    have hj : ¬ k < s.used := of_decide_eq_false hc
    dsimp only at h0 h2 h3 h4
    cases b with
    | nil =>
      have h6 : Lower.eachTied D first n [] = [] := rfl
      rw [h6, List.append_nil] at h1
      intro _ h; cases h; rw [h1]; exact h2
    | cons f b =>
      rw [List.map_cons, forest_cons, len_append] at h4
      have h5 := words_pos f.tree; have h6 := len_nonneg (forest (b.map Function.tree)); omega

include hs in
/-- Where a measure is missing nothing is written. -/
theorem each_measured {o : Wds} {fs : List Function} (first : Int) (h : s.all = forest (fs.map Function.tree)) :
    (Prog.«lower».each D s first o).1 = .ok () → ∀ f ∈ fs, f.measure.isSome = true := by
  obtain ⟨h1, h2⟩ := used_all hs h
  unfold Prog.«lower».each
  hide deep := Prog.tree.DEEPEST
  hide op := Prog.tree.open
  hide cl := Prog.tree.close
  hide lf := Prog.tree.leaf
  hide gl := Prog.«lower.names».global
  hide pa := Prog.«lower».parameters
  hide re := Prog.«lower».result
  hide pl := Prog.«lower.values».plain
  refine body_of (Q := fun r : Except Trouble Unit × Wds => r.1 = .ok () → ∀ f ∈ fs, f.measure.isSome = true) ?_
  tidy
  refine loop_wp (fun t : Wds × Int × Int => ∃ (c b : List Function), fs = c ++ b ∧ (∀ f ∈ c, f.measure.isSome = true) ∧
    At s.all t.2.1 (forest (b.map Function.tree)) ∧ t.2.1 + (forest (b.map Function.tree)).len = s.used)
    ?_ ?_ ?_
  · exact ⟨[], fs, rfl, (fun _ h => nomatch h), h1, h2⟩
  · rintro ⟨q, k, n⟩ ⟨c, b, g1, g2, h3, h4⟩ hc
    have hj : k < s.used := of_decide_eq_true hc
    dsimp only at h3 h4
    cases b with
    | nil => have : (forest (List.map Function.tree [])).len = 0 := rfl; omega
    | cons f b =>
      rw [List.map_cons, forest_cons] at h3 h4
      rw [len_append] at h4
      have h5 := words_pos f.tree
      have h6 := len_nonneg (forest (b.map Function.tree))
      obtain ⟨g, q', m, e, hf⟩ := function_at hs f h3.left
      have h7 := (past_at hs h3.left).1
      tidy
      rw [h7]
      iterate 10 (rw [wp_must]; refine ⟨fun _ _ h => (nomatch h), fun _ _ => ?_⟩)
      rw [measure_eq hf, wp_ite]
      refine ⟨fun _ h => (nomatch h), fun hm => ?_⟩
      obtain ⟨me, hme⟩ := measure_row f.measure hs hf.measure (Decidable.not_not.1 hm)
      iterate 2 (rw [wp_must]; refine ⟨fun _ _ h => (nomatch h), fun _ _ => ?_⟩)
      tidy
      refine eachFlow_wp (fun _ _ => True) trivial ?_ ?_
      · intro i o _ _ _
        rw [wp_must]; exact ⟨fun _ _ h => (nomatch h), fun _ _ => trivial⟩
      · intro o1 _
        tidy
        refine wp_join (P := fun _ => True) ?_ ?_
        · rw [wp_ite]; refine ⟨fun _ => ?_, fun _ => trivial⟩
          rw [wp_must]; exact ⟨fun _ _ h => (nomatch h), fun _ _ => trivial⟩
        · intro o2 _
          tidy
          iterate 2 (rw [wp_must]; refine ⟨fun _ _ h => (nomatch h), fun _ _ => ?_⟩)
          rw [ite_eq_right (by omega)]
          refine ⟨⟨c ++ [f], b, ?_, ?_, h3.right, by dsimp only; omega⟩, by dsimp only; omega⟩
          · rw [g1, List.append_assoc]; rfl
          · intro x hx
            cases List.mem_append.mp hx with
            | inl h => exact g2 x h
            | inr h => rw [List.mem_singleton.mp h, hme]; rfl
  · rintro ⟨q, k, n'⟩ ⟨c, b, g1, g2, h3, h4⟩ hc _
    have hj : ¬ k < s.used := of_decide_eq_false hc
    dsimp only at h3 h4
    cases b with
    | nil => rw [g1, List.append_nil]; exact g2
    | cons f b =>
      rw [List.map_cons, forest_cons, len_append] at h4
      have h5 := words_pos f.tree; have h6 := len_nonneg (forest (b.map Function.tree)); omega

def arrowsOf (f : Function) : Tree := .node Prog.pattern.ARROWS 0
  ((f.params.map fun p => .node Prog.pattern.SPACED 0 [Lower.type D p.type]) ++ [Lower.gives D f])
def tiedOf (f : Function) : Tree := .node Prog.pattern.TIED 0
  [.node Prog.pattern.SPACED 0 (Lower.names f.params), Lower.body D f true]

include hs in
theorem group_from {o : Wds} {fs : List Function} {first : Int} (h : s.all = forest (fs.map Function.tree)) (ho : Good o)
    (hfirst : Prog.tree.second s 0 = first) {W : List Int} (heach : ∀ o, Good o → Adds o W (Prog.«lower».each D s first o)) :
    Adds o ((Lower.tie D first fs).words ++ W) (Prog.«lower».group D s o) := by
  have hparameters := fun k g q m b f (hf : FunctionAt s k f g q m b) o (ho : Good o) => parameters_adds D hs hf ho
  have hresult := fun k g q m b f (hf : FunctionAt s k f g q m b) o (ho : Good o) => result_adds D hs hf ho
  have hbody := fun k g q m b f (hf : FunctionAt s k f g q m b) o (ho : Good o) => body_adds D hs hf ho
  unfold Prog.«lower».group
  cover fp := Prog.«lower».parameters at hparameters
  cover fr := Prog.«lower».result at hresult
  cover fb := Prog.«lower».body at hbody
  cover fe := Prog.«lower».each at heach
  refine body_of ?_
  rw [hfirst]
  node on Since.start ho with n q hn s0
  build global_adds D first _ q on s0 with x q1 s1
  node on s1 with n1 p1 hn1 r1
  have hp1 := r1.1
  refine all_loop (low := fun f => (arrowsOf D f).words) hs p1 hp1 h ?_ ?_
  · intro f o k ho h h3 h4
    obtain ⟨g, q', m, e, hf⟩ := function_at hs f h
    node on Since.start ho with n q hn s0
    have hq := s0.1
    build hparameters k g q' m e f hf q hq false true on s0 with x q1 s1
    have hq1 := s1.1
    build hresult k g q' m e f hf q1 hq1 on s1 with x q2 s2
    build close_adds _ 0 hn s2 on Since.start ho with x q3 s3
    rw [h3, ite_eq_right (by omega)]
    refine ⟨?_, rfl⟩
    rw [parameters_types] at s3
    unfold arrowsOf
    generalize (f.params.map fun p => Tree.node Prog.pattern.SPACED 0 [Lower.type D p.type]) = ps at s3 ⊢
    flat at s3
    exact s3
  · intro q2 s2
    rw [forest_flat] at s2
    tidy
    build close_adds _ 0 hn1 s2 on s1 with x q3 s3
    have hq3 := s3.1
    build row_of_adds hs _ h hq3 on s3 with x q4 s4
    node on s4 with n2 p2 hn2 r2
    have hp2 := r2.1
    refine all_loop (low := fun f => (leaf Prog.pattern.MEMBER D.t.item[f.item]!).words) hs p2 hp2 h ?_ ?_
    · intro f o k ho h h3 h4
      obtain ⟨g, q', m, e, hf⟩ := function_at hs f h
      tidy
      rw [hf.item, wp_ite]
      refine ⟨fun _ => (by intro _ h; cases h), fun _ => ?_⟩
      build leaf_adds o _ D.t.item[f.item]! on Since.start ho with x q1 s1
      rw [h3, ite_eq_right (by omega)]
      exact ⟨s1, rfl⟩
    · intro q5 s5
      rw [forest_flat (fun f : Function => leaf Prog.pattern.MEMBER D.t.item[f.item]!)] at s5
      tidy
      build close_adds _ 0 hn2 s5 on s4 with x q6 s6
      node on s6 with n3 p3 hn3 r3
      have hp3 := r3.1
      refine all_loop (low := fun f => (tiedOf D f).words) hs p3 hp3 h ?_ ?_
      · intro f o k ho h h3 h4
        obtain ⟨g, q', m, e, hf⟩ := function_at hs f h
        tidy
        rw [self_eq hs hf]
        node on Since.start ho with n q hn s0
        node on s0 with n4 p4 hn4 r4
        have hp4 := r4.1
        build hparameters k g q' m e f hf p4 hp4 true false on r4 with x q1 s1
        build close_adds _ 0 hn4 s1 on s0 with x q2 s2
        have hq2 := s2.1
        build hbody k g q' m e f hf q2 hq2 true on s2 with x q3 s3
        build close_adds _ 0 hn s3 on Since.start ho with x q4 s4
        rw [h3, ite_eq_right (by omega)]
        refine ⟨?_, rfl⟩
        rw [parameters_names] at s4
        unfold tiedOf
        flat at s4
        exact s4
      · intro q7 s7
        rw [forest_flat] at s7
        tidy
        build close_adds _ 0 hn3 s7 on s6 with x q8 s8
        build close_adds _ 0 hn s8 on Since.start ho with x q9 s9
        have hq9 := s9.1
        build heach q9 hq9 on s9 with x q10 s10
        intro _ h; cases h
        have e : Lower.tie D first fs = .node Prog.pattern.TIE 0 [Lower.global D first Prog.pattern.DECLARED,
          .node Prog.pattern.PRODUCT 0 (fs.map (arrowsOf D)), .node Prog.pattern.TUPLE 0 (fs.map fun _ => leaf Prog.pattern.DEFAULT 0),
          .node Prog.pattern.TUPLE 0 (fs.map fun f => leaf Prog.pattern.MEMBER D.t.item[f.item]!),
          .node Prog.pattern.TUPLE 0 (fs.map (tiedOf D))] := rfl
        rw [e]
        flat at s10
        exact s10

/-- What stands for functions that call each other. -/
def Lower.group : List Function → List Tree
  | [] => []
  | f :: fs => Lower.tie D f.item (f :: fs) :: Lower.eachTied D f.item 0 (f :: fs)

include hs in
theorem trees_with {o : Wds} (f : Function) (fs : List Function) (h : s.all = forest ((f :: fs).map Function.tree)) (ho : Good o)
    {W : List Int} (heach : ∀ o, Good o → Adds o W (Prog.«lower».each D s f.item o)) :
    Adds o ((Lower.tie D f.item (f :: fs)).words ++ W) (Prog.«lower».trees D s true o) := by
  have hfirst : Prog.tree.second s 0 = f.item := by
    have h1 := (used_all hs h).1
    rw [List.map_cons, forest_cons] at h1
    obtain ⟨g, q', m, e, hf⟩ := function_at hs f h1.left
    exact hf.item
  have hg := group_from D hs h ho hfirst heach
  unfold Prog.«lower».trees
  cover fg := Prog.«lower».group at hg
  refine body_of ?_
  this
  build hg on Since.start ho with x q1 s1
  intro _ h; cases h; exact s1

include hs in
/-- What the program writes for functions that call each other, if it writes anything. -/
theorem group_adds {o : Wds} (f : Function) (fs : List Function) (h : s.all = forest ((f :: fs).map Function.tree)) (ho : Good o) :
    Adds o (forest (Lower.group D (f :: fs))) (Prog.«lower».trees D s true o) :=
  trees_with D hs f fs h ho fun _ ho => each_adds D hs f.item h ho

include hs in
/-- And then each of them has a measure. -/
theorem group_measured {o : Wds} (f : Function) (fs : List Function) (h : s.all = forest ((f :: fs).map Function.tree)) (ho : Good o)
    (h1 : (Prog.«lower».trees D s true o).1 = .ok ()) : ∀ g ∈ f :: fs, g.measure.isSome = true := by
  refine Classical.byContradiction fun hn => ?_
  have g := fun W => (trees_with D hs f fs h ho (W := W) fun o _ v hv => absurd (each_measured D hs f.item h hv) hn) () h1
  have h2 := (g []).2.symm.trans (g [0]).2
  have h3 := congrArg List.length h2
  simp only [List.length_append, List.length_nil, List.length_cons] at h3
  omega
