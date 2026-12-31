import Block
import Prog.lower
/-! # Functions, records, unions and constants -/
open Gab' Spec Source

variable (D : Desk) {s : Wds} (hs : Good s)

/-- Where the parts of a function lie. -/
structure FunctionAt (s : Wds) (k : Int) (f : Function) (g : Int) (q m b : Int) : Prop where
  start : k + 3 ≤ Prog.tree.WORDS
  item : Prog.tree.second s k = f.item
  params : At s.all (k + 3) (Tree.node Prog.source.PARAMETERS 0 (f.params.map Param.tree)).words
  gives : At s.all g f.gives.tree.words
  fails : At s.all q (orNothing (f.fails.map Ty.tree)).words
  measure : At s.all m (orNothing (f.measure.map Expr.tree)).words
  body : At s.all b f.body.tree.words
  past0 : Prog.tree.past s (k + 3) = g
  past1 : Prog.tree.past s g = q
  past2 : Prog.tree.past s q = m
  past3 : Prog.tree.past s m = b

include hs in
theorem function_at {k : Int} (f : Function) (h : At s.all k f.tree.words) : ∃ g q m b, FunctionAt s k f g q m b := by
  obtain ⟨-, h1, -, h2, h3⟩ := node_at hs h
  simp only [forest_cons, forest_nil, List.append_nil] at h3
  exact ⟨_, _, _, _, h2, h1, h3.left, h3.right.left, h3.right.right.left, h3.right.right.right.left,
    h3.right.right.right.right, (past_at hs h3.left).1, (past_at hs h3.right.left).1, (past_at hs h3.right.right.left).1,
    (past_at hs h3.right.right.right.left).1⟩

theorem type_row {k : Int} (t : Ty) (hs : Good s) (h : At s.all k t.tree.words) : Prog.tree.at s k ≠ Prog.source.NOTHING := by
  cases t with
  | list t => rw [(node_at (ks := [t.tree]) hs h).1]; decide
  | _ => rw [(node_at (ks := []) hs h).1]; decide

theorem fails_row {k : Int} (t : Option Ty) (hs : Good s) (h : At s.all k (orNothing (t.map Ty.tree)).words) :
    Prog.tree.at s k = Prog.source.NOTHING ↔ t.isSome = false := by
  cases t with
  | none => exact ⟨fun _ => rfl, fun _ => (node_at (ks := []) hs h).1⟩
  | some t => exact ⟨fun h1 => absurd h1 (type_row t hs h), fun h => by cases h⟩

include hs in
theorem self_eq {k g q m b : Int} {f : Function} (h : FunctionAt s k f g q m b) (circle : Bool) :
    Prog.«lower».self_of s k circle = ⟨f.item, circle, k + 3, f.fails.isSome⟩ := by
  unfold Prog.«lower».self_of
  have h1 := h.start
  refine body_of (Q := fun r => r = _) ?_
  dsimp only
  rw [ite_eq_right (by omega), h.item, h.past0, h.past1]
  have h2 := fails_row f.fails hs h.fails
  show _ = _
  have h3 : Gab'.dec (Prog.tree.at s q ≠ Prog.source.NOTHING) = f.fails.isSome := by
    cases h4 : f.fails.isSome with
    | true => exact decide_eq_true (fun h5 => by rw [h2.1 h5] at h4; cases h4)
    | false => exact decide_eq_false (fun h5 => h5 (h2.2 h4))
  rw [h3]

theorem measure_eq {k g q m b : Int} {f : Function} (h : FunctionAt s k f g q m b) : Prog.«lower».measure_of s k = m := by
  unfold Prog.«lower».measure_of
  have h1 := h.start
  refine body_of (Q := fun r => r = _) ?_
  rw [ite_eq_right (by omega), h.past0, h.past1, h.past2]; rfl

include hs in
theorem result_adds {k g q m b : Int} {o : Wds} {f : Function} (h : FunctionAt s k f g q m b) (ho : Good o) :
    Adds o (Lower.gives D f).words (Prog.«lower».result D s k o) := by
  unfold Prog.«lower».result
  hide deep := Prog.tree.DEEPEST
  refine body_of ?_
  rw [wp_ite]
  refine ⟨fun _ => (by intro _ h; cases h), fun _ => ?_⟩
  node on Since.start ho with n q0 hn s0
  have hq := s0.1
  rw [h.past0, h.past1]
  refine wp_join (P := fun q1 => Since q0 (Lower.outcome D f.gives f.fails).words q1) ?_ ?_
  · have h1 := h.fails
    unfold Lower.outcome
    generalize f.fails = e at h1 ⊢
    cases e with
    | none =>
      rw [(node_at (ks := []) hs h1).1]; this
      build type_adds D f.gives deep hs hq h.gives on s0 with x q1 s1
      exact s1
    | some t =>
      rw [ite_eq_right (type_row t hs h1)]
      node on s0 with n' q' hn' s0'
      have hq' := s0'.1
      build type_adds D f.gives deep hs hq' h.gives on s0' with x q1 s1
      have hq1 := s1.1
      build type_adds D t deep hs hq1 h1 on s1 with x q2 s2
      build close_adds _ 0 hn' s2 on s0 with x q3 s3
      simp only [Tree.words, forest_cons, forest_nil, List.append_nil, List.append_assoc, List.nil_append] at s3 ⊢
      exact s3
  · intro q1 s1
    have hq1 := s1.1
    tidy
    obtain ⟨-, -, h2, -, h3⟩ := node_at hs h.params
    rw [words_len, h.past0] at h2
    rw [show k + 3 + 3 = k + 6 by omega] at h3
    refine kids_loop (low := fun p => forest (if p.lent then [Lower.type D p.type] else [])) q1 hq1 f.params (k + 6) h3 (by omega) ?_ ?_
    · intro p o i ho h he
      obtain ⟨h4, -, h6, -, h8⟩ := node_at hs h
      obtain ⟨-, h7, -⟩ := past_at hs h
      rw [forest_one] at h8
      rw [h4, h6]
      tidy
      rw [wp_ite]
      refine ⟨fun _ => (by intro _ h; cases h), fun _ => ?_⟩
      tidy
      refine wp_join (P := fun q => Since o (forest (if p.lent then [Lower.type D p.type] else [])) q) ?_ fun q1 s1 => ?_
      · cases p.lent with
        | true =>
          this
          build type_adds D p.type deep hs ho h8 on Since.start ho with x q1 s1
          rw [ite_eq_left trivial, forest_one]; exact s1
        | false => rw [ite_eq_right (by decide)]; exact Since.start ho
      · tidy
        rw [ite_eq_right (by unfold Param.tree at h7; omega)]
        exact ⟨s1, rfl⟩
    · intro q2 s2
      tidy
      have e : f.params.flatMap (fun p => forest (if p.lent then [Lower.type D p.type] else [])) =
          forest ((f.params.filter Param.lent).map fun p => Lower.type D p.type) := by
        generalize f.params = ps
        induction ps with
        | nil => rfl
        | cons p ps ih =>
          rw [List.flatMap_cons, ih, List.filter_cons]
          cases p.lent with
          | true => rw [ite_eq_left rfl, ite_eq_left rfl, forest_one]; rfl
          | false => rfl
      rw [e] at s2
      build close_adds _ 0 hn (s1.trans s2) on Since.start ho with x q3 s3
      intro _ h; cases h; exact s3

/-- A parameter with its name and its type, or with one of them. -/
def parameterOf (name typed : Bool) (p : Param) : Tree :=
  if typed then if name then .node Prog.pattern.PARAMETER 0 [Lower.name p.name, Lower.type D p.type] else
    .node Prog.pattern.SPACED 0 [Lower.type D p.type] else Lower.name p.name

include hs in
theorem parameters_adds {k g q m b : Int} {o : Wds} {f : Function} (h : FunctionAt s k f g q m b) (ho : Good o)
    (name typed : Bool) : Adds o (forest (f.params.map (parameterOf D name typed))) (Prog.«lower».parameters D s k name typed o) := by
  unfold Prog.«lower».parameters
  hide deep := Prog.tree.DEEPEST
  refine body_of ?_
  rw [wp_ite]
  refine ⟨fun _ => (by intro _ h; cases h), fun _ => ?_⟩
  obtain ⟨-, -, h2, -, h3⟩ := node_at hs h.params
  rw [words_len, h.past0] at h2
  rw [show k + 3 + 3 = k + 6 by omega] at h3
  tidy
  rw [h.past0]
  refine kids_loop (low := fun p => (parameterOf D name typed p).words) o ho f.params (k + 6) h3 (by omega) ?_ ?_
  · intro p o i ho h he
    obtain ⟨-, h5, -, -, h8⟩ := node_at hs h
    obtain ⟨h6, h7, -⟩ := past_at hs h
    rw [forest_one] at h8
    rw [h5, h6]
    tidy
    rw [wp_ite]
    refine ⟨fun _ => (by intro _ h; cases h), fun _ => ?_⟩
    node on Since.start ho with n q hn s0
    have hq := s0.1
    have e : ¬ i + p.tree.words.len ≤ i := by omega
    unfold parameterOf
    cases typed with
    | true =>
      cases name with
      | true =>
        this
        build leaf_adds q _ p.name on s0 with x q1 s1
        have hq1 := s1.1
        this
        build type_adds D p.type deep hs hq1 h8 on s1 with x q2 s2
        this
        build close_adds _ 0 hn s2 on Since.start ho with x q3 s3
        other; tidy; other; tidy
        rw [ite_eq_right e]
        refine ⟨?_, rfl⟩
        simp only [ite_true, Bool.false_eq_true, ite_false, Tree.words, forest_cons, forest_nil, List.append_nil, List.append_assoc, List.nil_append] at s3 ⊢
        exact s3
      | false =>
        other; tidy; this
        build type_adds D p.type deep hs hq h8 on s0 with x q2 s2
        other; tidy; other; tidy; this
        build close_adds _ 0 hn s2 on Since.start ho with x q3 s3
        rw [ite_eq_right e]
        refine ⟨?_, rfl⟩
        simp only [ite_true, Bool.false_eq_true, ite_false, Tree.words, forest_cons, forest_nil, List.append_nil, List.append_assoc, List.nil_append] at s3 ⊢
        exact s3
    | false =>
      have e1 : ¬ (name = true ∧ false = true) := fun h => by cases h.2
      rw [ite_eq_right e1]; tidy
      other; tidy
      rw [ite_eq_right e1]; tidy
      this
      build close_adds _ p.name hn s0 on Since.start ho with x q3 s3
      other; tidy
      rw [ite_eq_right e]
      exact ⟨s3, rfl⟩
  · intro q hq _ h; cases h
    rw [forest_flat] at hq; exact hq

theorem parameters_named (ps : List Param) : ps.map (parameterOf D true true) = Lower.parameters D ps := rfl
theorem parameters_names (ps : List Param) : ps.map (parameterOf D true false) = Lower.names ps := rfl
theorem parameters_types (ps : List Param) :
    ps.map (parameterOf D false true) = ps.map fun p => .node Prog.pattern.SPACED 0 [Lower.type D p.type] := rfl

include hs in
theorem body_adds {k g q m b : Int} {o : Wds} {f : Function} (h : FunctionAt s k f g q m b) (ho : Good o) (circle : Bool) :
    Adds o (Lower.body D f circle).words (Prog.«lower».body D ⟨f.item, circle, k + 3, f.fails.isSome⟩ s k o) := by
  have h1 : Stands D ⟨f.item, circle, k + 3, f.fails.isSome⟩ s ⟨Prog.pattern.RETURN, 0, 0, 0, 0⟩
      ⟨Lower.give (Lower.self f circle) (Lower.lentTo f.params) Prog.source.RETURN (leaf Prog.pattern.UNIT_VALUE 0),
        Lower.state D [] [], Lower.lentTo f.params⟩ := by
    have hb : Backs s ⟨f.item, circle, k + 3, f.fails.isSome⟩ (Lower.lentTo f.params) :=
      fun o ho => backs_adds f.params hs ho h.params
    refine ⟨?_, ?_, hb⟩
    · intro o ho
      unfold Prog.«lower.lines».tail
      refine body_of ?_
      dsimp only
      other
      tidy
      build give_adds D ⟨f.item, circle, k + 3, f.fails.isSome⟩ Prog.source.RETURN ho
        (given_leaf D _ s Prog.pattern.UNIT_VALUE 0 (by decide)) hb on Since.start ho with x q1 s1
      intro _ h; cases h; exact s1
    · have h0 : At s.all 0 ([] : List Int) := At.none _ (Int.le_refl 0) (len_nonneg _)
      exact state_hands D hs h0 rfl .nil
  unfold Prog.«lower».body
  hide deep := Prog.tree.DEEPEST
  refine body_of ?_
  rw [measure_eq h, h.past3]
  tidy
  build block_adds D _ deep f.body hs ho h1 h.body on Since.start ho with x q1 s1
  intro _ h; cases h; exact s1

/-- The words of a tree, all flat. -/
macro "flat " "at " h:ident : tactic => `(tactic|
  simp only [Tree.words, forest_cons, forest_nil, forest_append, List.append_nil, List.append_assoc, List.nil_append,
    List.cons_append] at $h:ident ⊢)

include hs in
theorem function_adds {k : Int} {o : Wds} (f : Function) (h : At s.all k f.tree.words) (ho : Good o) :
    Adds o (Lower.function D f).words (Prog.«lower».function D s k o) := by
  obtain ⟨g, q, m, b, hf⟩ := function_at hs f h
  have hparameters := fun q (hq : Good q) => parameters_adds D hs hf hq
  have hresult := fun q (hq : Good q) => result_adds D hs hf hq
  have hbody := fun q (hq : Good q) => body_adds D hs hf hq
  unfold Prog.«lower».function
  cover fp := Prog.«lower».parameters at hparameters
  cover fr := Prog.«lower».result at hresult
  cover fb := Prog.«lower».body at hbody
  refine body_of ?_
  rw [self_eq hs hf]
  node on Since.start ho with n q0 hn s0
  have hq := s0.1
  build global_adds D f.item _ q0 on s0 with x q1 s1
  node on s1 with n' q' hn' s0'
  have hq' := s0'.1
  build hparameters q' hq' true true on s0' with x q2 s2
  build close_adds _ 0 hn' s2 on s1 with x q3 s3
  have hq3 := s3.1
  build hresult q3 hq3 on s3 with x q4 s4
  have hq4 := s4.1
  build hbody q4 hq4 false on s4 with x q5 s5
  build close_adds _ 0 hn s5 on Since.start ho with x q6 s6
  intro _ h; cases h
  rw [parameters_named] at s6
  unfold Lower.function
  flat at s6
  exact s6
