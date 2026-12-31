import ReadPlace
/-! # Parts and expressions; and all nine functions together -/
open Gab' Spec Source Grammar

variable {D : Desk} {m : Nat}

/-- A function that writes nothing for its caller gets only values. -/
theorem args_values {L : Env} {as : List Arg} : ∀ {p i j : Int}, ArgsAt D L p 0 i as j → ∃ es : List Expr, as = es.map Arg.value := by
  induction as with
  | nil => exact fun _ => ⟨[], rfl⟩
  | cons a as ih =>
    intro p i j h
    cases h with
    | value _ _ _ _ _ h => obtain ⟨es, rfl⟩ := ih h; exact ⟨_ :: es, rfl⟩
    | lent _ _ h => exact absurd h (by decide)

theorem values_only {L : Env} {i j f : Int} {as : List Arg} (h : CallAt D L i f as j) (h0 : D.t.back[f]! = 0) :
    ∃ es : List Expr, as = es.map Arg.value := by
  cases h with
  | of _ h => rw [h0] at h; exact args_values h

theorem part_step (ih : ReadsOwe D (valuesTie m)) : PartOwes D (valuesTie (m + 1)).2.2.2.2.2.2.2.1 := by
  enter m ih
  have he := ih.expression
  have hp := ih.part
  have hl := ih.place
  have hs' := ih.list
  have ha := ih.array
  have hm := ih.made
  have hc := ih.call
  dsimp only at he hp hl hs' ha hm hc ⊢
  intro L i r o0 o s deep h hs
  refine owes_body ?_
  room
  rw [h.peek D, h.place]
  have hcalled := called_is h D
  tidy
  rw [wp_ite]; refine ⟨fun k1 => ?_, fun k1 => ?_⟩
  · read step_owes h D with u r1 ⟨-, h1⟩
    read open_owes hs with n q hn
    read hp (deep - 1) h1 (Since.start hn.2.1) with u ⟨r2, q1⟩ ⟨a, j, h2, h3, h4⟩
    read close_owes hs hn Prog.source.NOT 0 [a.tree] h4 with u q2 h5
    done; exact ⟨.not a, j, .not k1 h2, h3, h5⟩
  rw [wp_ite]; refine ⟨fun k2 => ?_, fun k2 => ?_⟩
  · read step_owes h D with u r1 ⟨-, h1⟩
    rw [h1.place, lent_eq h1]
    refine wp_join (P := fun y : Reading × Wds => ∃ (a : Part) (j : Int), PartAt D L i a j ∧ Stand L j y.1 ∧
      Since o0 (s ++ a.tree.words) y.2) ?_ (fun y h2 => ?_)
    · rw [wp_ite]; refine ⟨fun h2 => ?_, fun h2 => ?_⟩
      · read hl (deep - 1) h1 hs with u ⟨r2, q1⟩ ⟨a, j, h3, h4, h5⟩
        exact ⟨.place a, j, .borrowed k2 h2 h3, h4, h5⟩
      · read hp (deep - 1) h1 hs with u ⟨r2, q1⟩ ⟨a, j, h3, h4, h5⟩
        exact ⟨a, j, .borrow k2 (Bool.eq_false_iff.2 h2) h3, h4, h5⟩
    done; exact h2
  rw [wp_ite]; refine ⟨fun k3 => ?_, fun k3 => ?_⟩
  · rw [wp_ite]; refine ⟨fun _ => by done, fun k4 => ?_⟩
    read step_owes h D with u r1 ⟨-, h1⟩
    read leaf_owes hs _ _ with u q h2
    done; exact ⟨.number i, _, .number k3 (Decidable.not_not.1 k4), h1, h2⟩
  rw [wp_ite]; refine ⟨fun k4 => ?_, fun k4 => ?_⟩
  · read text_gets h D hs k4 with u ⟨r1, q⟩ h1
    done; exact h1
  rw [wp_ite]; refine ⟨fun k5 => ?_, fun k5 => ?_⟩
  · read step_owes h D with u r1 ⟨-, h1⟩
    read open_owes hs with n q hn
    read he (deep - 1) h1 (Since.start hn.2.1) with u ⟨r2, q1⟩ ⟨a, j, h2, h3, h4⟩
    read take_owes h3 D 41 with u r3 ⟨-, h5, h6⟩
    read close_owes hs hn Prog.source.GROUP 0 [a.tree] h4 with u q2 h7
    done; exact ⟨.group a, _, .group k5 h2 h5, h6, h7⟩
  rw [wp_ite]; refine ⟨fun k6 => ?_, fun k6 => ?_⟩
  · read ha (deep - 1) h hs k6 with u ⟨r1, q⟩ h1
    done; exact h1
  rw [wp_ite]; refine ⟨fun k7 => ?_, fun k7 => ?_⟩
  · read step_owes h D with u r1 ⟨-, h1⟩
    read take_owes h1 D Prog.desk.NAME with x r2 ⟨rfl, h2, h3⟩
    rw [Int.add_assoc] at h3
    read open_owes hs with n q hn
    read may_owes h3 D 40 with b r3 hb
    refine wp_join (P := fun y : Reading × Wds => ∃ (es : List Expr) (j : Int), PartAt D L i (.case (i + 1) es) j ∧
      Stand L j y.1 ∧ Since q (listWords es) y.2) ?_ (fun y ⟨es, j, h5, h6, h7⟩ => ?_)
    · rcases hb with ⟨rfl, l3, l4⟩ | ⟨rfl, l3, l4⟩
      · rw [ite_eq_left rfl]
        rw [Int.add_assoc] at l4
        read hs' (deep - 1) 41 l4 (Since.start hn.2.1) with u ⟨r4, q1⟩ ⟨es, j, m1, m2, m3⟩
        exact ⟨es, j, .cases k7 h2 l3 m1, m2, m3⟩
      · rw [ite_eq_right Bool.false_ne_true]; tidy
        exact ⟨[], _, .case k7 h2 l3, l4, Since.start hn.2.1⟩
    obtain ⟨r4, q4⟩ := y
    dsimp only at h6 h7 ⊢
    read close_owes hs hn Prog.source.CASE (i + 1) _ h7 rfl with u q2 h8
    done; refine ⟨.case (i + 1) es, j, h5, h6, ?_⟩
    unfold Part.tree; rw [exprTrees_map]; exact h8
  have plain : Plain (kind D.t i) := ⟨k1, fun k => k2 (.inl k), fun k => k2 (.inr k), k3, fun k => k4 (.inl k),
    fun k => k4 (.inr k), k5, k6, k7⟩
  rw [wp_ite]; refine ⟨fun k8 => ?_, fun k8 => ?_⟩
  · read step_owes h D with u r1 ⟨-, h1⟩
    read leaf_owes hs _ _ with u q h2
    done; exact ⟨.yes, _, .yes plain k8, h1, h2⟩
  rw [wp_ite]; refine ⟨fun k9 => ?_, fun k9 => ?_⟩
  · read step_owes h D with u r1 ⟨-, h1⟩
    read leaf_owes hs _ _ with u q h2
    done; exact ⟨.no, _, .no plain k8 k9, h1, h2⟩
  generalize Prog.«parse.values».called D r = c at hcalled ⊢
  rw [h.peek1 D, lent_eq h]
  rcases hcalled with ⟨h3, j, k⟩ | ⟨h3, h4⟩
  · rw [ite_eq_right (by omega), wp_ite]
    refine ⟨fun h5 => ?_, fun h5 => ?_⟩
    · read hm (deep - 1) c j h hs k with u ⟨r1, q⟩ ⟨fs, j2, h6, h7, h8⟩
      done; refine ⟨.made c fs, j2, .made plain k8 k9 k h5 h6, h7, ?_⟩
      unfold Part.tree; rw [fieldTrees_map]; exact h8
    · rw [wp_ite]; refine ⟨fun _ => by done, fun h6 => ?_⟩
      rw [not_or, not_or, Decidable.not_not, Decidable.not_not, Bool.not_eq_true] at h6
      read hc (deep - 1) c j h hs k with u ⟨r1, q⟩ ⟨as, j2, h7, h8, h9⟩
      obtain ⟨es, rfl⟩ := values_only h7 h6.2.2
      done; refine ⟨.call c es, j2, .call plain k8 k9 h6.1 h6.2.1 h6.2.2 h7, h8, ?_⟩
      unfold Part.tree; rw [exprTrees_map]
      unfold callTree at h9; dsimp only at h9; rw [List.map_map] at h9; exact h9
  · rw [ite_eq_left h3, wp_ite]
    refine ⟨fun _ => by done, fun h5 => ?_⟩
    read hl (deep - 1) h hs with u ⟨r2, q1⟩ ⟨a, j, h6, h7, h8⟩
    done; refine ⟨.place a, j, .place plain k8 k9 h4 ?_ h6, h7, h8⟩
    by_cases l1 : kind D.t (i + 1) = 46
    · exact .inl l1
    · by_cases l2 : kind D.t (i + 1) = 91
      · exact .inr (.inl l2)
      · exact .inr (.inr (Bool.eq_false_iff.2 fun l3 => h5 ⟨l1, l2, l3⟩))

theorem family_ne (s : Fin 18) : family s ≠ 0 := by revert s; decide

theorem expression_step (ih : ReadsOwe D (valuesTie m)) : ExpressionOwes D (valuesTie (m + 1)).2.2.2.2.2.2.2.2 := by
  enter m ih
  have hp := ih.part
  dsimp only at hp ⊢
  intro L i r o0 o s deep h hs
  refine owes_body ?_
  room
  read open_owes hs with n q hn
  read hp (deep - 1) h (Since.start hn.2.1) with u ⟨r1, q1⟩ ⟨a, k, h1, h2, h3⟩
  refine loop_wp (fun y : Int × Reading × Int × Wds => ∃ (ps : List Part) (j b : Int), Stand L j y.2.1 ∧
    Since q (forest ((a :: ps).map Part.tree)) y.2.2.2 ∧
    ((y.2.2.1 = 0 ∧ b = 0) ∨ ∃ s : Fin 18, s.val < 10 ∧ b = family s ∧
      y.2.2.1 = Prog.«parse.values».family (Prog.source.PLUS + s.val)) ∧
    ∀ bs e, RestAt D L b j bs e → RestAt D L 0 k (ps ++ bs) e)
    ⟨[], k, 0, h2, by rw [List.map_singleton, forest_one]; exact h3, .inl ⟨rfl, rfl⟩, fun _ _ l => l⟩
    ?_ (fun _ _ h => dec_true_false h)
  clear h2 h3
  intro ⟨c, r, before, o⟩ ⟨ps, j, b, k1, k2, k3, k4⟩ _
  dsimp only at k1 k2 k3 k4 ⊢
  room
  rw [k1.peek D]
  tidy
  rw [wp_ite]; refine ⟨fun l1 => ?_, fun l1 => ?_⟩
  · read step_owes k1 D with u r2 ⟨-, l2⟩
    read whole_owes l2 D with u r3 ⟨l3, l4⟩
    rw [Int.add_assoc] at l4
    exact ⟨⟨ps, _, b, l4, k2, k3, fun bs e l => k4 _ _ (.cast l1 l3 l)⟩, by omega⟩
  rw [wp_ite]; refine ⟨fun l2 => ?_, fun l2 => ?_⟩
  · tidy
    read close_owes hs hn Prog.source.EXPRESSION 0 _ k2 rfl with u q2 l3
    done; refine ⟨.of (a :: ps), j, .of h1 ?_, k1, ?_⟩
    · have := k4 [] j (.stop l1 (no_sign _ l2)); rwa [List.append_nil] at this
    · unfold Expr.tree; rw [partTrees_map]; exact l3
  obtain ⟨t, ht⟩ := sign_some _ l2
  rw [sign_is _ t ht]
  have hge : (Prog.source.PLUS + (t.val : Int) ≥ Prog.source.EQUAL) ↔ 10 ≤ t.val := by clear ht; revert t; decide
  tidy
  refine wp_join (P := fun y : Int => ∃ b' : Int, ((y = 0 ∧ b' = 0) ∨ ∃ s : Fin 18, s.val < 10 ∧ b' = family s ∧
      y = Prog.«parse.values».family (Prog.source.PLUS + s.val)) ∧
    ∀ p k bs e, PartAt D L (j + 1) p k → RestAt D L b' k bs e → RestAt D L b j (.sign t :: p :: bs) e) ?_
    (fun y ⟨b', m1, m2⟩ => ?_)
  · rw [wp_ite]; refine ⟨fun l3 => ?_, fun l3 => ?_⟩
    · tidy; exact ⟨0, .inl ⟨by trivial, by trivial⟩, fun p k bs e c1 c2 => .claim ht (hge.1 l3) c1 c2⟩
    · have l3 : t.val < 10 := Nat.not_le.1 fun k => l3 (hge.2 k)
      rw [wp_ite]; refine ⟨fun _ => by done, fun l4 => ?_⟩
      tidy
      refine ⟨family t, .inr ⟨t, l3, rfl, rfl⟩, fun p k bs e c1 c2 => .sign ht l3 ?_ c1 c2⟩
      rcases k3 with ⟨-, k3⟩ | ⟨s', k5, k6, k7⟩
      · exact .inl k3
      · right; rw [k6]
        have l5 : before = Prog.«parse.values».family (Prog.source.PLUS + t.val) := by
          refine Decidable.not_not.1 fun l => l4 ⟨?_, l⟩
          rw [k7]; clear l4 k7 k6; revert s'; decide
        rw [k7] at l5
        exact ((family_is s' k5).2 t l3).1 l5
  read step_owes k1 D with u r2 ⟨-, l3⟩
  read leaf_owes k2 (Prog.source.PLUS + t.val) 0 with u q2 l4
  read hp (deep - 1) l3 l4 with u ⟨r3, q3⟩ ⟨p, j2, l5, l6, l7⟩
  refine ⟨⟨ps ++ [.sign t, p], j2, b', l6, ?_, m1, fun bs e l => ?_⟩, by omega⟩
  · rw [← List.cons_append, List.map_append, forest_append]
    rw [List.append_assoc] at l7
    rw [show [Part.sign t, p].map Part.tree = [(Part.sign t).tree, p.tree] from rfl, forest_cons, forest_one]; exact l7
  · rw [List.append_assoc]; exact k4 _ _ (m2 _ _ _ _ l5 l)

theorem reads_owe (D : Desk) (m : Nat) : ReadsOwe D (valuesTie m) := by
  induction m with
  | zero => constructor <;> intro _ _ _ _ _ _ <;> intros <;> done
  | succ m ih => exact ⟨argument_step ih, changed_step ih, call_step ih, made_step ih, list_step ih, array_step ih,
      place_step ih, part_step ih, expression_step ih⟩

/-- **An expression is read as the grammar says.** -/
theorem expression_gets (D : Desk) {L : Env} {i : Int} {r : Reading} {o0 o : Wds} {s : List Int} (deep : Int)
    (h : Stand L i r) (hs : Since o0 s o) :
    Gets L o0 s (fun e => e.tree.words) (ExprAt D L i) (Prog.«parse.values».expression D r o deep) :=
  (reads_owe D _).expression deep h hs

theorem call_gets (D : Desk) {L : Env} {i : Int} {r : Reading} {o0 o : Wds} {s : List Int} (deep f k : Int)
    (h : Stand L i r) (hs : Since o0 s o) (hc : Called D L i f k) :
    Gets L o0 s (fun as => (callTree f as).words) (CallAt D L i f) (Prog.«parse.values».call D r o f deep) :=
  (reads_owe D _).call deep f k h hs hc

theorem changed_gets (D : Desk) {L : Env} {i : Int} {r : Reading} {o0 o : Wds} {s : List Int} (deep : Int)
    (h : Stand L i r) (hs : Since o0 s o) :
    Gets L o0 s (fun p => p.tree.words) (ChangedAt D L i) (Prog.«parse.values».changed D r o deep) :=
  (reads_owe D _).changed deep h hs

#print axioms expression_gets
