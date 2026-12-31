import ReadValues
/-! # Lists, records that are made, and places -/
open Gab' Spec Source Grammar

variable {D : Desk} {m : Nat}

theorem list_step (ih : ReadsOwe D (valuesTie m)) : ListOwes D (valuesTie (m + 1)).2.2.2.2.1 := by
  enter m ih
  have he := ih.expression
  dsimp only at he ⊢
  intro L i r o0 o s deep t h hs
  refine owes_body ?_
  room
  tidy
  refine loop_wp (fun x : Int × Reading × Wds => ∃ (es : List Expr) (j : Int), Stand L j x.2.1 ∧
    Since o0 (s ++ listWords es) x.2.2 ∧ ∀ bs e, ListAt D L t j bs e → ListAt D L t i (es ++ bs) e)
    ⟨[], _, h, by rw [show listWords [] = [] from rfl, List.append_nil]; exact hs, fun _ _ l => l⟩ ?_ ?_
  · intro ⟨c, r, o⟩ ⟨as, j, k1, k2, k3⟩ k4
    dsimp only at k1 k2 k3 k4 ⊢
    rw [k1.peek D] at k4
    have k4 : kind D.t j ≠ t := of_decide_eq_true k4
    rw [wp_ite]; refine ⟨fun _ => by done, fun k5 => ?_⟩
    read he (deep - 1) k1 k2 with u ⟨r6, q2⟩ ⟨a, j2, m5, m6, m7⟩
    comma D m6 to t with r8 j3 l6 l7
    tidy
    refine ⟨⟨as ++ [a], j3, l7, ?_, fun bs e l => ?_⟩, by omega⟩
    · unfold listWords; rw [List.map_append, forest_append, List.map_singleton, forest_one, ← List.append_assoc]; exact m7
    · rw [List.append_assoc]; exact k3 _ _ (.more k4 m5 l6 l)
  · intro ⟨c, r, o⟩ ⟨as, j, k1, k2, k3⟩ k4
    dsimp only at k1 k2 k3 k4 ⊢
    read take_owes k1 D t with u r3 ⟨-, k5, k6⟩
    done; refine ⟨as, _, ?_, k6, k2⟩
    have := k3 [] _ (.done k5); rwa [List.append_nil] at this

theorem made_step (ih : ReadsOwe D (valuesTie m)) : MadeOwes D (valuesTie (m + 1)).2.2.2.1 := by
  enter m ih
  have he := ih.expression
  dsimp only at he ⊢
  intro L i r o0 o s deep c k h hs h1
  refine owes_body ?_
  room
  read open_owes hs with n q hn
  read name_after h D h1.1 with u r1 h2
  read take_owes h2 D 40 with u r2 ⟨-, -, h3⟩
  refine loop_wp (fun x : Int × Reading × Wds => ∃ (as : List Field) (j : Int), Stand L j x.2.1 ∧
    Since q (forest (as.map Field.tree)) x.2.2 ∧ ∀ bs e, FieldsAt D L j bs e → FieldsAt D L (k + 1) (as ++ bs) e)
    ⟨[], _, h3, Since.start hn.2.1, fun _ _ l => l⟩ ?_ ?_
  · intro ⟨c, r, o⟩ ⟨as, j, k1, k2, k3⟩ k4
    dsimp only at k1 k2 k3 k4 ⊢
    rw [wp_ite]; refine ⟨fun _ => by done, fun k5 => ?_⟩
    read take_owes k1 D Prog.desk.NAME with x r3 ⟨rfl, l1, l2⟩
    read open_owes k2 with n1 q1 hn1
    read may_owes l2 D 58 with b r4 hb
    refine wp_join (P := fun y : Reading × Wds => ∃ (e : Expr) (j2 : Int), Stand L j2 y.1 ∧
      Since q1 e.tree.words y.2 ∧ ∀ j3 bs j4, Comma D 41 j2 j3 → FieldsAt D L j3 bs j4 →
        FieldsAt D L x (.of x e :: bs) j4) ?_ (fun y ⟨a, j2, l3, l4, l5⟩ => ?_)
    · rcases hb with ⟨rfl, l3, l4⟩ | ⟨rfl, l3, l4⟩
      · rw [ite_eq_left rfl]
        read he (deep - 1) l4 (Since.start hn1.2.1) with u ⟨r6, q2⟩ ⟨a, j2, m5, m6, m7⟩
        rw [Int.add_assoc] at m5
        exact ⟨a, j2, m6, m7, fun j3 bs j4 c1 c2 => .named l1 l3 m5 c1 c2⟩
      · rw [ite_eq_right Bool.false_ne_true, local_eq l4, lent_eq l4]
        rw [wp_ite]; refine ⟨fun _ => by done, fun l5 => ?_⟩
        rw [wp_ite]; refine ⟨fun _ => by done, fun l6 => ?_⟩
        read variable_owes (Since.start hn1.2.1) x with u q2 m7
        exact ⟨variable_ x, _, l4, m7, fun j3 bs j4 c1 c2 =>
          .short l1 l3 (Decidable.not_not.1 l5) (Bool.eq_false_iff.2 l6) c1 c2⟩
    obtain ⟨r7, q7⟩ := y
    dsimp only at l3 l4 ⊢
    read close_owes k2 hn1 Prog.source.FIELD_IS x [a.tree] l4 with u q3 m8
    comma D l3 to 41 with r8 j3 l6 l7
    tidy
    refine ⟨⟨as ++ [.of x a], j3, l7, ?_, fun bs e l => ?_⟩, by omega⟩
    · rw [List.map_append, forest_append, List.map_singleton, forest_one]; exact m8
    · rw [List.append_assoc]; exact k3 _ _ (l5 _ _ _ l6 l)
  · intro ⟨c', r, o⟩ ⟨as, j, k1, k2, k3⟩ k4
    dsimp only at k1 k2 k3 k4 ⊢
    read take_owes k1 D 41 with u r3 ⟨-, k5, k6⟩
    read close_owes hs hn Prog.source.MADE c _ k2 rfl with u q3 k7
    done; refine ⟨as, _, ?_, k6, k7⟩
    have := k3 [] _ (.done k5); rwa [List.append_nil] at this

theorem array_step (ih : ReadsOwe D (valuesTie m)) : ArrayOwes D (valuesTie (m + 1)).2.2.2.2.2.1 := by
  enter m ih
  have he := ih.expression
  have hl := ih.list
  dsimp only at he hl ⊢
  intro L i r o0 o s deep h hs h1
  refine owes_body ?_
  room
  read step_owes h D with u r1 ⟨-, h2⟩
  read open_owes hs with n q hn
  read may_owes h2 D 93 with b r2 hb
  rcases hb with ⟨rfl, h3, h4⟩ | ⟨rfl, h3, h4⟩
  · rw [ite_eq_left rfl]; done
  rw [ite_eq_right Bool.false_ne_true]
  read he (deep - 1) h4 (Since.start hn.2.1) with u ⟨r3, q1⟩ ⟨a, k, h5, h6, h7⟩
  read may_owes h6 D 59 with b r4 hb
  rcases hb with ⟨rfl, h8, h9⟩ | ⟨rfl, h8, h9⟩
  · rw [ite_eq_left rfl]
    read he (deep - 1) h9 h7 with u ⟨r5, q2⟩ ⟨a2, k2, l5, l6, l7⟩
    read take_owes l6 D 93 with u r6 ⟨-, m1, m2⟩
    read close_owes hs hn Prog.source.REPEAT 0 [a.tree, a2.tree] l7 with u q3 m8
    done; exact ⟨.repeated a a2, _, .repeated h1 h5 h8 l5 m1, m2, m8⟩
  rw [ite_eq_right Bool.false_ne_true]
  read may_owes h9 D 44 with b r5 hb
  refine wp_join (P := fun y : Reading × Wds => ∃ (es : List Expr) (j2 : Int), Stand L j2 y.1 ∧
      Since q (a.tree.words ++ listWords es) y.2 ∧ PartAt D L i (.array (a :: es)) j2) ?_
      (fun y ⟨es, j2, l3, l4, l5⟩ => ?_)
  · rcases hb with ⟨rfl, l3, l4⟩ | ⟨rfl, l3, l4⟩
    · rw [ite_eq_left rfl]
      read hl (deep - 1) 93 l4 h7 with u ⟨r6, q2⟩ ⟨es, j2, m5, m6, m7⟩
      exact ⟨es, j2, m6, m7, .array h1 h5 l3 m5⟩
    · rw [ite_eq_right Bool.false_ne_true]
      read take_owes l4 D 93 with u r6 ⟨-, m1, m2⟩
      exact ⟨[], _, m2, by rw [show listWords [] = [] from rfl, List.append_nil]; exact h7, .one h1 h5 m1⟩
  obtain ⟨r7, q7⟩ := y
  dsimp only at l3 l4 ⊢
  read close_owes hs hn Prog.source.ARRAY 0 (a.tree :: es.map Expr.tree) l4 with u q3 m8
  done; refine ⟨.array (a :: es), _, l5, l3, ?_⟩
  unfold Part.tree; rw [exprTrees_map]; exact m8
