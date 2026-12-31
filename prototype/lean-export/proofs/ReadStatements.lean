import ReadLoops
/-! # New variables, assignments, and every statement -/
open Gab' Spec Source Grammar

variable {D : Desk} {m : Nat}

theorem one_gets (D : Desk) {L : Env} {i : Int} {r : Reading} {o0 o : Wds} {s : List Int} (deep : Int)
    (h : Stand L i r) (hs : Since o0 s o) :
    Gets L o0 s (fun t => t.tree.words) (TypeAt D L i) (Prog.«parse.types».one D r o deep) := type_gets D _ deep h hs

theorem variable_step (ih : LinesReadOwe D (linesTie m)) : VariableOwes D (linesTie (m + 1)).2.2.2.2.2.1 := by
  enter_lines m ih
  have hf := ih.finish
  dsimp only at hf ⊢
  intro L i r o0 o s deep h hs h1
  refine owes_body ?_
  room
  read step_owes h D with u r1 ⟨-, h2⟩
  read may_owes h2 D Prog.desk.MUT with b r2 hb
  obtain ⟨k, h3, h4⟩ := May.is hb
  read open_owes hs with n q hn
  rw [h4.place]
  read binder_gets h4 D (Since.start hn.2.1) with u ⟨r3, q1⟩ ⟨x, h5, h6, h7⟩
  read may_owes h6 D 58 with b r4 hb
  have h8 : ∃ e, (b = true → kind D.t (k + 1) = 58 ∧ e = k + 1 + 1) ∧ (b = false → kind D.t (k + 1) ≠ 58 ∧ e = k + 1) ∧
      Stand L e r4 := by
    rcases hb with ⟨rfl, l1, l2⟩ | ⟨rfl, l1, l2⟩
    · exact ⟨_, fun _ => ⟨l1, rfl⟩, fun k => (nomatch k), l2⟩
    · exact ⟨_, fun k => (nomatch k), fun _ => ⟨l1, rfl⟩, l2⟩
  obtain ⟨e, l1, l2, l3⟩ := h8
  rw [l3.place]
  refine wp_join (P := fun y : Reading × Wds => ∃ (t : Option Ty) (j : Int), TypedAt D L (k + 1) t j ∧ Stand L j y.1 ∧
    Since q (Source.binder x).words y.2 ∧ (t.isSome = b)) ?_ (fun y ⟨t, j, m1, m2, m3, m4⟩ => ?_)
  · cases b with
    | true =>
      rw [ite_eq_left rfl]
      read one_gets D 9 l3 (Since.start h7.1) with u ⟨r5, q2⟩ ⟨t, j, l4, l5, l6⟩
      obtain ⟨l7, rfl⟩ := l1 rfl
      exact ⟨some t, j, .inl ⟨l7, t, rfl, l4⟩, l5, h7.back l6, rfl⟩
    | false =>
      rw [ite_eq_right Bool.false_ne_true]; tidy
      obtain ⟨l7, rfl⟩ := l2 rfl
      exact ⟨none, _, .inr ⟨l7, rfl, rfl⟩, l3, h7, rfl⟩
  obtain ⟨r5, q2⟩ := y
  dsimp only at m2 m3 ⊢
  read take_owes m2 D 61 with u r6 ⟨-, m5, m6⟩
  have m7 := effect_is m6 D
  generalize Prog.«parse.statements».effect D r6 = f at m7 ⊢
  rcases m7 with ⟨m7, m8⟩ | ⟨m7, m8⟩
  · rw [ite_eq_left m7]
    have k1 := (Since.start hn.2.1).back m3
    read open_owes k1 with n1 q3 hn1
    read named_owes h5 (Since.start hn1.2.1) with u q4 k2
    read close_owes k1 hn1 Prog.source.BIND 0 [Source.binder x] k2 with u q5 k3
    read hf (deep - 1) f (.bind x) m6 hs hn k3 m8 with u ⟨r7, q6⟩ ⟨⟨as, w⟩, j2, ⟨k4, k5, k6, kz⟩, k7, k8⟩
    read known_owes k7 D h5 with u r8 ⟨k9, kf⟩
    done; exact ⟨[.effect (.bind x) f as w], news x, j2, .bindCall h1 h3 h5 m1 m5 m8 k5 k6 kz kf, k9, by rw [lineWords_one]; exact k8⟩
  · rw [ite_eq_right (by omega)]
    read expression_gets D (deep - 1) m6 m3 with u ⟨r7, q3⟩ ⟨a, j2, k1, k2, k3⟩
    refine wp_join (P := fun y : Reading × Wds => Stand L j2 y.1 ∧
      Since q (forest (Source.binder x :: a.tree :: (t.map Ty.tree).toList)) y.2) ?_ (fun y ⟨k4, k5⟩ => ?_)
    · cases b with
      | true =>
        rw [ite_eq_left rfl]
        obtain ⟨l7, rfl⟩ := l1 rfl
        read one_gets D 9 (k2.move _ l3.from0) k3 with u ⟨r8, q4⟩ ⟨t', j', l4, l5, l6⟩
        rcases m1 with ⟨_, t2, rfl, m1⟩ | ⟨m1, _⟩
        · obtain ⟨rfl, -⟩ := m1.det l4
          refine ⟨?_, l6.1, by rw [l6.2, show (Option.map Ty.tree (some t2)).toList = [t2.tree] from rfl]; parts⟩
          rw [k2.place]; exact l5.move _ k2.from0
        · exact absurd l7 m1
      | false =>
        rw [ite_eq_right Bool.false_ne_true]; tidy
        cases t with
        | some t => cases m4
        | none => exact ⟨k2, k3.1, by rw [k3.2, show (Option.map Ty.tree none).toList = [] from rfl]; parts⟩
    obtain ⟨r8, q4⟩ := y
    dsimp only at k4 k5 ⊢
    read take_owes k4 D 59 with u r9 ⟨-, k6, k7⟩
    read close_owes hs hn Prog.source.LET 0 _ k5 rfl with u q5 k8
    read known_owes k7 D h5 with u r8 ⟨k9, kf⟩
    done; exact ⟨[.bind x a t], news x, _, .bind h1 h3 h5 m1 m5 m8 k1 k6 kf, k9, by rw [lineWords_one]; exact k8⟩

theorem assignment_step (ih : LinesReadOwe D (linesTie m)) : AssignmentOwes D (linesTie (m + 1)).1 := by
  enter_lines m ih
  have hf := ih.finish
  dsimp only at hf ⊢
  intro L i r o0 o s deep h hs h1 h2
  refine owes_body ?_
  room
  read open_owes hs with n q hn
  rw [h.place]
  read changed_gets D (deep - 1) h (Since.start hn.2.1) with u ⟨r1, q1⟩ ⟨p, k, h3, h4, h5⟩
  rw [h4.peek D]
  have h6 := operated_is (kind D.t k)
  have h7 : ∀ t : Fin 18, Prog.source.PLUS + (t.val : Int) ≠ Prog.source.EXPRESSION := by decide
  rcases h6 with ⟨t, h6, h8⟩ | h8
  · rw [h8, ite_eq_left (h7 t)]
    read step_owes h4 D with u r2 ⟨-, h9⟩
    read open_owes h5 with n1 q2 hn1
    read changed_gets D (deep - 1) (h9.move i h.from0) (Since.start hn1.2.1) with u ⟨r3, q3⟩ ⟨p', k', l1, l2, l3⟩
    obtain ⟨rfl, rfl⟩ := h3.det l1
    rw [h9.place]
    read leaf_owes l3 _ _ with u q4 l4
    read open_owes l4 with n2 q5 hn2
    read expression_gets D (deep - 1) (l2.move _ h9.from0) (Since.start hn2.2.1) with u ⟨r4, q6⟩ ⟨e, j, l5, l6, l7⟩
    read close_owes l4 hn2 Prog.source.GROUP 0 [e.tree] l7 with u q7 l8
    read close_owes h5 hn1 Prog.source.EXPRESSION 0 (partTrees [.place p.place, .sign t, .group e])
      (show Since q2 (forest [p.tree, (Part.sign t).tree, (Part.group e).tree]) q7 from ⟨l8.1, by rw [l8.2]; parts; rfl⟩)
      rfl with u q8 l9
    read take_owes l6 D 59 with u r5 ⟨-, m1, m2⟩
    read close_owes hs hn Prog.source.SET 0 [p.tree, (Expr.of [.place p.place, .sign t, .group e]).tree]
      l9 (by parts; rfl) with u q9 m3
    done; exact ⟨[.set p (.of [.place p.place, .sign t, .group e])], [], _, .compound h1 h2 h3 h6 l5 m1, m2.nil,
      by rw [lineWords_one]; exact m3⟩
  · rw [h8, ite_eq_right (fun k => k rfl)]
    read take_owes h4 D 61 with u r2 ⟨-, m5, m6⟩
    have m7 := effect_is m6 D
    generalize Prog.«parse.statements».effect D r2 = f at m7 ⊢
    rcases m7 with ⟨m7, m8⟩ | ⟨m7, m8⟩
    · rw [ite_eq_left m7]
      have k1 := (Since.start hn.2.1).back h5
      read open_owes k1 with n1 q3 hn1
      read changed_gets D (deep - 1) (m6.move i h.from0) (Since.start hn1.2.1) with u ⟨r3, q4⟩ ⟨p', k', l1, l2, l3⟩
      obtain ⟨rfl, rfl⟩ := h3.det l1
      rw [m6.place]
      read close_owes k1 hn1 Prog.source.TO 0 [p.tree] l3 with u q5 k3
      read hf (deep - 1) f (.to p) (l2.move _ m6.from0) hs hn k3 m8 with u ⟨r7, q6⟩ ⟨⟨as, w⟩, j2, ⟨k4, k5, k6, kz⟩, k7, k8⟩
      done; exact ⟨[.effect (.to p) f as w], [], j2, .setCall h1 h2 h3 m5 m8 k5 k6 kz, k7.nil, by rw [lineWords_one]; exact k8⟩
    · rw [ite_eq_right (by omega)]
      read expression_gets D (deep - 1) m6 h5 with u ⟨r7, q3⟩ ⟨a, j2, k1, k2, k3⟩
      read take_owes k2 D 59 with u r9 ⟨-, k6, k7⟩
      read close_owes hs hn Prog.source.SET 0 [p.tree, a.tree] k3 with u q5 k8
      done; exact ⟨[.set p a], [], _, .set h1 h2 h3 m5 m8 k1 k6, k7.nil, by rw [lineWords_one]; exact k8⟩

theorem statement_reads (ih : LinesReadOwe D (linesTie m)) : StatementOwes D (linesTie (m + 1)).2.2.2.2.2.2.1 := by
  enter_lines m ih
  have hf := ih.finish
  have hv := ih.variable_
  have hc := ih.choice
  have hw := ih.while_loop
  have hr := ih.for_loop
  have hi := ih.inside
  have ha := ih.assignment
  dsimp only at hf hv hc hw hr hi ha ⊢
  intro L i r o0 o s deep h hs
  refine owes_body ?_
  room
  rw [h.peek D]
  tidy
  rw [wp_ite]; refine ⟨fun k1 => ?_, fun k1 => ?_⟩
  · read hv (deep - 1) h hs k1 with u ⟨r1, q1⟩ h1
    done; exact h1
  rw [wp_ite]; refine ⟨fun k2 => ?_, fun k2 => ?_⟩
  · read hc (deep - 1) h hs with u ⟨r1, q1⟩ ⟨x, j, h1, h2, h3⟩
    done; exact ⟨[x], [], j, .when k2 h1, h2.nil, by rw [lineWords_one]; exact h3⟩
  rw [wp_ite]; refine ⟨fun k3 => ?_, fun k3 => ?_⟩
  · read hw (deep - 1) h hs k3 with u ⟨r1, q1⟩ h1
    done; exact h1
  rw [wp_ite]; refine ⟨fun k4 => ?_, fun k4 => ?_⟩
  · read hr (deep - 1) h hs k4 with u ⟨r1, q1⟩ h1
    done; exact h1
  rw [wp_ite]; refine ⟨fun k5 => ?_, fun k5 => ?_⟩
  · read open_owes hs with n q hn
    read behind_owes h D with f r1 ⟨h1, h2⟩
    read step_owes h1 D with u r2 ⟨-, h3⟩
    rcases h2 with ⟨m7, m8⟩ | ⟨m7, m8⟩
    · rw [ite_eq_left m7]
      read leaf_owes (Since.start hn.2.1) _ _ with u q1 h4
      read hf (deep - 1) f .returned h3 hs hn h4 m8 with u ⟨r7, q6⟩ ⟨⟨as, w⟩, j2, ⟨l4, l5, l6, lz⟩, l7, l8⟩
      done; exact ⟨[.effect .returned f as w], [], j2, .retCall k5 m8 l5 l6 lz, l7.nil, by rw [lineWords_one]; exact l8⟩
    · rw [ite_eq_right (by omega), h3.peek D]
      tidy
      refine wp_join (P := fun y : Reading × Wds => ∃ (e : Option Expr) (j : Int), Stand L j y.1 ∧
        Since q (forest (e.map Expr.tree).toList) y.2 ∧
        (kind D.t j = 59 → LineAt D L i [.ret e] [] (j + 1))) ?_ (fun y ⟨e, j, l1, l2, l3⟩ => ?_)
      · rw [wp_ite]; refine ⟨fun h4 => ?_, fun h4 => ?_⟩
        · read expression_gets D (deep - 1) h3 (Since.start hn.2.1) with u ⟨r7, q3⟩ ⟨a, j2, l1, l2, l3⟩
          exact ⟨some a, j2, l2, ⟨l3.1, by rw [l3.2]; exact (congrArg _ (forest_one _)).symm⟩, fun l => .ret k5 m8 h4 l1 l⟩
        · tidy; exact ⟨none, _, h3, Since.start hn.2.1, fun l => by
            rw [Int.add_assoc]; exact .leave k5 m8 l⟩
      obtain ⟨r7, q3⟩ := y
      dsimp only at l1 l2 ⊢
      read take_owes l1 D 59 with u r9 ⟨-, m1, m2⟩
      read close_owes hs hn Prog.source.RETURN 0 _ l2 rfl with u q5 m3
      done; exact ⟨[.ret e], [], _, l3 m1, m2.nil, by rw [lineWords_one]; exact m3⟩
  rw [wp_ite]; refine ⟨fun k6 => ?_, fun k6 => ?_⟩
  · read step_owes h D with u r2 ⟨-, h3⟩
    read open_owes hs with n q hn
    read expression_gets D (deep - 1) h3 (Since.start hn.2.1) with u ⟨r7, q3⟩ ⟨a, j2, l1, l2, l3⟩
    read take_owes l2 D 59 with u r9 ⟨-, m1, m2⟩
    read close_owes hs hn Prog.source.FAIL 0 [a.tree] l3 with u q5 m3
    done; exact ⟨[.fail a], [], _, .fail k6 l1 m1, m2.nil, by rw [lineWords_one]; exact m3⟩
  rw [wp_ite]; refine ⟨fun k7 => ?_, fun k7 => ?_⟩
  · read step_owes h D with u r2 ⟨-, h3⟩
    read take_owes h3 D 59 with u r9 ⟨-, m1, m2⟩
    rw [Int.add_assoc] at m2
    refine wp_join (P := fun q : Wds => ∃ x : Stmt, LineAt D L i [x] [] (i + 2) ∧ Since o0 (s ++ x.tree.words) q) ?_
      (fun y ⟨x, l1, l2⟩ => ?_)
    · rw [wp_ite]; refine ⟨fun h4 => ?_, fun h4 => ?_⟩
      · read leaf_owes hs _ _ with u q1 h5
        exact ⟨.stop, .stop h4 m1, h5⟩
      · read leaf_owes hs _ _ with u q1 h5
        exact ⟨.again, .again (k7.resolve_left h4) m1, h5⟩
    done; exact ⟨[x], [], _, l1, m2.nil, by rw [lineWords_one]; exact l2⟩
  rw [wp_ite]; refine ⟨fun k8 => ?_, fun k8 => ?_⟩
  · read hi (deep - 1) h hs with u ⟨r1, q1⟩ ⟨x, j, h1, h2, h3⟩
    done; exact ⟨x, [], j, .inside k8 h1, h2.nil, h3⟩
  have hopen : Open (kind D.t i) := ⟨k1, k2, k3, k4, k5, k6, fun k => k7 (.inl k), fun k => k7 (.inr k), k8⟩
  have m7 := effect_is h D
  generalize Prog.«parse.statements».effect D r = f at m7 ⊢
  rcases m7 with ⟨m7, m8⟩ | ⟨m7, m8⟩
  · rw [ite_eq_left m7]
    read open_owes hs with n q hn
    read leaf_owes (Since.start hn.2.1) _ _ with u q1 h4
    read hf (deep - 1) f .nobody h hs hn h4 m8 with u ⟨r7, q6⟩ ⟨⟨as, w⟩, j2, ⟨l4, l5, l6, lz⟩, l7, l8⟩
    done; exact ⟨[.effect .nobody f as w], [], j2, .call hopen m8 l5 l6 lz, l7.nil, by rw [lineWords_one]; exact l8⟩
  · rw [ite_eq_right (by omega)]
    read ha (deep - 1) h hs hopen m8 with u ⟨r1, q1⟩ h1
    done; exact h1

theorem lines_read_owe (D : Desk) (m : Nat) : LinesReadOwe D (linesTie m) := by
  induction m with
  | zero => constructor <;> intro _ _ _ _ _ _ <;> intros <;> done
  | succ m ih => exact ⟨assignment_step ih, for_step ih, while_step ih, choice_reads ih, finish_step ih, variable_step ih,
      statement_reads ih, inside_step ih, block_reads ih, handler_reads ih⟩

/-- **A block is read as the grammar says.** -/
theorem block_gets (D : Desk) {L : Env} {i : Int} {r : Reading} {o0 o : Wds} {s : List Int} (deep : Int)
    (h : Stand L i r) (hs : Since o0 s o) :
    Gets L o0 s (fun b => b.tree.words) (BlockAt D L i) (Prog.«parse.statements».block D r o deep) :=
  (lines_read_owe D _).block deep h hs

#print axioms block_gets
