import ReadLines
/-! # Loops and choices -/
open Gab' Spec Source Grammar

theorem lineWords_one (x : Stmt) : lineWords [x] = x.tree.words := forest_one _

variable {D : Desk} {m : Nat}

theorem while_step (ih : LinesReadOwe D (linesTie m)) : WhileOwes D (linesTie (m + 1)).2.2.1 := by
  enter_lines m ih
  have hb := ih.block
  dsimp only at hb ⊢
  intro L i r o0 o s deep h hs h1
  refine owes_body ?_
  room
  read step_owes h D with u r1 ⟨-, h2⟩
  read open_owes hs with n q hn
  read expression_gets D (deep - 1) h2 (Since.start hn.2.1) with u ⟨r2, q1⟩ ⟨c, k, h3, h4, h5⟩
  read measure_owes h4 D h5 (deep - 1) with b ⟨r3, q2⟩ ⟨x, k', h6, h7, h8, rfl⟩
  rw [wp_ite]; refine ⟨fun _ => by done, fun h9 => ?_⟩
  cases x with
  | none => exact absurd Bool.false_ne_true h9
  | some x =>
    have h8 : Since q (([] ++ c.tree.words) ++ forest [x.tree]) q2 := h8
    read hb (deep - 1) h7 h8 with u ⟨r4, q3⟩ ⟨b, j, l1, l2, l3⟩
    read close_owes hs hn Prog.source.WHILE 0 [c.tree, x.tree, b.tree] l3 with u q4 l4
    done; exact ⟨[.while c x b], [], j, .while h1 h3 h6 l1, l2.nil, by rw [lineWords_one]; exact l4⟩

theorem choice_reads (ih : LinesReadOwe D (linesTie m)) : ChoiceOwes D (linesTie (m + 1)).2.2.2.1 := by
  enter_lines m ih
  have hb := ih.block
  have hc := ih.choice
  dsimp only at hb hc ⊢
  intro L i r o0 o s deep h hs
  refine owes_body ?_
  room
  read step_owes h D with u r1 ⟨-, h2⟩
  read open_owes hs with n q hn
  read expression_gets D (deep - 1) h2 (Since.start hn.2.1) with u ⟨r2, q1⟩ ⟨c, k, h3, h4, h5⟩
  read hb (deep - 1) h4 h5 with u ⟨r3, q2⟩ ⟨a, k', h6, h7, h8⟩
  read may_owes h7 D Prog.desk.ELSE with b r4 hb'
  refine wp_join (P := fun y : Wds × Reading => ∃ (x : Stmt) (ks : List Tree) (j : Int), IfAt D L i x j ∧ Stand L j y.2 ∧
    Since q (forest ks) y.1 ∧ x.tree = .node Prog.source.IF 0 ks) ?_ (fun y ⟨x, ks, j, l1, l2, l3, l4⟩ => ?_)
  · rcases hb' with ⟨rfl, l3, l4⟩ | ⟨rfl, l3, l4⟩
    · rw [ite_eq_left rfl, l4.peek D]; tidy
      rw [wp_ite]; refine ⟨fun l5 => ?_, fun l5 => ?_⟩
      · read open_owes h8 with n1 q3 hn1
        read hc (deep - 1) l4 (Since.start hn1.2.1) with u ⟨r5, q4⟩ ⟨x, j, m1, m2, m3⟩
        read close_owes h8 hn1 Prog.source.BLOCK 0 [x.tree] m3 with u q5 m4
        exact ⟨.choose c a (.of [x]), [c.tree, a.tree, (Block.of [x]).tree], j, .chain h3 h6 l3 l5 m1, m2,
          ⟨m4.1, by rw [m4.2]; parts; rfl⟩, rfl⟩
      · read hb (deep - 1) l4 h8 with u ⟨r5, q4⟩ ⟨x, j, m1, m2, m3⟩
        exact ⟨.choose c a x, [c.tree, a.tree, x.tree], j, .choose h3 h6 l3 l5 m1, m2,
          ⟨m3.1, by rw [m3.2]; parts⟩, rfl⟩
    · rw [ite_eq_right Bool.false_ne_true]; tidy
      exact ⟨.when c a, [c.tree, a.tree], _, .when h3 h6 l3, l4, ⟨h8.1, by rw [h8.2]; parts⟩, rfl⟩
  obtain ⟨q3, r5⟩ := y
  dsimp only at l2 l3 ⊢
  read close_owes hs hn Prog.source.IF 0 ks l3 rfl with u q4 l5
  done; exact ⟨x, j, l1, l2, by rw [l4]; exact l5⟩

theorem for_step (ih : LinesReadOwe D (linesTie m)) : ForOwes D (linesTie (m + 1)).2.1 := by
  enter_lines m ih
  have hb := ih.block
  dsimp only at hb ⊢
  intro L i r o0 o s deep h hs h1
  refine owes_body ?_
  room
  read step_owes h D with u r1 ⟨-, h2⟩
  read open_owes hs with n q hn
  have h0 := env_len h2
  rw [h2.place]
  generalize r1.locals = there at h0 ⊢
  read binder_gets h2 D (Since.start hn.2.1) with u ⟨r2, q1⟩ ⟨x, h3, h4, h5⟩
  read take_owes h4 D Prog.desk.IN with u r3 ⟨-, h6, h7⟩
  rw [Int.add_assoc] at h6 h7; rw [Int.add_assoc] at h7
  read expression_gets D (deep - 1) h7 h5 with u ⟨r4, q2⟩ ⟨a, k, h8, h9, l1⟩
  read may_owes h9 D _ with b r5 hb'
  refine wp_join (P := fun y : Int × Reading × Wds => ∃ (ks : List Tree) (k' : Int), Stand L k' y.2.1 ∧
    Since q (forest ks) y.2.2 ∧ ∀ m n b j, MeasureAt D L k' m n → BlockAt D (L ++ news x) n b j → Fresh D L x →
      ∃ st : Stmt, LineAt D L i [st] [] j ∧ st.tree = .node y.1 0 (ks ++ [b.tree])) ?_ (fun y ⟨ks, k', l2, l3, l4⟩ => ?_)
  · rcases hb' with ⟨rfl, l3, l4⟩ | ⟨rfl, l3, l4⟩
    · rw [ite_eq_left rfl]
      read expression_gets D (deep - 1) l4 l1 with u ⟨r6, q3⟩ ⟨z, k', m1, m2, m3⟩
      exact ⟨[Source.binder x, a.tree, z.tree], k', m2, ⟨m3.1, by rw [m3.2]; parts⟩, fun m n b j c1 c2 c3 =>
        ⟨.for x a z b, .for h1 h3 h6 h8 l3 m1 c1 c2 c3, rfl⟩⟩
    · rw [ite_eq_right Bool.false_ne_true]; tidy
      exact ⟨[Source.binder x, a.tree], k, l4, ⟨l1.1, by rw [l1.2]; parts⟩, fun m n b j c1 c2 c3 =>
        ⟨.each x a b, .each h1 h3 h6 h8 l3 c1 c2 c3, rfl⟩⟩
  obtain ⟨row, r6, q3⟩ := y
  dsimp only at l2 l3 l4 ⊢
  read measure_owes l2 D (Since.start l3.1) (deep - 1) with b ⟨r7, q4⟩ ⟨x', k2, m1, m2, m3, -⟩
  have m4 := l3.back m3
  read known_owes m2 D h3 with u r8 ⟨m5, mf⟩
  read hb (deep - 1) m5 m4 with u ⟨r9, q5⟩ ⟨b, j, m6, m7, m8⟩
  obtain ⟨st, m9, k1⟩ := l4 _ _ _ _ m1 m6 mf
  read close_owes hs hn row 0 (ks ++ [b.tree]) m8 with u q6 k2
  done; refine ⟨[st], [], j, m9, (env_back m7 h0).nil, ?_⟩
  rw [lineWords_one, k1]; exact k2
