import ReadLists
/-! # Places -/
open Gab' Spec Source Grammar

variable {D : Desk} {m : Nat}

theorem dec_true_false {p : Prop} (h : dec True = false) : p := by cases h

theorem place_step (ih : ReadsOwe D (valuesTie m)) : PlaceOwes D (valuesTie (m + 1)).2.2.2.2.2.2.1 := by
  enter m ih
  have he := ih.expression
  dsimp only at he ⊢
  intro L i r o0 o s deep h hs
  refine owes_body ?_
  room
  read open_owes hs with n q hn
  room
  have hd := declared_is h D i
  rw [h.place, local_eq h]
  generalize Prog.«parse.types».declared D r i = c at hd ⊢
  tidy
  refine wp_join (P := fun y : Reading × Wds => ∃ (g : Bool) (x j : Int), Stand L j y.1 ∧
    Since q (Source.leaf (if g then Prog.source.GLOBAL else Prog.source.VARIABLE) x).words y.2 ∧
    ∀ ss e, StepsAt D L j ss e → PlaceAt D L i (.of g x ss) e) ?_ (fun y ⟨g, x, j, l3, l4, l5⟩ => ?_)
  · rcases hd with ⟨h3, j, k⟩ | ⟨h3, h4⟩
    · rw [ite_eq_left h3, wp_ite]
      refine ⟨fun _ => by done, fun h5 => ?_⟩
      read name_after h D k with u r1 h6
      read leaf_owes (Since.start hn.2.1) _ _ with u q1 h7
      exact ⟨true, c, j, h6, h7, fun ss e l => .constant k (Decidable.not_not.1 h5) l⟩
    · rw [ite_eq_right (by omega), wp_ite]
      refine ⟨fun _ => by done, fun h5 => ?_⟩
      read take_owes h D Prog.desk.NAME with u r1 ⟨-, h6, h7⟩
      read leaf_owes (Since.start hn.2.1) _ _ with u q1 h8
      exact ⟨false, i, _, h7, h8, fun ss e l => .name h4 (Decidable.not_not.1 h5) h6 l⟩
  obtain ⟨r1, q1⟩ := y
  dsimp only at l3 l4 ⊢
  tidy
  refine loop_wp (fun y : Int × Reading × Wds => ∃ (ss : List Step) (j : Int), Stand L j y.2.1 ∧
    Since q (forest ((Source.leaf (if g then Prog.source.GLOBAL else Prog.source.VARIABLE) x) :: ss.map Step.tree)) y.2.2 ∧
    ∀ bs e, StepsAt D L j bs e → PlaceAt D L i (.of g x (ss ++ bs)) e)
    ⟨[], j, l3, by rw [List.map_nil, forest_one]; exact l4, l5⟩ ?_ (fun _ _ h => dec_true_false h)
  clear l3 l4 l5 hd h
  intro ⟨c', r, o⟩ ⟨as, j, k1, k2, k3⟩ _
  dsimp only at k1 k2 k3 ⊢
  room
  read may_owes k1 D 46 with b r2 hb
  rcases hb with ⟨rfl, h3, h4⟩ | ⟨rfl, h3, h4⟩
  · rw [ite_eq_left rfl]
    read take_owes h4 D Prog.desk.NAME with x' r3 ⟨rfl, h5, h6⟩
    rw [Int.add_assoc] at h6
    rw [h6.peek D, wp_ite]; refine ⟨fun _ => by done, fun h7 => ?_⟩
    read leaf_owes k2 _ _ with u q3 h8
    refine ⟨⟨as ++ [.field (j + 1)], _, h6, ?_, fun bs e l => ?_⟩, by omega⟩
    · rw [List.map_append, ← List.cons_append, forest_append, List.map_singleton, forest_one]; exact h8
    · rw [List.append_assoc]; exact k3 _ _ (.field h3 h5 h7 l)
  rw [ite_eq_right Bool.false_ne_true]
  read may_owes h4 D 91 with b r3 hb
  rcases hb with ⟨rfl, h5, h6⟩ | ⟨rfl, h5, h6⟩
  · rw [ite_eq_right (fun h => h rfl)]
    read open_owes k2 with n1 q3 hn1
    read he (deep - 1) h6 (Since.start hn1.2.1) with u ⟨r4, q4⟩ ⟨a, j2, h7, h8, h9⟩
    read may_owes h8 D _ with b r5 hb
    refine wp_join (P := fun y : Reading × Wds × Int => ∃ (t : Step) (ks : List Tree) (j3 : Int), Stand L j3 y.1 ∧
      Since q3 (forest ks) y.2.1 ∧ t.tree = .node y.2.2 0 ks ∧
      ∀ bs e, kind D.t j3 = 93 → StepsAt D L (j3 + 1) bs e → StepsAt D L j (t :: bs) e) ?_
      (fun y ⟨t, ks, j3, m3, m4, m5, m6⟩ => ?_)
    · rcases hb with ⟨rfl, l3, l4⟩ | ⟨rfl, l3, l4⟩
      · rw [ite_eq_left rfl]
        read he (deep - 1) l4 h9 with u ⟨r6, q5⟩ ⟨a2, j3, m1, m2, m3⟩
        exact ⟨.range a a2, [a.tree, a2.tree], j3, m2, by rw [forest_cons, forest_one]; exact m3, rfl,
          fun bs e c1 c2 => .range h5 h7 l3 m1 c1 c2⟩
      · rw [ite_eq_right Bool.false_ne_true]; tidy
        exact ⟨.index a, [a.tree], j2, l4, by rw [forest_one]; exact h9, rfl, fun bs e c1 c2 => .index h5 h7 c1 c2⟩
    obtain ⟨r7, q7, row⟩ := y
    dsimp only at m3 m4 m5 ⊢
    read take_owes m3 D 93 with u r8 ⟨-, m7, m8⟩
    read close_owes k2 hn1 row 0 ks m4 rfl with u q8 m9
    refine ⟨⟨as ++ [t], _, m8, ?_, fun bs e l => ?_⟩, by omega⟩
    · rw [List.map_append, ← List.cons_append, forest_append, List.map_singleton, forest_one, m5]; exact m9
    · rw [List.append_assoc]; exact k3 _ _ (m6 _ _ m7 l)
  rw [ite_eq_left Bool.false_ne_true]
  tidy
  read close_owes hs hn Prog.source.PLACE 0 _ k2 rfl with u q3 h8
  done; refine ⟨.of g x as, j, ?_, h6, ?_⟩
  · have := k3 [] j (.stop h3 h5); rwa [List.append_nil] at this
  · unfold Place.tree; rw [stepTrees_map]; exact h8
