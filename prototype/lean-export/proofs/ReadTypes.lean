import Text
import Read
import Prog.parse.types
/-! # Types; and places without ranges -/
open Gab' Spec Source Grammar

theorem May.is {D : Desk} {t i : Int} {b : Bool} {L : Env} {r : Reading}
    (h : (b = true ∧ kind D.t i = t ∧ Stand L (i + 1) r) ∨ (b = false ∧ kind D.t i ≠ t ∧ Stand L i r)) :
    ∃ j, May D t i j ∧ Stand L j r := by
  rcases h with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
  · exact ⟨_, .inl ⟨h1, rfl⟩, h2⟩
  · exact ⟨_, .inr ⟨h1, rfl⟩, h2⟩

theorem simple_gets {L : Env} {i : Int} {r : Reading} (h : Stand L i r) (D : Desk) {o0 o : Wds} {s : List Int}
    (hs : Since o0 s o) (h1 : kind D.t i ≠ code ['&']) (h2 : kind D.t i ≠ code ['[']) :
    Gets L o0 s (fun t => t.tree.words) (TypeAt D L i) (Prog.«parse.types».simple D r o) := by
  unfold Prog.«parse.types».simple
  refine owes_body ?_
  have hd := declared_is h D i
  rw [h.place]
  generalize Prog.«parse.types».declared D r i = c at hd ⊢
  dsimp only
  rcases hd with ⟨h3, j, m⟩ | ⟨h3, h4⟩
  · rw [ite_eq_left h3, wp_ite]
    refine ⟨fun _ => by done, fun h5 => ?_⟩
    read name_after h D m with u r1 h6
    read leaf_owes hs _ _ with u q hq
    done; refine ⟨.named c, j, .named h1 h2 m ?_, h6, hq⟩
    by_cases h7 : D.t.sort[c]! = Prog.desk.RECORD
    · exact .inl h7
    · exact .inr (Decidable.not_not.1 fun h8 => h5 ⟨h7, h8⟩)
  · rw [ite_eq_right (by omega), wp_ite]
    refine ⟨fun h5 => ?_, fun h5 => ?_⟩
    · read step_owes h D with u r1 ⟨-, h6⟩
      read leaf_owes hs _ _ with u q hq
      done; exact ⟨.bool, _, .bool h1 h2 h4 h5, h6, hq⟩
    · rw [wp_ite]
      refine ⟨fun _ => by done, fun h7 => ?_⟩
      read step_owes h D with u r1 ⟨-, h6⟩
      read leaf_owes hs _ _ with u q hq
      done; exact ⟨.integer, _, .integer h1 h2 h4 h5 (Decidable.not_not.1 h7), h6, hq⟩

theorem type_gets (D : Desk) (m : Nat) : ∀ {L : Env} {i : Int} {r : Reading} {o0 o : Wds} {s : List Int} (deep : Int),
    Stand L i r → Since o0 s o →
    Gets L o0 s (fun t => t.tree.words) (TypeAt D L i) (Prog.«parse.types».one.tie' m D r o deep) := by
  induction m with
  | zero => intros; done
  | succ m ih =>
    intro L i r o0 o s deep h hs
    unfold Prog.«parse.types».one.tie'
    refine owes_body ?_
    rw [wp_ite]; refine ⟨fun _ => by done, fun _ => ?_⟩
    read may_owes h D 38 with b r1 hb
    rcases hb with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
    · rw [ite_eq_left rfl]
      read ih (deep - 1) h2 hs with u ⟨r2, q⟩ ⟨t, j, h3, h4, h5⟩
      done; exact ⟨t, j, .borrow h1 h3, h4, h5⟩
    rw [ite_eq_right Bool.false_ne_true]
    read may_owes h2 D 91 with b r2 hb
    rcases hb with ⟨rfl, h3, h4⟩ | ⟨rfl, h3, h4⟩
    · rw [ite_eq_right (fun h => h rfl)]
      tidy
      refine wp_join (P := fun r => ∃ k, LengthAt D L (i + 1) k ∧ Stand L k r) ?_ (fun r3 ⟨k, h5, h6⟩ => ?_)
      · rw [h4.peek D, wp_ite]; refine ⟨fun h5 => ?_, fun h5 => ?_⟩
        · read may_owes h4 D Prog.desk.NUMBER with b r3 hb
          rcases hb with ⟨rfl, h6, h7⟩ | ⟨rfl, h6, h7⟩
          · rw [ite_eq_right (fun h => h rfl)]; tidy; exact ⟨_, .number h6, h7⟩
          · rw [ite_eq_left Bool.false_ne_true]
            read name_owes h7 D with u r4 ⟨h8, h9⟩
            rcases h9 with ⟨h9, h10⟩ | ⟨h9, h10⟩
            · exact ⟨_, .long h9, h10⟩
            · exact ⟨_, .short h8 h9, h10⟩
        · tidy; exact ⟨_, .none (Decidable.not_not.1 h5), h4⟩
      read take_owes h6 D 93 with u r4 ⟨-, h7, h8⟩
      read open_owes hs with n q hn
      read ih (deep - 1) h8 (Since.start hn.2.1) with u ⟨r5, q1⟩ ⟨t, j, h9, h10, h11⟩
      read close_owes hs hn _ _ [t.tree] h11 with u q2 hq
      done; exact ⟨.list t, j, .list h3 h5 h7 h9, h10, hq⟩
    · rw [ite_eq_left Bool.false_ne_true]
      read simple_gets h4 D hs h1 h3 with u ⟨r3, q⟩ h5
      done; exact h5

theorem Since.end {o q : Wds} {ws : List Int} (h : Since o ws q) (g : Good o) : At q.all o.used ws := by
  obtain ⟨h1, h2⟩ := h
  have h3 := g.len
  have h4 := len_nonneg ws
  refine ⟨g.2.1, by rw [h2, len_append]; omega, [], ?_⟩
  rw [h2, List.append_nil, ← h3]
  simp only [List.len, Int.toNat_natCast, List.drop_left]

/-- Without a range each step goes to one field or one value. -/
theorem range_free {q : Wds} {k x : Int} {b : Bool} {ss : List Step} (hq : Good q)
    (h : At q.all k (Place.of b x ss).tree.words) (hr : Prog.source.has_range q k = false) :
    ∃ ways : List Way, ss = ways.map Way.step := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := node_at hq h
  have h6 : ∀ t ∈ ss.map Step.tree, (Prog.tree.Words.all q).len = q.used → ∀ a b, t ≠ .node Prog.source.RANGE a b := by
    revert hr
    unfold Prog.source.has_range
    refine body_of (Q := fun y => y = false → _) ?_
    rw [ite_eq_right (by omega), h3]
    tidy
    rw [stepTrees_map] at h5
    refine scan_loop (enc := id) (P := fun t => ∀ a b, t ≠ .node Prog.source.RANGE a b) _ (k + 3)
      (by rw [List.map_id]; exact h5) (by rw [List.map_id, words_len, stepTrees_map]; omega) ?_ ?_
    · intro a t c i _ _ h7 h8
      have h9 := past_at hq h7
      rw [wp_ite]; refine ⟨fun _ => ?_, fun h10 => ?_⟩
      · tidy; intro l; cases l
      rw [h9.1, ite_eq_right (by show ¬ i + (id t).words.len ≤ i; omega)]
      tidy; refine ⟨fun a b l => h10 ?_, by trivial⟩
      subst l; exact (node_at hq h7).1
    · intro h7; tidy; intro _ t ht _; exact h7 t (List.mem_cons_of_mem _ ht)
  have h7 : ∀ t ∈ ss, ∃ w : Way, t = w.step := by
    intro t ht
    cases t with
    | field f => exact ⟨.field f, rfl⟩
    | index e => exact ⟨.index e, rfl⟩
    | range a b => exact absurd rfl (h6 _ (List.mem_map_of_mem ht) hq.len _ _)
  clear h h1 h2 h3 h4 h5 h6 hr
  induction ss with
  | nil => exact ⟨[], rfl⟩
  | cons t ss ih =>
    obtain ⟨w, rfl⟩ := h7 t List.mem_cons_self
    obtain ⟨ws, rfl⟩ := ih fun t ht => h7 t (List.mem_cons_of_mem _ ht)
    exact ⟨w :: ws, rfl⟩
