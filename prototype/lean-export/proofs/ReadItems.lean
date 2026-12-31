import Around
import ReadStatements
import GrammarOfItems
import Prog.parse.items
/-! # Every declaration is read as the grammar says -/
open Gab' Spec Source Grammar

variable {D : Desk}

theorem parameter_gets {L : Env} {i : Int} {r : Reading} (h : Stand L i r) (D : Desk) {o0 o : Wds} {s : List Int}
    (hs : Since o0 s o) : ∃ b k, LentAt D i b k ∧ Prog.«parse.types».is_lent D i = b ∧
    Gets L o0 s (fun t => t.tree.words) (TypeAt D L k) (Prog.«parse.types».parameter D r o) := by
  have h1 : Prog.«parse.types».is_lent D i = true ↔ kind D.t i = 38 ∧ kind D.t (i + 1) = Prog.desk.MUT := by
    unfold Prog.«parse.types».is_lent
    refine body_of (Q := fun x => x = true ↔ _) ?_
    rw [wp_ite]; refine ⟨fun l => ?_, fun l => ?_⟩
    · tidy; refine ⟨fun k => (nomatch k), fun k => ?_⟩
      have : kind D.t i = Prog.desk.END := by
        unfold kind Prog.«parse.read».kind; rw [ite_eq_left (.inr l)]; rfl
      rw [this] at k; exact absurd k.1 (of_decide_eq_true rfl)
    · exact ⟨fun k => of_decide_eq_true k, fun k => decide_eq_true k⟩
  unfold Prog.«parse.types».parameter
  rw [h.place]
  generalize Prog.«parse.types».is_lent D i = b at h1 ⊢
  cases b with
  | true =>
    refine ⟨true, _, .inl ⟨(h1.1 rfl).1, (h1.1 rfl).2, rfl, rfl⟩, rfl, ?_⟩
    refine owes_body ?_
    rw [ite_eq_left (c := true = true) rfl]
    read step_owes h D with u r1 ⟨-, h2⟩
    read step_owes h2 D with u r2 ⟨-, h3⟩
    rw [Int.add_assoc] at h3
    read one_gets D 9 h3 hs with u ⟨r3, q⟩ h4
    done; exact h4
  | false =>
    refine ⟨false, _, .inr ⟨fun k => (nomatch h1.2 k), rfl, rfl⟩, rfl, ?_⟩
    refine owes_body ?_
    rw [ite_eq_right (c := false = true) Bool.false_ne_true]
    read one_gets D 9 h hs with u ⟨r3, q⟩ h4
    done; exact h4

theorem parameters_get {i : Int} {r : Reading} {o0 o : Wds} {s : List Int} (h : Stand [] i r) (hs : Since o0 s o) :
    Owes (Prog.«parse.items».parameters D r o) fun (_ : Unit) y => ∃ ps M j, ParamsAt D [] i ps M j ∧ Stand M j y.1 ∧
      Since o0 (s ++ (Tree.node Prog.source.PARAMETERS 0 (ps.map Param.tree)).words) y.2 := by
  unfold Prog.«parse.items».parameters
  refine owes_body ?_
  read open_owes hs with n q hn
  refine loop_wp (fun x : Int × Reading × Wds => ∃ (ps : List Param) (M : Env) (j : Int), Stand M j x.2.1 ∧
    Since q (forest (ps.map Param.tree)) x.2.2 ∧ ∀ qs N e, ParamsAt D M j qs N e → ParamsAt D [] i (ps ++ qs) (M ++ N) e)
    ⟨[], [], i, h, Since.start hn.2.1, fun _ _ _ l => l⟩ ?_ ?_
  · intro ⟨c, r, o⟩ ⟨ps, M, j, k1, k2, k3⟩ _
    dsimp only at k1 k2 k3 ⊢
    room
    read take_owes k1 D Prog.desk.NAME with x r1 ⟨rfl, h1, h2⟩
    read take_owes h2 D 58 with u r2 ⟨-, h3, h4⟩
    rw [Int.add_assoc] at h4
    rw [h4.place]
    read open_owes k2 with n1 q1 hn1
    obtain ⟨b, k, l1, l2, l3⟩ := parameter_gets h4 D (Since.start hn1.2.1)
    rw [l2]
    read l3 with u ⟨r3, q2⟩ ⟨t, m, l4, l5, l6⟩
    refine wp_join (P := fun p : Wds => Since q (forest ((ps ++ [(⟨x, t, b⟩ : Param)]).map Param.tree)) p) ?_ (fun y l7 => ?_)
    · rw [List.map_append, forest_append, List.map_singleton, forest_one]
      cases b with
      | true =>
        rw [ite_eq_left (c := true = true) rfl]
        read close_owes k2 hn1 Prog.source.LENT_PARAMETER x [t.tree] l6 with u q3 l7
        exact l7
      | false =>
        rw [ite_eq_right (c := false = true) Bool.false_ne_true]
        read close_owes k2 hn1 Prog.source.PARAMETER x [t.tree] l6 with u q3 l7
        exact l7
    read declare_owes l5 D x b with u r4 ⟨m1, mf⟩
    comma D m1 to 41 with r5 j3 m2 m3
    tidy
    refine ⟨⟨ps ++ [(⟨x, t, b⟩ : Param)], M ++ [(x, b)], j3, m3, l7, fun qs N e l => ?_⟩, by omega⟩
    rw [List.append_assoc, List.append_assoc]
    exact k3 _ _ _ (.more h1 h3 l1 l4 m2 mf l)
  · intro ⟨c, r, o⟩ ⟨as, M, j, k1, k2, k3⟩ k4
    dsimp only at k1 k2 k3 k4 ⊢
    read take_owes k1 D 41 with u r3 ⟨-, k5, k6⟩
    read close_owes hs hn Prog.source.PARAMETERS 0 _ k2 rfl with u q3 k7
    done; refine ⟨as, M, _, ?_, k6, k7⟩
    have := k3 [] [] _ (.done k5); rwa [List.append_nil, List.append_nil] at this

theorem pass_owes {L : Env} {i : Int} {r : Reading} (h : Stand L i r) :
    Owes (Prog.«parse.collect».pass_item D.t r) fun (_ : Unit) r' => ∃ j, PassAt D 0 i j ∧ Stand L j r' := by
  unfold Prog.«parse.collect».pass_item
  refine owes_body ?_
  tidy
  refine loop_wp (fun y : Int × Reading × Int => ∃ (n : Nat) (j : Int), y.2.2 = n ∧ Stand L j y.2.1 ∧
    ∀ e, PassAt D n j e → PassAt D 0 i e) ⟨0, i, rfl, h, fun _ l => l⟩ ?_ (fun _ _ h => dec_true_false h)
  intro ⟨c, r, d⟩ ⟨n, j, k1, k2, k3⟩ _
  dsimp only at k1 k2 k3 ⊢
  subst k1
  room
  rw [k2.peek D]
  tidy
  rw [wp_ite]; refine ⟨fun l1 => ?_, fun l1 => ?_⟩
  · done; exact ⟨j, k3 _ (.over l1), k2⟩
  read step_owes k2 D with u r1 ⟨-, l2⟩
  by_cases l3 : kind D.t j = 40 ∨ kind D.t j = 91 ∨ kind D.t j = 123
  · rw [ite_eq_left l3, wp_ite]; refine ⟨fun _ => by done, fun _ => ?_⟩
    have l4 : ¬ (kind D.t j = 41 ∨ kind D.t j = 93 ∨ kind D.t j = 125) := by omega
    tidy; rw [ite_eq_right l4]; tidy
    rw [ite_eq_right (by omega)]
    exact ⟨⟨n + 1, _, by dsimp only; omega, l2, fun e l => k3 _ (.in l3 l)⟩, by omega⟩
  rw [ite_eq_right l3]; tidy
  by_cases l4 : kind D.t j = 41 ∨ kind D.t j = 93 ∨ kind D.t j = 125
  · rw [ite_eq_left l4, wp_ite]; refine ⟨fun _ => by done, fun l5 => ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    tidy; rw [wp_ite]; refine ⟨fun l6 => ?_, fun l6 => ?_⟩
    · obtain rfl : n = 0 := by omega
      done; exact ⟨_, k3 _ (.last l6.2), l2⟩
    · tidy; rw [ite_eq_right (by omega)]
      exact ⟨⟨n, _, by dsimp only; omega, l2, fun e l => k3 _ (.out l4 (fun k => l6 ⟨by omega, k.2⟩) l)⟩, by omega⟩
  · rw [ite_eq_right l4]; tidy
    rw [wp_ite]; refine ⟨fun l6 => ?_, fun l6 => ?_⟩
    · obtain rfl : n = 0 := by omega
      done; exact ⟨_, k3 _ (.semicolon l6.2), l2⟩
    · exact ⟨⟨n, _, rfl, l2, fun e l => k3 _ (.other l1 l3 l4 (fun k => l6 ⟨by omega, k.2⟩) l)⟩, by omega⟩

theorem carried_get {i : Int} {r : Reading} {o0 o : Wds} {s : List Int} (h : Stand [] i r) (hs : Since o0 s o) :
    Gets [] o0 s (fun ts => forest (ts.map Ty.tree)) (CarriedAt D i) (Prog.«parse.items».carried D r o) := by
  unfold Prog.«parse.items».carried
  refine owes_body ?_
  tidy
  refine loop_wp (fun x : Int × Reading × Wds => ∃ (es : List Ty) (j : Int), Stand [] j x.2.1 ∧
    Since o0 (s ++ forest (es.map Ty.tree)) x.2.2 ∧ ∀ bs e, CarriedAt D j bs e → CarriedAt D i (es ++ bs) e)
    ⟨[], _, h, by rw [show forest _ = [] from rfl, List.append_nil]; exact hs, fun _ _ l => l⟩ ?_ ?_
  · intro ⟨c, r, o⟩ ⟨as, j, k1, k2, k3⟩ k4
    dsimp only at k1 k2 k3 k4 ⊢
    rw [k1.peek D] at k4
    have k4 : kind D.t j ≠ 41 := of_decide_eq_true k4
    room
    rw [k1.peek1 D]
    rw [wp_ite]; refine ⟨fun _ => by done, fun k5 => ?_⟩
    read one_gets D 9 k1 k2 with u ⟨r6, q2⟩ ⟨a, j2, m5, m6, m7⟩
    comma D m6 to 41 with r8 j3 l6 l7
    tidy
    refine ⟨⟨as ++ [a], j3, l7, ?_, fun bs e l => ?_⟩, by omega⟩
    · rw [List.map_append, forest_append, List.map_singleton, forest_one, ← List.append_assoc]; exact m7
    · rw [List.append_assoc]; exact k3 _ _ (.more k4 k5 m5 l6 l)
  · intro ⟨c, r, o⟩ ⟨as, j, k1, k2, k3⟩ k4
    dsimp only at k1 k2 k3 k4 ⊢
    read take_owes k1 D 41 with u r3 ⟨-, k5, k6⟩
    done; refine ⟨as, _, ?_, k6, k2⟩
    have := k3 [] _ (.done k5); rwa [List.append_nil] at this

/-- What a call owes that reads declaration `c`. -/
def GetsDecl (D : Desk) (i c : Int) (o0 : Wds) (s : List Int) (x : Except Failure Unit × Reading × Wds) : Prop :=
  Owes x fun _ y => ∃ d L j, DeclAt D i c d ∧ Stand L j y.1 ∧ Since o0 (s ++ d.tree.words) y.2

theorem record_get {i c : Int} {r : Reading} {o0 o : Wds} {s : List Int} (h : Stand [] i r) (hs : Since o0 s o)
    (hk : D.t.sort[c]! = Prog.desk.RECORD) : GetsDecl D i c o0 s (Prog.«parse.items».record_type D r o c) := by
  unfold Prog.«parse.items».record_type
  refine owes_body ?_
  read open_owes hs with n q hn
  read take_owes h D Prog.desk.RECORD with u r1 ⟨-, h1, h2⟩
  read take_owes h2 D Prog.desk.NAME with u r2 ⟨-, h3, h4⟩
  read take_owes h4 D 123 with u r3 ⟨-, h5, h6⟩
  rw [Int.add_assoc] at h5 h6; rw [Int.add_assoc] at h6
  refine loop_wp (fun x : Int × Reading × Wds => ∃ (ms : List (Name × Ty)) (j : Int), Stand [] j x.2.1 ∧
    Since q (forest (ms.map fun m => .node Prog.source.MEMBER m.1 [m.2.tree])) x.2.2 ∧
    ∀ bs e, MembersAt D j bs e → MembersAt D (i + 3) (ms ++ bs) e) ⟨[], _, h6, Since.start hn.2.1, fun _ _ l => l⟩ ?_ ?_
  · intro ⟨_, r, o⟩ ⟨as, j, k1, k2, k3⟩ k4
    dsimp only at k1 k2 k3 k4 ⊢
    rw [k1.peek D] at k4 ⊢
    have k4 : kind D.t j ≠ 125 := of_decide_eq_true k4
    room
    tidy
    rw [wp_ite]; refine ⟨fun k5 => ?_, fun k5 => ?_⟩
    · read pass_owes k1 with u r4 ⟨j2, l1, l2⟩
      exact ⟨⟨as, j2, l2, k2, fun bs e l => k3 _ _ (.invariant k5 l1 l)⟩, by omega⟩
    read may_owes k1 D Prog.desk.PUB with b r4 hb
    obtain ⟨k, l1, l2⟩ := May.is hb
    read take_owes l2 D Prog.desk.NAME with x r5 ⟨rfl, l3, l4⟩
    read take_owes l4 D 58 with u r6 ⟨-, l5, l6⟩
    rw [Int.add_assoc] at l6
    read open_owes k2 with n1 q1 hn1
    read one_gets D 9 l6 (Since.start hn1.2.1) with u ⟨r7, q2⟩ ⟨t, j2, m1, m2, m3⟩
    read close_owes k2 hn1 Prog.source.MEMBER x [t.tree] m3 with u q3 m4
    read take_owes m2 D 59 with u r8 ⟨-, m5, m6⟩
    refine ⟨⟨as ++ [(x, t)], _, m6, ?_, fun bs e l => ?_⟩, by omega⟩
    · rw [List.map_append, forest_append, List.map_singleton, forest_one]; exact m4
    · rw [List.append_assoc]; exact k3 _ _ (.member k4 k5 l1 l3 l5 m1 m5 l)
  · intro ⟨_, r, o⟩ ⟨as, j, k1, k2, k3⟩ k4
    dsimp only at k1 k2 k3 k4 ⊢
    rw [k1.peek D] at k4
    have k4 : kind D.t j = 125 := Decidable.not_not.1 (of_decide_eq_false k4)
    read close_owes hs hn Prog.source.RECORD c _ k2 rfl with u q3 k7
    done; refine ⟨.record c as, [], _, .record (j := j) hk h1 h3 h5 ?_, k1, k7⟩
    have := k3 [] _ (.done k4); rwa [List.append_nil] at this

theorem union_get {i c : Int} {r : Reading} {o0 o : Wds} {s : List Int} (h : Stand [] i r) (hs : Since o0 s o)
    (hk : D.t.sort[c]! = Prog.desk.UNION) : GetsDecl D i c o0 s (Prog.«parse.items».union_type D r o c) := by
  unfold Prog.«parse.items».union_type
  refine owes_body ?_
  read open_owes hs with n q hn
  read take_owes h D Prog.desk.UNION with u r1 ⟨-, h1, h2⟩
  read take_owes h2 D Prog.desk.NAME with u r2 ⟨-, h3, h4⟩
  read take_owes h4 D 123 with u r3 ⟨-, h5, h6⟩
  rw [Int.add_assoc] at h5 h6; rw [Int.add_assoc] at h6
  refine loop_wp (fun x : Int × Reading × Wds => ∃ (ms : List (Name × List Ty)) (j : Int), Stand [] j x.2.1 ∧
    Since q (forest (ms.map fun m => .node Prog.source.CASE_OF m.1 (m.2.map Ty.tree))) x.2.2 ∧
    ∀ bs e, CasesAt D j bs e → CasesAt D (i + 3) (ms ++ bs) e) ⟨[], _, h6, Since.start hn.2.1, fun _ _ l => l⟩ ?_ ?_
  · intro ⟨_, r, o⟩ ⟨as, j, k1, k2, k3⟩ _
    dsimp only at k1 k2 k3 ⊢
    room
    read take_owes k1 D Prog.desk.NAME with x r5 ⟨rfl, l3, l4⟩
    read open_owes k2 with n1 q1 hn1
    read may_owes l4 D 40 with b r4 hb
    refine wp_join (P := fun y : Reading × Wds => ∃ (ts : List Ty) (k : Int), Stand [] k y.1 ∧
      Since q1 (forest (ts.map Ty.tree)) y.2 ∧ ∀ bs e, kind D.t k = 59 → CasesAt D (k + 1) bs e → CasesAt D x ((x, ts) :: bs) e)
      ?_ (fun y ⟨ts, k, m1, m2, m3⟩ => ?_)
    · rcases hb with ⟨rfl, l5, l6⟩ | ⟨rfl, l5, l6⟩
      · rw [ite_eq_left rfl]
        rw [Int.add_assoc] at l6
        read carried_get l6 (Since.start hn1.2.1) with u ⟨r6, q2⟩ ⟨ts, k, m1, m2, m3⟩
        exact ⟨ts, k, m2, m3, fun bs e c1 c2 => .carries l3 l5 m1 c1 c2⟩
      · rw [ite_eq_right Bool.false_ne_true]; tidy
        exact ⟨[], _, l6, Since.start hn1.2.1, fun bs e c1 c2 => .bare l3 c1 (by rwa [Int.add_assoc] at c2)⟩
    obtain ⟨r6, q2⟩ := y
    dsimp only at m1 m2 ⊢
    read close_owes k2 hn1 Prog.source.CASE_OF x _ m2 rfl with u q3 m4
    read take_owes m1 D 59 with u r8 ⟨-, m5, m6⟩
    refine ⟨⟨as ++ [(x, ts)], _, m6, ?_, fun bs e l => ?_⟩, by omega⟩
    · rw [List.map_append, forest_append, List.map_singleton, forest_one]; exact m4
    · rw [List.append_assoc]; exact k3 _ _ (m3 _ _ m5 l)
  · intro ⟨_, r, o⟩ ⟨as, j, k1, k2, k3⟩ k4
    dsimp only at k1 k2 k3 k4 ⊢
    rw [k1.peek D] at k4
    have k4 : kind D.t j = 125 := Decidable.not_not.1 (of_decide_eq_false k4)
    read close_owes hs hn Prog.source.UNION c _ k2 rfl with u q3 k7
    done; refine ⟨.union c as, [], _, .union (j := j) hk h1 h3 h5 ?_, k1, k7⟩
    have := k3 [] _ (.done k4); rwa [List.append_nil] at this

theorem constant_get {i c : Int} {r : Reading} {o0 o : Wds} {s : List Int} (h : Stand [] i r) (hs : Since o0 s o)
    (hk : D.t.sort[c]! = Prog.desk.CONST) : GetsDecl D i c o0 s (Prog.«parse.items».constant D r o c) := by
  unfold Prog.«parse.items».constant
  hide deep := Prog.desk.DEEPEST
  refine owes_body ?_
  read open_owes hs with n q hn
  read take_owes h D Prog.desk.CONST with u r1 ⟨-, h1, h2⟩
  read take_owes h2 D Prog.desk.NAME with u r2 ⟨-, h3, h4⟩
  read take_owes h4 D 58 with u r3 ⟨-, h5, h6⟩
  rw [Int.add_assoc] at h5 h6; rw [Int.add_assoc] at h6
  read one_gets D 9 h6 (Since.start hn.2.1) with u ⟨r7, q2⟩ ⟨t, j2, m1, m2, m3⟩
  read take_owes m2 D 61 with u r8 ⟨-, m5, m6⟩
  read expression_gets D _ m6 m3 with u ⟨r7, q3⟩ ⟨a, j3, k1, k2, k3⟩
  read take_owes k2 D 59 with u r9 ⟨-, k6, k7⟩
  read close_owes hs hn Prog.source.CONSTANT c [t.tree, a.tree] k3 with u q5 k8
  done; exact ⟨.constant c t a, [], _, .constant hk h1 h3 h5 m1 m5 k1 k6, k7, k8⟩

/-- The type behind the token `t`, or the leaf `row` where there is none. -/
theorem behind_ok {L : Env} {t i : Int} {b : Bool} {r : Reading}
    (hb : (b = true ∧ kind D.t i = t ∧ Stand L (i + 1) r) ∨ (b = false ∧ kind D.t i ≠ t ∧ Stand L i r)) {q o : Wds} {s : List Int}
    (hs : Since q s o) (row : Int) :
    (b = true ∧ Gets L q s (fun x => x.tree.words) (fun x j => BehindAt D L t i (some x) j) (Prog.«parse.types».one D r o 9)) ∨
    (b = false ∧ BehindAt D L t i none i ∧ Stand L i r) := by
  rcases hb with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
  · refine .inl ⟨rfl, fun v hv => ?_⟩
    obtain ⟨a, j, h3, h4, h5⟩ := one_gets D 9 h2 hs v hv
    exact ⟨a, j, .inl ⟨h1, a, rfl, h3⟩, h4, h5⟩
  · exact .inr ⟨rfl, .inr ⟨h1, rfl, rfl⟩, h2⟩

theorem backOf_snoc (k : Int) (b : Bool) : ∀ M : Env, backOf (M ++ [(k, b)]) = backOf M + (if b then 2 ^ M.length else 0)
  | [] => by cases b <;> rfl
  | (_, c) :: M => by
    show (if c then 1 else 0) + 2 * backOf (M ++ [(k, b)]) = (if c then 1 else 0) + 2 * backOf M + _
    rw [backOf_snoc k b M, List.length_cons, Int.pow_succ]
    cases b with
    | true => rw [ite_eq_left rfl, ite_eq_left rfl]; omega
    | false => rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]; omega

theorem is_head_eq {M : Env} {i : Int} {r : Reading} (h : Stand M i r) (D : Desk) (c : Int) (b : Bool) :
    Prog.«parse.items».is_head D r c b = true → Seen D c M b := by
  have hl := env_len h
  unfold Prog.«parse.items».is_head
  refine body_of (Q := fun y => y = true → Seen D c M b) ?_
  rw [wp_ite]; refine ⟨fun _ h => (nomatch h), fun h1 => ?_⟩
  dsimp only
  let I := fun (k : Int) (y : Int × Int × Int) => y.1 = backOf (M.take k.toNat) ∧ y.2.1 = 2 ^ k.toNat ∧
    ∀ N : Env, InputsOf D y.2.2 N → InputsOf D D.t.inputs[c]! (M.take k.toNat ++ N)
  have hs := h.some
  refine next_of (I (max 0 r.locals)) (eachFlow_wp I ⟨rfl, rfl, fun _ h => h⟩ ?_ fun _ h => h) ?_
  · intro k ⟨back, bit, input⟩ k0 k1 ⟨g1, g2, g3⟩
    dsimp only at g1 g2 g3 ⊢
    rw [wp_ite]; refine ⟨fun _ h => (nomatch h), fun g4 => ?_⟩
    have g4 := Classical.not_not.mp g4
    have hn : k.toNat < M.length := by omega
    have g5 := env_at h (n := k.toNat) hn
    rw [show ((k.toNat : Nat) : Int) = k by omega] at g5
    have g6 : M.take (k + 1).toNat = M.take k.toNat ++ [(r.local[k]!, r.lent[k]!)] := by
      rw [show (k + 1).toNat = k.toNat + 1 by omega, List.take_succ_eq_append_getElem hn, g5]
    refine ⟨?_, ?_, fun N hN => ?_⟩
    · rw [g6, backOf_snoc, List.length_take, Nat.min_eq_left (by omega), ← g1, ← g2]
      show (if r.lent[k]! = true then back + bit else back) = _
      split <;> omega
    · show bit * 2 = _
      rw [show (k + 1).toNat = k.toNat + 1 by omega, Int.pow_succ, g2]
    · rw [g6, List.append_assoc]
      exact g3 _ ⟨g4, hN⟩
  · intro ⟨back, bit, input⟩ ⟨g1, g2, g3⟩ g4
    dsimp only at g1 g3
    have g4 : back = D.t.back[c]! := of_decide_eq_true g4
    rw [show M.take (max 0 r.locals).toNat = M from List.take_of_length_le (by omega)] at g1 g3
    refine ⟨by omega, Classical.not_not.mp (not_or.mp h1).2, ?_, g4 ▸ g1⟩
    have := g3 [] trivial
    rwa [List.append_nil] at this

theorem function_get {i c : Int} {r : Reading} {o0 o : Wds} {s : List Int} (h : Stand [] i r) (hs : Since o0 s o)
    (hk : D.t.sort[c]! = Prog.desk.FN) : GetsDecl D i c o0 s (Prog.«parse.items».function D r o c) := by
  unfold Prog.«parse.items».function
  generalize Prog.desk.DEEPEST = deep
  refine owes_body ?_
  read open_owes hs with n q hn
  read take_owes h D Prog.desk.FN with u r1 ⟨-, h1, h2⟩
  read take_owes h2 D Prog.desk.NAME with u r2 ⟨-, h3, h4⟩
  read take_owes h4 D 40 with u r3 ⟨-, h5, h6⟩
  rw [Int.add_assoc] at h5 h6; rw [Int.add_assoc] at h6
  read parameters_get h6 (Since.start hn.2.1) with u ⟨r4, q1⟩ ⟨ps, M, k, h7, h8, h9⟩
  read may_owes h8 D _ with b r5 hb
  refine wp_join (P := fun y : Reading × Wds => ∃ (g : Option Ty) (j : Int), BehindAt D M (code ['-', '>']) k g j ∧
    Stand M j y.1 ∧ Since q (forest [.node Prog.source.PARAMETERS 0 (ps.map Param.tree), (g.getD .unit).tree]) y.2) ?_
    (fun y ⟨g, k1, l1, l2, l3⟩ => ?_)
  · rcases behind_ok hb h9 0 with ⟨rfl, l1⟩ | ⟨rfl, l1, l2⟩
    · rw [ite_eq_left rfl]
      read l1 with u ⟨r6, q2⟩ ⟨t, j, l2, l3, l4⟩
      exact ⟨some t, j, l2, l3, l4.1, by rw [l4.2]; parts; rfl⟩
    · rw [ite_eq_right Bool.false_ne_true]
      read leaf_owes h9 _ _ with u q2 l3
      exact ⟨none, k, l1, l2, l3.1, by rw [l3.2]; parts; rfl⟩
  obtain ⟨r6, q2⟩ := y
  dsimp only at l2 l3 ⊢
  read may_owes l2 D Prog.desk.ELSE with b r7 hb
  refine wp_join (P := fun y : Reading × Wds => ∃ (e : Option Ty) (j : Int), (b = e.isSome ∧ BehindAt D M Prog.desk.ELSE k1 e j) ∧
    Stand M j y.1 ∧ Since q (forest [.node Prog.source.PARAMETERS 0 (ps.map Param.tree), (g.getD .unit).tree,
      orNothing (e.map Ty.tree)]) y.2) ?_ (fun y ⟨e, k2, ⟨m0, m1⟩, m2, m3⟩ => ?_)
  · rcases behind_ok hb l3 0 with ⟨rfl, l4⟩ | ⟨rfl, l4, l5⟩
    · rw [ite_eq_left rfl]
      read l4 with u ⟨r6, q3⟩ ⟨t, j, l5, l6, l7⟩
      exact ⟨some t, j, ⟨rfl, l5⟩, l6, l7.1, by rw [l7.2]; parts; rfl⟩
    · rw [ite_eq_right Bool.false_ne_true]
      read leaf_owes l3 _ _ with u q3 l6
      exact ⟨none, k1, ⟨rfl, l4⟩, l5, l6.1, by rw [l6.2]; parts; rfl⟩
  obtain ⟨r8, q3⟩ := y
  dsimp only at m2 m3 ⊢
  rw [wp_ite]; refine ⟨fun _ => by done, fun mh => ?_⟩
  have mh := m0 ▸ is_head_eq m2 D c b (Classical.not_not.mp mh)
  read measure_owes m2 D m3 _ with b ⟨r9, q4⟩ ⟨x, k3, m4, m5, m6, rfl⟩
  refine wp_join (P := fun y : Wds => Since q (forest [.node Prog.source.PARAMETERS 0 (ps.map Param.tree),
    (g.getD .unit).tree, orNothing (e.map Ty.tree), orNothing (x.map Expr.tree)]) y) ?_ (fun y m7 => ?_)
  · cases x with
    | some x =>
      rw [ite_eq_right (fun k => k rfl)]; tidy
      exact ⟨m6.1, by rw [m6.2, show (Option.map Expr.tree (some x)).toList = [x.tree] from rfl]; parts; rfl⟩
    | none =>
      rw [ite_eq_left (show ¬ ((none : Option Expr).isSome = true) from Bool.false_ne_true)]
      rw [show forest ((none : Option Expr).map Expr.tree).toList = [] from rfl, List.append_nil] at m6
      read leaf_owes m6 _ _ with u q5 l6
      exact ⟨l6.1, by rw [l6.2]; parts; rfl⟩
  read block_gets D _ m5 m7 with u ⟨r10, q6⟩ ⟨b, j, m8, m9, p1⟩
  read close_owes hs hn Prog.source.FUNCTION c [.node Prog.source.PARAMETERS 0 (ps.map Param.tree),
    (g.getD .unit).tree, orNothing (e.map Ty.tree), orNothing (x.map Expr.tree), b.tree] p1 with u q7 p2
  done; exact ⟨.function ⟨c, ps, g.getD .unit, e, x, b⟩, M, j, .function hk (.of h1 h3 h5 h7 l1 m1 mh m4 m8), m9, p2⟩

/-- The variables have the size of their arrays. -/
def Room (r : Reading) : Prop := r.local.len = Prog.desk.LOCALS ∧ r.lent.len = Prog.desk.LOCALS

/-- **A declaration is read as the grammar says.** -/
theorem item_gets (D : Desk) {c : Int} {r : Reading} {o0 o : Wds} {s : List Int} (h : Room r)
    (hb : 0 ≤ D.t.begins[c]!) (hs : Since o0 s o) : GetsDecl D D.t.begins[c]! c o0 s (Prog.«parse.items».one D r o c) := by
  unfold Prog.«parse.items».one
  obtain ⟨F, hF, lF⟩ : ∃ f, f = Prog.«parse.items».function ∧ ∀ {r}, Stand [] D.t.begins[c]! r →
      D.t.sort[c]! = Prog.desk.FN → GetsDecl D D.t.begins[c]! c o0 s (f D r o c) := ⟨_, rfl, fun h k => function_get h hs k⟩
  rw [← hF]
  obtain ⟨G, hG, lG⟩ : ∃ f, f = Prog.«parse.items».record_type ∧ ∀ {r}, Stand [] D.t.begins[c]! r →
      D.t.sort[c]! = Prog.desk.RECORD → GetsDecl D D.t.begins[c]! c o0 s (f D r o c) := ⟨_, rfl, fun h k => record_get h hs k⟩
  rw [← hG]
  obtain ⟨H, hH, lH⟩ : ∃ f, f = Prog.«parse.items».union_type ∧ ∀ {r}, Stand [] D.t.begins[c]! r →
      D.t.sort[c]! = Prog.desk.UNION → GetsDecl D D.t.begins[c]! c o0 s (f D r o c) := ⟨_, rfl, fun h k => union_get h hs k⟩
  rw [← hH]
  obtain ⟨K, hK, lK⟩ : ∃ f, f = Prog.«parse.items».constant ∧ ∀ {r}, Stand [] D.t.begins[c]! r →
      D.t.sort[c]! = Prog.desk.CONST → GetsDecl D D.t.begins[c]! c o0 s (f D r o c) := ⟨_, rfl, fun h k => constant_get h hs k⟩
  rw [← hK]
  clear hF hG hH hK
  refine owes_body ?_
  have h1 : Owes (Prog.«parse.read».go r D.t.begins[c]!) fun (_ : Unit) r' =>
      Room r' ∧ r'.at = D.t.begins[c]! := by
    unfold Prog.«parse.read».go
    refine owes_body ?_
    room
    done; exact ⟨h, rfl⟩
  read h1 with u r1 ⟨h2, h4⟩
  have h3 : Stand [] D.t.begins[c]! { r1 with locals := 0 } :=
    ⟨h4, hb, Int.le_refl _, h2.1 ▸ len_nonneg _, h2.1, h2.2, rfl⟩
  rw [wp_ite]; refine ⟨fun k1 => ?_, fun k1 => ?_⟩
  · read lF h3 k1 with u ⟨r2, q⟩ h4
    done; exact h4
  rw [wp_ite]; refine ⟨fun k2 => ?_, fun k2 => ?_⟩
  · read lG h3 k2 with u ⟨r2, q⟩ h4
    done; exact h4
  rw [wp_ite]; refine ⟨fun k3 => ?_, fun k3 => ?_⟩
  · read lH h3 k3 with u ⟨r2, q⟩ h4
    done; exact h4
  rw [wp_ite]; refine ⟨fun _ => by done, fun k4 => ?_⟩
  read lK h3 (Decidable.not_not.1 k4) with u ⟨r2, q⟩ h4
  done; exact h4

#print axioms item_gets
