import ReadSmall
import Apart
/-! # What is owed for reading statements as the grammar says; and calls that fail or write -/
open Gab' Spec Source Grammar

abbrev Finisher := Desk → Reading → Wds → Int → Int → Int → Except Failure Unit × Reading × Wds
abbrev lineWords (ss : List Stmt) : List Int := forest (ss.map Stmt.tree)

section
variable (D : Desk)

def AssignmentOwes (f : Reader) : Prop :=
  ∀ ⦃L : Env⦄ ⦃i : Int⦄ ⦃r : Reading⦄ ⦃o0 o : Wds⦄ ⦃s : List Int⦄ (deep : Int), Stand L i r → Since o0 s o → Open (kind D.t i) → NoEffect D L i →
    GetsMore L o0 s lineWords (LineAt D L i) (f D r o deep)

def ForOwes (f : Reader) : Prop :=
  ∀ ⦃L : Env⦄ ⦃i : Int⦄ ⦃r : Reading⦄ ⦃o0 o : Wds⦄ ⦃s : List Int⦄ (deep : Int), Stand L i r → Since o0 s o → kind D.t i = Prog.desk.FOR →
    GetsMore L o0 s lineWords (LineAt D L i) (f D r o deep)

def WhileOwes (f : Reader) : Prop :=
  ∀ ⦃L : Env⦄ ⦃i : Int⦄ ⦃r : Reading⦄ ⦃o0 o : Wds⦄ ⦃s : List Int⦄ (deep : Int), Stand L i r → Since o0 s o → kind D.t i = Prog.desk.WHILE →
    GetsMore L o0 s lineWords (LineAt D L i) (f D r o deep)

def ChoiceOwes (f : Reader) : Prop :=
  ∀ ⦃L : Env⦄ ⦃i : Int⦄ ⦃r : Reading⦄ ⦃o0 o : Wds⦄ ⦃s : List Int⦄ (deep : Int), Stand L i r → Since o0 s o →
    Gets L o0 s (fun x => x.tree.words) (IfAt D L i) (f D r o deep)

/-- The rest of a node that was opened, where what gets the value is written already. -/
def FinishOwes (f : Finisher) : Prop :=
  ∀ ⦃L : Env⦄ ⦃i : Int⦄ ⦃r : Reading⦄ ⦃o0 o q p : Wds⦄ ⦃s : List Int⦄ ⦃n : Int⦄ (deep : Int) (g : Item) (t : Target),
    Stand L i r → Since o0 s o → Opened o n q → Since q t.tree.words p → Effect D L i g →
    Gets L o0 s (fun x : List Arg × Handler => (Stmt.effect t g x.1 x.2).tree.words)
      (fun x j => ∃ k, CallAt D L i g x.1 k ∧ HandlerAt D L g k x.2 j ∧ Separate D.t t x.1) (f D r p n g deep)

def VariableOwes (f : Reader) : Prop :=
  ∀ ⦃L : Env⦄ ⦃i : Int⦄ ⦃r : Reading⦄ ⦃o0 o : Wds⦄ ⦃s : List Int⦄ (deep : Int), Stand L i r → Since o0 s o → kind D.t i = Prog.desk.LET →
    GetsMore L o0 s lineWords (LineAt D L i) (f D r o deep)

def StatementOwes (f : Reader) : Prop :=
  ∀ ⦃L : Env⦄ ⦃i : Int⦄ ⦃r : Reading⦄ ⦃o0 o : Wds⦄ ⦃s : List Int⦄ (deep : Int), Stand L i r → Since o0 s o →
    GetsMore L o0 s lineWords (LineAt D L i) (f D r o deep)

def InsideOwes (f : Reader) : Prop :=
  ∀ ⦃L : Env⦄ ⦃i : Int⦄ ⦃r : Reading⦄ ⦃o0 o : Wds⦄ ⦃s : List Int⦄ (deep : Int), Stand L i r → Since o0 s o →
    Gets L o0 s lineWords (InsideAt D L i) (f D r o deep)

def BlockOwes (f : Reader) : Prop :=
  ∀ ⦃L : Env⦄ ⦃i : Int⦄ ⦃r : Reading⦄ ⦃o0 o : Wds⦄ ⦃s : List Int⦄ (deep : Int), Stand L i r → Since o0 s o →
    Gets L o0 s (fun b => b.tree.words) (BlockAt D L i) (f D r o deep)

def HandlerOwes (f : ReaderOf) : Prop :=
  ∀ ⦃L : Env⦄ ⦃i : Int⦄ ⦃r : Reading⦄ ⦃o0 o : Wds⦄ ⦃s : List Int⦄ (deep g : Int), Stand L i r → Since o0 s o →
    Gets L o0 s (fun h => h.tree.words) (HandlerAt D L g i) (f D r o g deep)

/-- What the ten functions owe that call each other. -/
structure LinesReadOwe (F : Reader × Reader × Reader × Reader × Finisher × Reader × Reader × Reader × Reader × ReaderOf) :
    Prop where
  assignment : AssignmentOwes D F.1
  for_loop : ForOwes D F.2.1
  while_loop : WhileOwes D F.2.2.1
  choice : ChoiceOwes D F.2.2.2.1
  finish : FinishOwes D F.2.2.2.2.1
  variable_ : VariableOwes D F.2.2.2.2.2.1
  statement : StatementOwes D F.2.2.2.2.2.2.1
  inside : InsideOwes D F.2.2.2.2.2.2.2.1
  block : BlockOwes D F.2.2.2.2.2.2.2.2.1
  handler : HandlerOwes D F.2.2.2.2.2.2.2.2.2
end

abbrev linesTie := Prog.«parse.statements».assignment.tie'

macro "enter_lines " m:ident ih:ident : tactic => `(tactic|
  (unfold linesTie at $ih:ident ⊢
   conv in Prog.«parse.statements».assignment.tie' ($m + 1) => whnf
   generalize Prog.«parse.statements».assignment.tie' $m = F at $ih:ident ⊢
   obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := F))

/-- What the program says of a block whether it ends. -/
theorem ends_says {q : Wds} {b : Block} {k : Int} (hq : Good q) (h : At q.all k b.tree.words) (d : Int) :
    ∀ c, Prog.source.ends q k d = .ok c → c = b.ends := (ends_gives _ q hq).2 b k d h

variable {D : Desk} {m : Nat}

theorem finish_step (ih : LinesReadOwe D (linesTie m)) : FinishOwes D (linesTie (m + 1)).2.2.2.2.1 := by
  enter_lines m ih
  have hh := ih.handler
  dsimp only at hh ⊢
  intro L i r o0 o q p s n deep g t h hs hn ht ⟨⟨k, h1⟩, _⟩
  refine owes_body ?_
  room
  read call_gets D (deep - 1) g k h ht h1 with u ⟨r1, q1⟩ ⟨as, j, h2, h3, h4⟩
  room
  rename_i hc
  have h9 := opened_apart hs.1 hn h4 (by rw [forest_cons, forest_one]) (Classical.not_not.mp hc)
  read hh (deep - 1) g h3 h4 with u ⟨r2, q2⟩ ⟨x, e, h5, h6, h7⟩
  read close_owes hs hn Prog.source.DO 0 [t.tree, callTree g as, x.tree] h7 with u q3 h8
  done; exact ⟨(as, x), e, ⟨j, h2, h5, h9⟩, h6, h8⟩

theorem block_reads (ih : LinesReadOwe D (linesTie m)) : BlockOwes D (linesTie (m + 1)).2.2.2.2.2.2.2.2.1 := by
  enter_lines m ih
  have hi := ih.inside
  dsimp only at hi ⊢
  intro L i r o0 o s deep h hs
  refine owes_body ?_
  room
  read open_owes hs with n q hn
  read hi (deep - 1) h (Since.start hn.2.1) with u ⟨r1, q1⟩ ⟨ss, j, h1, h2, h3⟩
  read close_owes hs hn Prog.source.BLOCK 0 _ h3 rfl with u q2 h4
  done; refine ⟨.of ss, j, .of h1, h2, ?_⟩
  unfold Block.tree; rw [stmtTrees_map]; exact h4

theorem inside_step (ih : LinesReadOwe D (linesTie m)) : InsideOwes D (linesTie (m + 1)).2.2.2.2.2.2.2.1 := by
  enter_lines m ih
  have hl := ih.statement
  dsimp only at hl ⊢
  intro L i r o0 o s deep h hs
  refine owes_body ?_
  room
  read take_owes h D 123 with u r1 ⟨-, h1, h2⟩
  have h0 := env_len h2
  generalize r1.locals = there at h0 ⊢
  refine loop_wp (fun x : Int × Reading × Wds => ∃ (ss : List Stmt) (M : Env) (j : Int), Stand (L ++ M) j x.2.1 ∧
    Since o0 (s ++ lineWords ss) x.2.2 ∧ ∀ bs e, LinesAt D (L ++ M) j bs e → LinesAt D L (i + 1) (ss ++ bs) e)
    ⟨[], [], _, h2.nil, by rw [show lineWords [] = [] from rfl, List.append_nil]; exact hs, fun _ _ l => by
      rwa [List.append_nil] at l⟩ ?_ ?_
  · intro ⟨c, r, o⟩ ⟨as, M, j, k1, k2, k3⟩ k4
    dsimp only at k1 k2 k3 k4 ⊢
    rw [k1.peek D] at k4
    have k4 : kind D.t j ≠ 125 := of_decide_eq_true k4
    room
    read hl (deep - 1) k1 k2 with u ⟨r6, q2⟩ ⟨a, M', j2, m5, m6, m7⟩
    refine ⟨⟨as ++ a, M ++ M', j2, by rw [← List.append_assoc]; exact m6, ?_, fun bs e l => ?_⟩, by omega⟩
    · unfold lineWords; rw [List.map_append, forest_append, ← List.append_assoc]; exact m7
    · rw [← List.append_assoc] at l
      rw [List.append_assoc]; exact k3 _ _ (.more k4 m5 l)
  · intro ⟨c, r, o⟩ ⟨as, M, j, k1, k2, k3⟩ k4
    dsimp only at k1 k2 k3 k4 ⊢
    read take_owes k1 D 125 with u r3 ⟨-, k5, k6⟩
    done; refine ⟨as, _, .of h1 ?_, env_back k6 h0, k2⟩
    have := k3 [] _ (.done k5); rwa [List.append_nil] at this

theorem handler_reads (ih : LinesReadOwe D (linesTie m)) : HandlerOwes D (linesTie (m + 1)).2.2.2.2.2.2.2.2.2 := by
  enter_lines m ih
  have hl := ih.statement
  have hb := ih.block
  dsimp only at hl hb ⊢
  intro L i r o0 o s deep g h hs
  have h0 := env_len h
  refine owes_body ?_
  room
  rw [wp_ite]; refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · read leaf_owes hs _ _ with u q h2
    read take_owes h D 59 with u r1 ⟨-, h3, h4⟩
    done; exact ⟨.none, _, .none (Bool.eq_false_iff.2 h1) h3, h4, h2⟩
  have h1 := Decidable.not_not.1 h1
  read may_owes h D 63 with b r1 hb'
  rcases hb' with ⟨rfl, h3, h4⟩ | ⟨rfl, h3, h4⟩
  · rw [ite_eq_left rfl]
    read leaf_owes hs _ _ with u q h2
    read take_owes h4 D 59 with u r1 ⟨-, h5, h6⟩
    rw [Int.add_assoc] at h6
    done; exact ⟨.pass, _, .pass h1 h3 h5, h6, h2⟩
  rw [ite_eq_right Bool.false_ne_true]
  read take_owes h4 D Prog.desk.ELSE with u r2 ⟨-, h5, h6⟩
  have h0 := env_len h6
  generalize r2.locals = there at h0 ⊢
  read open_owes hs with n q hn
  rw [h6.peek D, h6.place]
  refine wp_join (P := fun y : Reading × Wds => ∃ (x : Option Name) (k : Int), (CatchAt D (i + 1) x k ∧ Fresh D L x) ∧
    Stand (L ++ news x) k y.1 ∧ Since q (Source.binder x).words y.2) ?_ (fun y ⟨x, k, ⟨l1, lf⟩, l2, l3⟩ => ?_)
  · rw [wp_ite]; refine ⟨fun l => ?_, fun l => ?_⟩
    · read binder_gets h6 D (Since.start hn.2.1) with u ⟨r3, q1⟩ ⟨x, l1, l2, l3⟩
      read known_owes l2 D l1 with u r4 ⟨l4, lf⟩
      rcases l1 with ⟨l1, -⟩ | ⟨-, rfl⟩
      · rw [l1] at l; exact absurd l (of_decide_eq_true rfl)
      · exact ⟨_, _, ⟨.inl ⟨l, rfl, rfl⟩, lf⟩, l4, l3⟩
    · read leaf_owes (Since.start hn.2.1) _ _ with u q1 l3
      exact ⟨none, _, ⟨.inr ⟨l, rfl, rfl⟩, fun _ h => nomatch h⟩, h6.nil, l3⟩
  obtain ⟨r3, q3⟩ := y
  dsimp only at l2 l3 ⊢
  rw [l2.peek D]
  tidy
  refine wp_join (P := fun y : Reading × Wds => ∃ (b : Block) (M : Env) (j : Int), BodyAt D (L ++ news x) k b j ∧
    Stand (L ++ M) j y.1 ∧ Since q3 b.tree.words y.2) ?_ (fun y ⟨b, M, j, m1, m2, m3⟩ => ?_)
  · rw [wp_ite]; refine ⟨fun l => ?_, fun l => ?_⟩
    · read hb (deep - 1) l2 (Since.start l3.1) with u ⟨r4, q4⟩ ⟨b, j, l4, l5, l6⟩
      exact ⟨b, news x, j, .block l l4, l5, l6⟩
    · read open_owes (Since.start l3.1) with n1 q1 hn1
      read hl (deep - 1) l2 (Since.start hn1.2.1) with u ⟨r4, q4⟩ ⟨ss, M, j, l4, l5, l6⟩
      read close_owes (Since.start l3.1) hn1 Prog.source.BLOCK 0 _ l6 rfl with u q5 l7
      refine ⟨.of ss, news x ++ M, j, .one l l4, by rw [← List.append_assoc]; exact l5, ?_⟩
      unfold Block.tree; rw [stmtTrees_map]; exact l7
  obtain ⟨r4, q4⟩ := y
  dsimp only at m2 m3 ⊢
  have m4 := ends_says m3.1 (m3.end l3.1) Prog.tree.DEEPEST
  generalize Prog.source.ends q4 q3.used Prog.tree.DEEPEST = c at m4 ⊢
  rw [wp_must]
  refine ⟨fun _ _ => by done, fun c' hc => ?_⟩
  obtain rfl := m4 c' hc
  rw [wp_ite]; refine ⟨fun _ => by done, fun m5 => ?_⟩
  read close_owes hs hn Prog.source.ELSE 0 [Source.binder x, b.tree] (l3.trans m3) with u q5 m6
  done; exact ⟨.other x b, j, .other h1 h3 h5 l1 m1 (Decidable.not_not.1 m5) lf, env_back m2 h0, m6⟩
