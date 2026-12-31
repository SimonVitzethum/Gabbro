import ReadTypes
/-! # What is owed for reading expressions, places and calls as the grammar says; and calls -/
open Gab' Spec Source Grammar

abbrev Reader := Desk → Reading → Wds → Int → Except Failure Unit × Reading × Wds
abbrev ReaderOf := Desk → Reading → Wds → Int → Int → Except Failure Unit × Reading × Wds

abbrev listWords (es : List Expr) : List Int := forest (es.map Expr.tree)

section
variable (D : Desk)

def ArgumentOwes (f : Reader) : Prop :=
  ∀ ⦃L : Env⦄ ⦃i : Int⦄ ⦃r : Reading⦄ ⦃o0 o : Wds⦄ ⦃s : List Int⦄ (deep : Int), Stand L i r → Since o0 s o →
    Gets L o0 s (fun e => e.tree.words) (ValueAt D L i) (f D r o deep)

def ChangedOwes (f : Reader) : Prop :=
  ∀ ⦃L : Env⦄ ⦃i : Int⦄ ⦃r : Reading⦄ ⦃o0 o : Wds⦄ ⦃s : List Int⦄ (deep : Int), Stand L i r → Since o0 s o →
    Gets L o0 s (fun p => p.tree.words) (ChangedAt D L i) (f D r o deep)

def CallOwes (f : ReaderOf) : Prop :=
  ∀ ⦃L : Env⦄ ⦃i : Int⦄ ⦃r : Reading⦄ ⦃o0 o : Wds⦄ ⦃s : List Int⦄ (deep g k : Int), Stand L i r → Since o0 s o → Called D L i g k →
    Gets L o0 s (fun as => (callTree g as).words) (CallAt D L i g) (f D r o g deep)

def MadeOwes (f : ReaderOf) : Prop :=
  ∀ ⦃L : Env⦄ ⦃i : Int⦄ ⦃r : Reading⦄ ⦃o0 o : Wds⦄ ⦃s : List Int⦄ (deep c k : Int), Stand L i r → Since o0 s o → Called D L i c k →
    Gets L o0 s (fun fs => (Tree.node Prog.source.MADE c (fs.map Field.tree)).words) (FieldsAt D L (k + 1)) (f D r o c deep)

def ListOwes (f : ReaderOf) : Prop :=
  ∀ ⦃L : Env⦄ ⦃i : Int⦄ ⦃r : Reading⦄ ⦃o0 o : Wds⦄ ⦃s : List Int⦄ (deep t : Int), Stand L i r → Since o0 s o →
    Gets L o0 s listWords (ListAt D L t i) (f D r o t deep)

def ArrayOwes (f : Reader) : Prop :=
  ∀ ⦃L : Env⦄ ⦃i : Int⦄ ⦃r : Reading⦄ ⦃o0 o : Wds⦄ ⦃s : List Int⦄ (deep : Int), Stand L i r → Since o0 s o → kind D.t i = code ['['] →
    Gets L o0 s (fun p => p.tree.words) (PartAt D L i) (f D r o deep)

def PlaceOwes (f : Reader) : Prop :=
  ∀ ⦃L : Env⦄ ⦃i : Int⦄ ⦃r : Reading⦄ ⦃o0 o : Wds⦄ ⦃s : List Int⦄ (deep : Int), Stand L i r → Since o0 s o →
    Gets L o0 s (fun p => p.tree.words) (PlaceAt D L i) (f D r o deep)

def PartOwes (f : Reader) : Prop :=
  ∀ ⦃L : Env⦄ ⦃i : Int⦄ ⦃r : Reading⦄ ⦃o0 o : Wds⦄ ⦃s : List Int⦄ (deep : Int), Stand L i r → Since o0 s o →
    Gets L o0 s (fun p => p.tree.words) (PartAt D L i) (f D r o deep)

def ExpressionOwes (f : Reader) : Prop :=
  ∀ ⦃L : Env⦄ ⦃i : Int⦄ ⦃r : Reading⦄ ⦃o0 o : Wds⦄ ⦃s : List Int⦄ (deep : Int), Stand L i r → Since o0 s o →
    Gets L o0 s (fun e => e.tree.words) (ExprAt D L i) (f D r o deep)

/-- What the nine functions owe that call each other. -/
structure ReadsOwe (F : Reader × Reader × ReaderOf × ReaderOf × ReaderOf × Reader × Reader × Reader × Reader) : Prop where
  argument : ArgumentOwes D F.1
  changed : ChangedOwes D F.2.1
  call : CallOwes D F.2.2.1
  made : MadeOwes D F.2.2.2.1
  list : ListOwes D F.2.2.2.2.1
  array : ArrayOwes D F.2.2.2.2.2.1
  place : PlaceOwes D F.2.2.2.2.2.2.1
  part : PartOwes D F.2.2.2.2.2.2.2.1
  expression : ExpressionOwes D F.2.2.2.2.2.2.2.2
end

abbrev valuesTie := Prog.«parse.values».argument.tie'

/-- One function of the nine: its text, where `ih` says what the calls in it owe. -/
macro "enter " m:ident ih:ident : tactic => `(tactic|
  (unfold valuesTie at $ih:ident ⊢
   conv in Prog.«parse.values».argument.tie' ($m + 1) => whnf
   generalize Prog.«parse.values».argument.tie' $m = F at $ih:ident ⊢
   obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := F))

/-- There is room. -/
macro "room" : tactic => `(tactic| (rw [wp_ite]; refine ⟨fun _ => by done, fun _ => ?_⟩))

/-- `r'` stands behind the comma behind a member of a list, or at its end `t`. -/
def Behind {L : Env} {j : Int} {r : Reading} (_ : Stand L j r) (D : Desk) (t : Int) (r' : Reading) : Prop :=
  ∃ j', Comma D t j j' ∧ Stand L j' r'

macro "comma " d:ident h:ident " to " t:term " with " r:ident j:ident a:ident b:ident : tactic => `(tactic|
  (try dsimp only at $h:ident
   rw [($h).peek $d]
   tidy
   refine wp_join (P := Behind $h $d $t) ?_ (fun $r hh' => ?_)
   · rw [wp_ite]; refine ⟨fun l => ?_, fun l => ?_⟩
     · read take_owes $h $d 44 with v r3 ⟨-, l1, l2⟩
       exact ⟨_, .inr ⟨l, l1, rfl⟩, l2⟩
     · tidy; exact ⟨_, .inl ⟨Decidable.not_not.1 l, rfl⟩, $h⟩
   obtain ⟨$j:ident, $a:ident, $b:ident⟩ := hh'))

theorem variable_owes {o0 o : Wds} {s : List Int} (h : Since o0 s o) (x : Int) :
    Owes (Prog.«parse.values».variable o x) fun (_ : Unit) q => Since o0 (s ++ (variable_ x).tree.words) q := by
  unfold Prog.«parse.values».variable
  refine owes_body ?_
  read open_owes h with n q hn
  read open_owes (Since.start hn.2.1) with n1 q1 hn1
  read leaf_owes (Since.start hn1.2.1) _ _ with u q2 h2
  read close_owes (Since.start hn.2.1) hn1 _ _ [Source.leaf Prog.source.VARIABLE x] h2 rfl with u q3 h3
  read close_owes h hn _ _ [(Place.of false x []).tree] h3 rfl with u q4 h4
  done; exact h4

theorem same_room {D : Desk} {a b : Int} (h : Prog.desk.same D.t a b = true) : b < Prog.desk.TOKENS := by
  refine Int.not_le.1 fun h1 => ?_
  have : Prog.desk.same D.t a b = false := by unfold Prog.desk.same; dsimp only; rw [ite_eq_left (.inr h1)]; rfl
  rw [this] at h; cases h

theorem known_room {D : Desk} {L : Env} {k : Int} (h : known D L k = true) : k < Prog.desk.TOKENS := by
  unfold known at h; rw [List.any_eq_true] at h
  obtain ⟨x, _, h1⟩ := h; exact same_room h1

theorem lent_known {D : Desk} {L : Env} {k : Int} (h : lent D L k = true) : known D L k = true := by
  unfold lent at h
  cases hf : L.find? fun x => Prog.desk.same D.t x.1 k with
  | none => rw [hf] at h; cases h
  | some x => unfold known; rw [List.any_eq_true]; exact ⟨x, List.mem_of_find?_eq_some hf, List.find?_some (p := fun x : Int × Bool => Prog.desk.same D.t x.1 k) hf⟩

variable {D : Desk} {m : Nat}

theorem argument_step (ih : ReadsOwe D (valuesTie m)) : ArgumentOwes D (valuesTie (m + 1)).1 := by
  enter m ih
  have he := ih.expression
  dsimp only at he ⊢
  intro L i r o0 o s deep h hs
  refine owes_body ?_
  room
  rw [h.peek1 D, h.place, lent_eq h]
  dsimp only
  rw [wp_ite]; refine ⟨fun k1 => ?_, fun k1 => ?_⟩
  · read step_owes h D with v r1 ⟨rfl, k2⟩
    read variable_owes hs _ with u q hq
    done; exact ⟨_, _, .own k1.1 k1.2.2, k2, hq⟩
  · read he (deep - 1) h hs with u ⟨r1, q⟩ ⟨e, j, k2, k3, k4⟩
    done; exact ⟨e, j, .of (fun k => k1 ⟨k.1, known_room (lent_known k.2), k.2⟩) k2, k3, k4⟩

theorem changed_step (ih : ReadsOwe D (valuesTie m)) : ChangedOwes D (valuesTie (m + 1)).2.1 := by
  enter m ih
  have hp := ih.place
  dsimp only at hp ⊢
  intro L i r o0 o s deep h hs
  refine owes_body ?_
  room
  read may_owes h D 42 with b r1 hb
  obtain ⟨i', h1, h2⟩ := May.is hb
  rw [h2.place, local_eq h2, wp_ite]; refine ⟨fun _ => by done, fun h3 => ?_⟩
  rw [not_or, Decidable.not_not] at h3
  read hp (deep - 1) h2 (Since.start hs.1) with u ⟨r2, q⟩ ⟨p, j, h4, h5, h6⟩
  have h7 := Since.end h6 hs.1
  rw [wp_ite]; refine ⟨fun _ => by done, fun h8 => ?_⟩
  done
  cases h4 with
  | constant k1 =>
    have k2 := h3.2
    cases k1 with
    | short _ _ k => rw [k] at k2; cases k2
    | long k => rw [k.2.2.2.2.1] at k2; cases k2
  | name k1 k2 k3 k4 =>
    obtain ⟨w, rfl⟩ := range_free h6.1 h7 (Bool.eq_false_iff.2 h8)
    exact ⟨⟨i', w⟩, j, .of h1 h3.2 (.name k1 k2 k3 k4), h5, hs.trans h6⟩

/-- A loop over what stands between two brackets: `D.t.tokens` bounds nothing here, the count does. -/
theorem call_step (ih : ReadsOwe D (valuesTie m)) : CallOwes D (valuesTie (m + 1)).2.2.1 := by
  enter m ih
  have ha := ih.argument
  have hc := ih.changed
  dsimp only at ha hc ⊢
  intro L i r o0 o s deep f k h hs h1
  refine owes_body ?_
  room
  read open_owes hs with n q hn
  read name_after h D h1.1 with u r1 h2
  read take_owes h2 D 40 with u r2 ⟨-, -, h3⟩
  refine loop_wp (fun x : Int × Reading × Wds × Int × Int => ∃ (as : List Arg) (j : Int), Stand L j x.2.1 ∧
    Since q (forest (as.map Arg.tree)) x.2.2.1 ∧ ∀ bs e, ArgsAt D L x.2.2.2.2 x.2.2.2.1 j bs e →
      ArgsAt D L D.t.inputs[f]! D.t.back[f]! (k + 1) (as ++ bs) e) ⟨[], _, h3, Since.start hn.2.1, fun _ _ l => l⟩ ?_ ?_
  · intro ⟨c, r, o, b, p⟩ ⟨as, j, k1, k2, k3⟩ k4
    dsimp only at k1 k2 k3 k4 ⊢
    rw [k1.peek D] at k4 ⊢
    have k4 : kind D.t j ≠ 41 := of_decide_eq_true k4
    rw [k1.peek1 D]
    rw [wp_ite]; refine ⟨fun _ => by done, fun k5 => ?_⟩
    tidy
    refine wp_join (P := fun r => ∃ j', Label D p j j' ∧ Stand L j' r) ?_ (fun r3 ⟨j1, l1, l2⟩ => ?_)
    · rw [wp_ite]; refine ⟨fun l => ?_, fun l => ?_⟩
      · read step_owes k1 D with v r3 ⟨rfl, l1⟩
        rw [wp_ite]; refine ⟨fun _ => by done, fun l2 => ?_⟩
        read step_owes l1 D with v r4 ⟨-, l3⟩
        rw [Int.add_assoc] at l3
        exact ⟨_, .inl ⟨l.1, l.2, Decidable.not_not.1 l2, rfl⟩, l3⟩
      · tidy; exact ⟨_, .inr ⟨l, rfl⟩, k1⟩
    tidy
    refine wp_join (P := fun x : Reading × Wds => ∃ (a : Arg) (j2 : Int), Stand L j2 x.1 ∧
      Since q (forest ((as ++ [a]).map Arg.tree)) x.2 ∧
      ∀ j3 bs e, Comma D 41 j2 j3 → ArgsAt D L (Prog.«parse.read».next_input D.t p) (b / 2) j3 bs e →
        ArgsAt D L p b j (a :: bs) e) ?_ (fun x ⟨a, j2, l3, l4, l5⟩ => ?_)
    · rw [wp_ite]; refine ⟨fun l => ?_, fun l => ?_⟩
      · read may_owes l2 D 38 with v r4 hb
        obtain ⟨i1, m1, m2⟩ := May.is hb
        read may_owes m2 D Prog.desk.MUT with v r5 hb
        obtain ⟨i2, m3, m4⟩ := May.is hb
        read open_owes k2 with n1 q1 hn1
        read hc (deep - 1) m4 (Since.start hn1.2.1) with u ⟨r6, q2⟩ ⟨t, j2, m5, m6, m7⟩
        read close_owes k2 hn1 Prog.source.LENT 0 [t.tree] m7 with u q3 m8
        refine ⟨.lent t, j2, m6, ?_, fun j3 bs e c1 c2 => .lent k4 l1 l m1 m3 m5 c1 c2⟩
        rw [List.map_append, forest_append, List.map_singleton, forest_one]; exact m8
      · read ha (deep - 1) l2 k2 with u ⟨r6, q2⟩ ⟨t, j2, m5, m6, m7⟩
        refine ⟨.value t, j2, m6, ?_, fun j3 bs e c1 c2 => .value k4 l1 l m5 c1 c2⟩
        rw [List.map_append, forest_append, List.map_singleton, forest_one]; exact m7
    obtain ⟨r7, q7⟩ := x
    dsimp only at l3 l4 ⊢
    comma D l3 to 41 with r8 j3 l6 l7
    tidy
    refine ⟨⟨as ++ [a], j3, l7, l4, fun bs e l => ?_⟩, by omega⟩
    rw [List.append_assoc]; exact k3 _ _ (l5 _ _ _ l6 l)
  · intro ⟨c, r, o, b, p⟩ ⟨as, j, k1, k2, k3⟩ k4
    dsimp only at k1 k2 k3 k4 ⊢
    read take_owes k1 D 41 with u r3 ⟨-, k5, k6⟩
    read close_owes hs hn Prog.source.CALL f _ k2 rfl with u q3 k7
    done; refine ⟨as, _, .of h1 ?_, k6, k7⟩
    have := k3 [] _ (.done k5); rwa [List.append_nil] at this
