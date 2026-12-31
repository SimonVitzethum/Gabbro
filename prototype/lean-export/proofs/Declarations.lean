import NameTable
/-!
# The declarations of a text, one behind the other
-/
open Gab' Spec Source Grammar

/-- A declaration: the tokens from `start` up to `stop`; its name is the second of them. -/
structure Span where
  start : Int
  stop : Int

section
variable (T : Tables')

/-- Behind the parameter at `i`, inside `n` brackets of it: past the next comma, or at the end. -/
inductive InputAt : Nat → Int → Int → Prop
  | over {n i} : kind T i = Prog.desk.END → InputAt n i i
  | last {i} : kind T i = code [')'] ∨ kind T i = code [']'] → InputAt 0 i i
  | comma {i} : kind T i = code [','] → InputAt 0 i (i + 1)
  | deep {n i} : 1000 ≤ n → kind T i = code ['('] ∨ kind T i = code ['['] → InputAt n i i
  | in {n i j} : n < 1000 → kind T i = code ['('] ∨ kind T i = code ['['] → InputAt (n + 1) (i + 1) j → InputAt n i j
  | out {n i j} : kind T i = code [')'] ∨ kind T i = code [']'] → InputAt n (i + 1) j → InputAt (n + 1) i j
  | other {n i j} : kind T i ≠ Prog.desk.END → kind T i ≠ code ['('] → kind T i ≠ code ['['] → kind T i ≠ code [')'] → kind T i ≠ code [']'] →
      (n = 0 → kind T i ≠ code [',']) → InputAt n (i + 1) j → InputAt n i j

/-- One parameter behind the other. -/
inductive InputsAt : Int → Int → Prop
  | one {i j} : InputAt T 0 i j → InputsAt i j
  | more {i k j} : InputsAt i k → InputAt T 0 k j → InputsAt i j

/-- `@name` or `@name(...)`. -/
def AttributeAt (i j : Int) : Prop :=
  (kind T (i + 2) ≠ code ['('] ∧ j = i + 2) ∨
    (kind T (i + 2) = code ['('] ∧ ∃ k, InputsAt T (i + 3) k ∧ kind T k = code [')'] ∧ j = k + 1)

/-- What stands at `i` in a file up to `j`: a declaration, or something that declares nothing here. -/
inductive NextAt : Int → Option Span → Int → Prop
  | attribute {i j} : kind T i = code ['@'] → AttributeAt T i j → NextAt i none j
  | use {i k j} : kind T i ≠ code ['@'] → May (over T) Prog.desk.PUB i k → kind T k = Prog.desk.USE → PassAt (over T) 0 k j → NextAt i none j
  | decl {i k j} : kind T i ≠ code ['@'] → May (over T) Prog.desk.PUB i k → kind T k ≠ Prog.desk.USE → PassAt (over T) 0 k j →
      NextAt i (some ⟨k, j⟩) j

/-- The declarations of a file from `i` on, up to its end at `j`. -/
inductive FileAt' : Int → List Span → Int → Prop
  | done {i} : Ends (kind T i) → FileAt' i [] i
  | more {i k j o ds} : ¬ Ends (kind T i) → NextAt T i o k → FileAt' k ds j → FileAt' i (o.toList ++ ds) j
end

theorem next_input_eq (T : Tables') (i : Int) : Prog.«parse.read».next_input T i < Prog.desk.TOKENS →
    InputAt T 0 i (Prog.«parse.read».next_input T i) := by
  unfold Prog.«parse.read».next_input
  obtain ⟨f, hf⟩ : ∃ f, f = Prog.«parse.read».kind := ⟨_, rfl⟩
  have hk : ∀ i, f T i = kind T i := fun i => by rw [hf]
  rw [← hf]; clear hf
  refine body_of (Q := fun y => y < Prog.desk.TOKENS → InputAt T 0 i y) ?_
  dsimp only
  let I := fun y : Int × Int => ∃ n : Nat, y.1 = n ∧ ∀ j, InputAt T n y.2 j → InputAt T 0 i j
  refine next_of I (loop_wp I ⟨0, rfl, fun _ h => h⟩ ?_ fun _ h _ => h) fun _ _ h => absurd h (Int.lt_irrefl _)
  intro ⟨d, k⟩ ⟨n, hn, h⟩ hc
  have hc : k < Prog.desk.TOKENS := of_decide_eq_true hc
  dsimp only at hn h ⊢
  subst hn
  rw [hk]
  rw [wp_ite]; refine ⟨fun h1 _ => h _ (.over h1), fun h1 => ?_⟩
  rw [wp_ite]; refine ⟨fun h2 _ => h _ ?_, fun h2 => ?_⟩
  · obtain ⟨h2, h3⟩ := h2
    have : n = 0 := by omega
    subst this; exact .last (.inl h3)
  rw [wp_ite]; refine ⟨fun h3 _ => h _ ?_, fun h3 => ?_⟩
  · obtain ⟨h3, h4⟩ := h3
    have : n = 0 := by omega
    subst this; exact .comma h4
  by_cases h4 : kind T k = 40 ∨ kind T k = 91
  · refine next_of (fun d => ∃ m : Nat, d = m + 1 ∧ m = n ∧ m < 1000) ?_ fun d ⟨m, h5, h6, h7⟩ => ?_
    · rw [ite_eq_left h4, wp_ite]
      exact ⟨fun h5 _ => h _ (.deep (by omega) h4), fun h5 => ⟨n, rfl, rfl, by omega⟩⟩
    · rw [ite_eq_right (by omega)]
      subst h6
      exact ⟨⟨m + 1, by omega, fun j hj => h j (.in h7 h4 hj)⟩, by dsimp only; omega⟩
  rw [ite_eq_right h4]
  show Flow.wp (next (if _ then _ else _) _) _ _ _ _
  by_cases h5 : kind T k = 41 ∨ kind T k = 93
  · refine next_of (fun d => ∃ m : Nat, d = m ∧ n = m + 1) ?_ fun d ⟨m, h6, h7⟩ => ?_
    · rw [ite_eq_left h5, wp_ite]
      refine ⟨fun h6 _ => h _ ?_, fun h6 => ⟨n - 1, by omega, by omega⟩⟩
      have : n = 0 := by omega
      subst this; exact .last h5
    · subst h6; subst h7
      exact ⟨⟨m, rfl, fun j hj => h j (.out h5 hj)⟩, by dsimp only; omega⟩
  · rw [ite_eq_right h5]
    exact ⟨⟨n, rfl, fun j hj => h j (.other h1 (fun g => h4 (.inl g)) (fun g => h4 (.inr g)) (fun g => h5 (.inl g))
      (fun g => h5 (.inr g)) (fun h6 g => h3 ⟨by omega, g⟩) hj)⟩, by dsimp only; omega⟩

theorem attribute_owes {T : Tables'} {i : Int} {r : Reading} (h : Stand [] i r) :
    Owes (Prog.«parse.collect».attribute T r) fun (_ : Unit) r' => ∃ j, AttributeAt T i j ∧ Stand [] j r' := by
  unfold Prog.«parse.collect».attribute
  refine owes_body ?_
  read step_all h T with u r1 ⟨-, h1⟩
  read step_all h1 T with u r2 ⟨-, h2⟩
  rw [show i + 1 + 1 = i + 2 by omega] at h2
  have hp : Prog.«parse.read».peek T r2 0 = kind T (i + 2) := h2.peek (over T)
  rw [hp]
  rw [wp_ite]; refine ⟨fun h3 => ?_, fun h3 => by done; exact ⟨_, .inl ⟨h3, rfl⟩, h2⟩⟩
  have hi := h.from0
  rw [h2.place, wp_next]
  have h0 : 0 ≤ Prog.«parse.read».next_input T (i + 2 + 1) := next_input_from0 T (by omega)
  have g0 := next_input_eq T (i + 2 + 1)
  rw [show i + 2 + 1 = i + 3 by omega] at h0 g0 ⊢
  refine loop_wp (fun y : Int × Int => 0 ≤ y.2 ∧ (y.2 < Prog.desk.TOKENS → InputsAt T (i + 3) y.2)) ⟨h0, fun h => .one (g0 h)⟩ ?_ ?_
  · intro ⟨n, k⟩ ⟨h4, h5⟩ hc
    have hc := (of_decide_eq_true hc).1
    dsimp only at h4 h5 hc ⊢
    room
    exact ⟨⟨next_input_from0 T h4, fun h => .more (h5 hc) (next_input_eq T k h)⟩, by dsimp only; omega⟩
  · intro ⟨n, k⟩ ⟨h4, h5⟩ hc
    have hc := of_decide_eq_false hc
    dsimp only at h4 h5 hc ⊢
    rw [wp_ite]; refine ⟨fun _ => by done, fun h6 => ?_⟩
    done
    refine ⟨_, .inr ⟨h3, k, h5 (by omega), Classical.not_not.mp fun h7 => hc ⟨by omega, h7⟩, rfl⟩, h2.move (k + 1) (by omega)⟩

theorem kind_texts {d D : Tables'} (h : d.texts = D.texts) (i : Int) : kind d i = kind D i := by
  have e1 : d.kind = D.kind := congrArg (·.2.2.2.2.2.2.1) h
  have e2 : d.tokens = D.tokens := congrArg (·.2.2.2.2.2.2.2.2.2.2.1) h
  show Prog.«parse.read».kind d i = Prog.«parse.read».kind D i
  unfold Prog.«parse.read».kind
  rw [e1, e2]

theorem InputAt.texts {d D : Tables'} (h : ∀ i, kind d i = kind D i) {n : Nat} {i j : Int} (g : InputAt d n i j) : InputAt D n i j := by
  induction g with
  | over a => exact .over (h _ ▸ a)
  | last a => exact .last (h _ ▸ a)
  | comma a => exact .comma (h _ ▸ a)
  | deep a b => exact .deep a (h _ ▸ b)
  | «in» a b _ ih => exact .in a (h _ ▸ b) ih
  | out a _ ih => exact .out (h _ ▸ a) ih
  | other a b c e f k _ ih => exact .other (h _ ▸ a) (h _ ▸ b) (h _ ▸ c) (h _ ▸ e) (h _ ▸ f) (h _ ▸ k) ih

theorem InputsAt.texts {d D : Tables'} (h : ∀ i, kind d i = kind D i) {i j : Int} (g : InputsAt d i j) : InputsAt D i j := by
  induction g with
  | one a => exact .one (a.texts h)
  | more _ a ih => exact .more ih (a.texts h)

theorem AttributeAt.texts {d D : Tables'} (h : ∀ i, kind d i = kind D i) {i j : Int} (g : AttributeAt d i j) : AttributeAt D i j := by
  cases g with
  | inl g => exact .inl (h _ ▸ g)
  | inr g => obtain ⟨g1, k, g2, g3, g4⟩ := g; exact .inr ⟨h _ ▸ g1, k, g2.texts h, h _ ▸ g3, g4⟩

theorem passAt_texts {d D : Tables'} (h : ∀ i, kind d i = kind D i) {n : Nat} {i j : Int} (g : PassAt (over d) n i j) : PassAt (over D) n i j := by
  have h : ∀ i, kind (over d).t i = kind (over D).t i := h
  induction g with
  | over a => exact .over (h _ ▸ a)
  | «in» a _ ih => exact .in (h _ ▸ a) ih
  | out a b _ ih => exact .out (h _ ▸ a) (h _ ▸ b) ih
  | last a => exact .last (h _ ▸ a)
  | semicolon a => exact .semicolon (h _ ▸ a)
  | other a b c e _ ih => exact .other (h _ ▸ a) (h _ ▸ b) (h _ ▸ c) (h _ ▸ e) ih

/-- Declaration `k` of the table is `x`, of file `f`. One that cannot be translated has the kind `OTHER`. -/
structure Entry (D d : Tables') (f k : Int) (x : Span) : Prop where
  file : d.file_of[k]! = f
  starts : d.begins[k]! = x.start
  item : d.item[k]! = x.start + 1
  stops : d.ends[k]! = x.stop
  sort : d.sort[k]! = Prog.desk.OTHER ∨ d.sort[k]! = kind D x.start

/-- Entry `k` of the table is the module of file `k`. -/
structure IsModule (D d : Tables') (k : Int) : Prop where
  file : d.file_of[k]! = Prog.desk.FILES
  item : d.item[k]! = D.module[k]!
  inputs : d.inputs[k]! = k
  sort : d.sort[k]! = Prog.desk.MODULE
  few : k < Prog.desk.FILES

/-- The table holds the modules of `B` files, then the declarations `E`; and every name gets to its own. -/
structure Log (D d : Tables') (B : Int) (E : List (Int × Span)) : Prop where
  count : d.items = B + E.length
  from0 : 0 ≤ B
  modules : ∀ k, 0 ≤ k → k < B → IsModule D d k
  entries : ∀ (n : Nat) f x, E[n]? = some (f, x) → Entry D d f (B + n) x
  slots : ∀ a : Int, 0 ≤ d.slots[a]! ∧ d.slots[a]! ≤ Prog.desk.ITEMS
  leads : ∀ k, 0 ≤ k → k < d.items → Leads d.slots (Prog.«parse.names».place D d.file_of[k]! d.item[k]!) k
  filled : ∀ a : Int, d.slots[a]! ≤ d.items
  sorts : ∀ k, B ≤ k → k < d.items → d.sort[k]! ≠ Prog.desk.MODULE

/-- One entry more, at the end. -/
theorem Log.add {D d e e' : Tables'} {B : Int} {E : List (Int × Span)} (h : Log D d B E) (ht : e.texts = D.texts) {f i j s v : Int}
    (hw : Prog.«parse.collect».whole d = true) (hk : d.items < Prog.desk.ITEMS)
    (h1 : e.begins = Gab'.set d.begins d.items i) (h2 : e.item = Gab'.set d.item d.items (i + 1))
    (h3 : e.file_of = Gab'.set d.file_of d.items f) (h4 : e.ends = Gab'.set d.ends d.items j) (h5 : e.sort = Gab'.set d.sort d.items s)
    (h6 : e.inputs = Gab'.set d.inputs d.items v) (h7 : e.slots = d.slots) (h8 : e.items = d.items + 1)
    (hs : s = Prog.desk.OTHER ∨ s = kind D i) (hs' : s ≠ Prog.desk.MODULE) (hn : (Prog.«parse.names».enter e d.items).1 = .ok ())
    (he : (Prog.«parse.names».enter e d.items).2 = e') : Log D e' B (E ++ [(f, ⟨i, j⟩)]) ∧ e'.first = e.first := by
  have hw : d.begins.len = Prog.desk.ITEMS ∧ d.item.len = Prog.desk.ITEMS ∧ d.file_of.len = Prog.desk.ITEMS ∧
    d.sort.len = Prog.desk.ITEMS ∧ d.ends.len = Prog.desk.ITEMS ∧ d.inputs.len = Prog.desk.ITEMS := of_decide_eq_true hw
  have hc := h.count
  have h0 : 0 ≤ d.items := by have := h.from0; omega
  obtain ⟨z, g1, g2, g3, g4, g5⟩ := enter_leads (T := e) (by rw [h7]; exact h.slots) h0 hk hn
  rw [he] at g1
  subst g1
  rw [homeOf, place_texts ht] at g3
  have o : ∀ (l : List Int) (x : Int) k, 0 ≤ k → k < d.items → (Gab'.set l d.items x)[k]! = l[k]! := fun l x k k0 k1 =>
    set_other l x h0 k0 (by omega)
  refine ⟨?_, rfl⟩
  refine ⟨by rw [List.length_append, List.length_cons, List.length_nil]; show e.items = _; omega, h.from0, fun k k0 k1 => ?_,
    fun n f' x hx => ?_, g2, fun k k0 (k1 : k < e.items) => ?_, fun a => ?_, fun k k0 (k1 : k < e.items) => ?_⟩
  · obtain ⟨m1, m2, m3, m4, m5⟩ := h.modules k k0 k1
    refine ⟨?_, ?_, ?_, ?_, m5⟩
    · show e.file_of[k]! = _; rw [h3, o _ _ _ k0 (by omega)]; exact m1
    · show e.item[k]! = _; rw [h2, o _ _ _ k0 (by omega)]; exact m2
    · show e.inputs[k]! = _; rw [h6, o _ _ _ k0 (by omega)]; exact m3
    · show e.sort[k]! = _; rw [h5, o _ _ _ k0 (by omega)]; exact m4
  · by_cases hl : n < E.length
    · rw [List.getElem?_append_left hl] at hx
      obtain ⟨m1, m2, m3, m4, m5⟩ := h.entries n f' x hx
      have hb := h.from0
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · show e.file_of[_]! = _; rw [h3, o _ _ _ (by omega) (by omega)]; exact m1
      · show e.begins[_]! = _; rw [h1, o _ _ _ (by omega) (by omega)]; exact m2
      · show e.item[_]! = _; rw [h2, o _ _ _ (by omega) (by omega)]; exact m3
      · show e.ends[_]! = _; rw [h4, o _ _ _ (by omega) (by omega)]; exact m4
      · show e.sort[_]! = _ ∨ e.sort[_]! = _; rw [h5, o _ _ _ (by omega) (by omega)]; exact m5
    · rw [List.getElem?_append_right (by omega)] at hx
      cases hm : n - E.length with
      | succ m => rw [hm] at hx; cases hx
      | zero =>
        rw [hm] at hx; cases hx
        rw [show B + (n : Int) = d.items by omega]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · show e.file_of[_]! = _; rw [h3]; exact set_same _ _ h0 (by omega)
        · show e.begins[_]! = _; rw [h1]; exact set_same _ _ h0 (by omega)
        · show e.item[_]! = _; rw [h2]; exact set_same _ _ h0 (by omega)
        · show e.ends[_]! = _; rw [h4]; exact set_same _ _ h0 (by omega)
        · show e.sort[_]! = _ ∨ e.sort[_]! = _; rw [h5, set_same _ _ h0 (by omega)]; exact hs
  · show Leads z (Prog.«parse.names».place D e.file_of[k]! e.item[k]!) k
    by_cases k2 : k = d.items
    · subst k2; exact g3
    · have h9 := h.leads k k0 (by omega)
      rw [h3, h2, o _ _ _ k0 (by omega), o _ _ _ k0 (by omega)]
      exact g4 _ _ (place_inside _ _ _) k0 (by rw [h7]; exact h9)
  · show z[a]! ≤ e.items
    have h9 := h.filled a
    rw [h7] at g5
    rcases g5 a with g5 | g5 <;> omega
  · show e.sort[k]! ≠ _
    by_cases k2 : k = d.items
    · subst k2; rw [h5, set_same _ _ h0 (by omega)]; exact hs'
    · rw [h5, o _ _ _ (by have := h.from0; omega) (by omega)]; exact h.sorts k k0 (by omega)

/-- The reading of a head writes into three arrays. -/
theorem head_shape {d : Tables'} {r : Reading} (hr : Blank r) (k : Int) : ∃ v b c,
    (Prog.«parse.collect».head d r k).2.1 = ((d.set'inputs (Gab'.set d.inputs k v)).set'back b).set'fails c ∧
      Blank (Prog.«parse.collect».head d r k).2.2 := by
  have h1 : ∀ v, ∃ v' b c, d.set'inputs (Gab'.set d.inputs k v) = ((d.set'inputs (Gab'.set d.inputs k v')).set'back b).set'fails c :=
    fun v => ⟨v, d.back, d.fails, rfl⟩
  have h2 : ∀ v b, ∃ v' b' c, (d.set'inputs (Gab'.set d.inputs k v)).set'back b =
      ((d.set'inputs (Gab'.set d.inputs k v')).set'back b').set'fails c := fun v b => ⟨v, b, d.fails, rfl⟩
  unfold Prog.«parse.collect».head
  refine body_of (Q := fun y : Except Failure Unit × Tables' × Reading => ∃ v b c,
    y.2.1 = ((d.set'inputs (Gab'.set d.inputs k v)).set'back b).set'fails c ∧ Blank y.2.2) ?_
  dsimp only
  refine next_of (fun y : Int × Int × Int × Reading => Blank y.2.2.2) (loop_wp (fun y => Blank y.2.2.2) hr ?_ fun _ h _ => h) ?_
  · intro ⟨n, b, x, r⟩ hr _
    dsimp only at hr ⊢
    rw [wp_ite]; refine ⟨fun _ => ?_, fun _ => ?_⟩
    · obtain ⟨v, b, c, h⟩ := h1 _; exact ⟨v, b, c, h, hr⟩
    rw [wp_ite]; refine ⟨fun _ => ?_, fun _ => ⟨hr, by dsimp only; omega⟩⟩
    obtain ⟨v, b, c, h⟩ := h1 _; exact ⟨v, b, c, h, hr⟩
  intro ⟨n, b, x, r⟩ hr
  dsimp only at hr ⊢
  refine next_of (fun y : Int × Reading => Blank y.2) (loop_wp (fun y => Blank y.2) hr ?_ fun _ h _ => h) fun _ hr => ⟨_, _, _, rfl, hr⟩
  intro ⟨n, r⟩ hr _
  dsimp only at hr ⊢
  rw [wp_ite]; refine ⟨fun _ => ?_, fun _ => ?_⟩
  · obtain ⟨v, b, c, h⟩ := h2 _ _; exact ⟨v, b, c, h, hr⟩
  rw [wp_must]; refine ⟨fun _ _ => ?_, fun _ _ => ⟨step_blank hr, by dsimp only; omega⟩⟩
  obtain ⟨v, b, c, h⟩ := h2 _ _; exact ⟨v, b, c, h, step_blank hr⟩

theorem is_plain_shape {d : Tables'} {r : Reading} (hr : Blank r) (k : Int) : ∃ v b c,
    (Prog.«parse.collect».is_plain d r k).2.1 = ((d.set'inputs (Gab'.set d.inputs k v)).set'back b).set'fails c ∧
      Blank (Prog.«parse.collect».is_plain d r k).2.2 := by
  have h1 := head_shape (d := d) hr k
  unfold Prog.«parse.collect».is_plain
  refine body_of (Q := fun y : Bool × Tables' × Reading => ∃ v b c,
    y.2.1 = ((d.set'inputs (Gab'.set d.inputs k v)).set'back b).set'fails c ∧ Blank y.2.2) ?_
  dsimp only
  rw [wp_must]; exact ⟨fun _ _ => h1, fun _ _ => h1⟩
