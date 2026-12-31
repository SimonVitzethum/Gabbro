import Declarations
/-!
# The table holds the declarations of the texts
-/
open Gab' Spec Source Grammar

/-- The first entries for a declaration that starts at `i`; the last ones follow behind it. -/
structure Entered (d e : Tables') (f i : Int) : Prop where
  texts : e.texts = d.texts
  begins : e.begins = Gab'.set d.begins d.items i
  item : e.item = Gab'.set d.item d.items (i + 1)
  file : e.file_of = Gab'.set d.file_of d.items f
  ends : e.ends = d.ends
  sort : e.sort = d.sort
  inputs : ∃ v, e.inputs = Gab'.set d.inputs d.items v
  slots : e.slots = d.slots
  first : e.first = d.first

theorem set_set (l : List Int) (i a b : Int) : Gab'.set (Gab'.set l i a) i b = Gab'.set l i b := List.set_set ..

/-- One declaration more. -/
theorem declaration_log {D d : Tables'} (hk : Kept D d) {B : Int} {E : List (Int × Span)} (h : Log D d B E) {i : Int} {r : Reading}
    (hr : Stand [] i r) (f : Int) : Owes (Prog.«parse.collect».declaration d r f) fun (_ : Unit) y =>
      ∃ o j, NextAt D i o j ∧ Stand [] j y.2 ∧ Log D y.1 B (E ++ o.toList.map (f, ·)) ∧ y.1.first = d.first := by
  have hK := kind_texts hk.texts
  have hp := fun (d : Tables') (r : Reading) (hr : Blank r) k => is_plain_shape (d := d) hr k
  have ha := fun (e e' : Tables') (ht : e.texts = D.texts) (i j s v : Int) => h.add (e' := e') ht (f := f) (i := i) (j := j) (s := s) (v := v)
  unfold Prog.«parse.collect».declaration
  cover plain := Prog.«parse.collect».is_plain at hp
  cover enter := Prog.«parse.names».enter at ha
  refine owes_body ?_
  have hq : ∀ {i r}, Stand [] i r → Prog.«parse.read».peek d r 0 = kind D i := fun hr => (hr.peek (over d)).trans (hK _)
  rw [hq hr, wp_ite]; refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · read attribute_owes (T := d) hr with u r1 ⟨j, h2, h3⟩
    done; exact ⟨none, j, .attribute h1 (h2.texts hK), h3, by rw [Option.toList_none, List.map_nil, List.append_nil]; exact h, rfl⟩
  refine next_of (fun r => ∃ m, May (over D) Prog.desk.PUB i m ∧ Stand [] m r) ?_ fun r ⟨m, h2, hr⟩ => ?_
  · rw [wp_ite]; refine ⟨fun h2 => ?_, fun h2 => ⟨i, .inr ⟨h2, rfl⟩, hr⟩⟩
    read step_all hr d with u r1 ⟨-, h3⟩
    exact ⟨_, .inl ⟨h2, rfl⟩, h3⟩
  dsimp only
  rw [hq hr, wp_ite]; refine ⟨fun h3 => ?_, fun h3 => ?_⟩
  · read pass_all (T := d) hr with u r1 ⟨j, h4, h5⟩
    done; exact ⟨none, j, .use h1 h2 h3 (passAt_texts hK h4), h5, by rw [Option.toList_none, List.map_nil, List.append_nil]; exact h, rfl⟩
  rw [wp_ite]; refine ⟨fun _ => by done, fun h4 => ?_⟩
  read step_all hr d with u r1 ⟨-, hr1⟩
  rw [hr.place, hr1.place]
  have h5 : ∀ (a : List Bool) (b : List Int), Entered d ((((((d.set'begins (Gab'.set d.begins d.items m)).set'item
      (Gab'.set d.item d.items (m + 1))).set'file_of (Gab'.set d.file_of d.items f)).set'fails a).set'back b).set'inputs
      (Gab'.set d.inputs d.items 0)) f m := fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨0, rfl⟩, rfl, rfl⟩
  have h5 := h5 (Gab'.set d.fails d.items false) (Gab'.set d.back d.items 0)
  read step_all hr1 _ with u r2 ⟨-, hr2⟩
  refine wp_of (fun y : Reading × Tables' × Int => Blank y.1 ∧ Entered d y.2.1 f m ∧ (y.2.2 = Prog.desk.OTHER ∨ y.2.2 = kind D m)) ?_
    fun ⟨r3, e, s⟩ ⟨h6, h7, h8⟩ => ?_
  · rw [wp_ite]; refine ⟨fun _ => ?_, fun _ => ⟨hr2.blank, h5, .inr rfl⟩⟩
    refine next_of (fun y : Reading × Bool × Tables' => Blank y.1 ∧ Entered d y.2.2 f m) ?_ fun ⟨r3, b, e⟩ ⟨h6, h7⟩ => ?_
    · rw [wp_ite]; refine ⟨fun _ => ?_, fun _ => ⟨hr2.blank, h5⟩⟩
      read step_all hr2 _ with u r3 ⟨-, hr3⟩
      obtain ⟨v, b, c, h6, h7⟩ := hp _ r3 hr3.blank d.items
      refine ⟨h7, ?_⟩
      rw [h6]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, ⟨v, set_set _ _ _ _⟩, rfl, rfl⟩
    · refine ⟨h6, h7, ?_⟩
      split
      · exact .inl rfl
      · exact .inr rfl
  dsimp only at h6 h7 h8 ⊢
  have h9 := h6 m hr.from0
  have ht : ∀ (a : List Int), (e.set'sort a).texts = d.texts := fun _ => h7.texts
  read pass_all (T := e.set'sort _) h9 with u r4 ⟨j, h10, h11⟩
  rw [wp_must]; refine ⟨fun _ _ => by done, fun _ h12 => ?_⟩
  done
  obtain ⟨v, hv⟩ := h7.inputs
  refine ⟨some ⟨m, j⟩, j, .decl h1 h2 h3 (passAt_texts (fun i => (kind_texts (ht _) i).trans (hK i)) h10), h11, ?_⟩
  have h4 := not_or.mp h4
  generalize he : ((e.set'sort _).set'ends _).set'items _ = e2 at h12 ⊢
  suffices hx : Log D (enter e2 d.items).2 B (E ++ [(f, ⟨m, j⟩)]) ∧ (enter e2 d.items).2.first = e2.first from
    ⟨hx.1, hx.2.trans (by rw [← he]; exact h7.first)⟩
  refine ha e2 _ (by rw [← he]; exact h7.texts.trans hk.texts) m j _ v ?_ (by omega) (by rw [← he]; exact h7.begins)
    (by rw [← he]; exact h7.item) (by rw [← he]; exact h7.file) ?_ (by rw [← he]; exact congrArg (Gab'.set · _ _) h7.sort)
    (by rw [← he]; exact hv) (by rw [← he]; exact h7.slots) (by rw [← he]) ?_ ?_ h12 rfl
  · exact Classical.not_not.mp h4.2
  · rw [← he, ← h11.place]
    exact congrArg (Gab'.set · _ _) h7.ends
  · split
    · exact .inl rfl
    · exact h8
  · split
    · decide
    · intro h13
      rename_i h14
      rw [h13] at h14
      exact h14 (by decide)

/-- The module of one file more. -/
theorem Log.add_module {D d e e' : Tables'} {k : Int} (h : Log D d k []) (ht : e.texts = D.texts)
    (hw : Prog.«parse.collect».whole d = true) (hk : d.items < Prog.desk.ITEMS) (kf : k < Prog.desk.FILES)
    (h2 : e.item = Gab'.set d.item d.items D.module[k]!) (h3 : e.file_of = Gab'.set d.file_of d.items Prog.desk.FILES)
    (h5 : e.sort = Gab'.set d.sort d.items Prog.desk.MODULE) (h6 : e.inputs = Gab'.set d.inputs d.items k)
    (h7 : e.slots = d.slots) (h8 : e.items = d.items + 1) (hn : (Prog.«parse.names».enter e d.items).1 = .ok ())
    (he : (Prog.«parse.names».enter e d.items).2 = e') : Log D e' (k + 1) [] ∧ e'.first = e.first := by
  have hw : d.begins.len = Prog.desk.ITEMS ∧ d.item.len = Prog.desk.ITEMS ∧ d.file_of.len = Prog.desk.ITEMS ∧
    d.sort.len = Prog.desk.ITEMS ∧ d.ends.len = Prog.desk.ITEMS ∧ d.inputs.len = Prog.desk.ITEMS := of_decide_eq_true hw
  have hc : d.items = k := by have := h.count; rw [List.length_nil] at this; omega
  have h0 : 0 ≤ d.items := by have := h.from0; omega
  obtain ⟨z, g1, g2, g3, g4, g5⟩ := enter_leads (T := e) (by rw [h7]; exact h.slots) h0 hk hn
  rw [he] at g1
  subst g1
  rw [homeOf, place_texts ht] at g3
  rw [hc] at h2 h3 h5 h6 h8 g3 h0 hk
  have o : ∀ (l : List Int) (x : Int) j, 0 ≤ j → j < k → (Gab'.set l k x)[j]! = l[j]! := fun l x j k0 k1 => set_other l x h0 k0 (by omega)
  refine ⟨?_, rfl⟩
  refine ⟨by rw [List.length_nil]; show e.items = _; omega, by omega, fun j k0 k1 => ?_, fun n f' x hx => (by cases hx), g2,
    fun j k0 (k1 : j < e.items) => ?_, fun a => ?_, fun j k0 (k1 : j < e.items) => by omega⟩
  · by_cases k2 : j = k
    · subst k2
      refine ⟨?_, ?_, ?_, ?_, kf⟩
      · show e.file_of[_]! = _; rw [h3]; exact set_same _ _ h0 (by omega)
      · show e.item[_]! = _; rw [h2]; exact set_same _ _ h0 (by omega)
      · show e.inputs[_]! = _; rw [h6]; exact set_same _ _ h0 (by omega)
      · show e.sort[_]! = _; rw [h5]; exact set_same _ _ h0 (by omega)
    obtain ⟨m1, m2, m3, m4, m5⟩ := h.modules j k0 (by omega)
    refine ⟨?_, ?_, ?_, ?_, m5⟩
    · show e.file_of[j]! = _; rw [h3, o _ _ _ k0 (by omega)]; exact m1
    · show e.item[j]! = _; rw [h2, o _ _ _ k0 (by omega)]; exact m2
    · show e.inputs[j]! = _; rw [h6, o _ _ _ k0 (by omega)]; exact m3
    · show e.sort[j]! = _; rw [h5, o _ _ _ k0 (by omega)]; exact m4
  · show Leads z (Prog.«parse.names».place D e.file_of[j]! e.item[j]!) j
    by_cases k2 : j = k
    · subst k2; exact g3
    · have h9 := h.leads j k0 (by omega)
      rw [h3, h2, o _ _ _ k0 (by omega), o _ _ _ k0 (by omega)]
      exact g4 _ _ (place_inside _ _ _) k0 (by rw [h7]; exact h9)
  · show z[a]! ≤ e.items
    have h9 := h.filled a
    rw [h7] at g5
    rcases g5 a with g5 | g5 <;> omega

theorem modules_log {D d : Tables'} (hk : Kept D d) (h : Log D d 0 []) :
    (Prog.«parse.collect».modules d).1 = .ok () → Log D (Prog.«parse.collect».modules d).2 (max 0 D.files) [] ∧
      (Prog.«parse.collect».modules d).2.first = d.first := by
  have ha := fun (d e e' : Tables') (k : Int) (h : Log D d k []) (ht : e.texts = D.texts) => h.add_module (e' := e') ht
  have hf : d.files = D.files := congrArg (·.2.2.2.2.2.1) hk.texts
  have hm : d.module = D.module := congrArg (·.2.2.2.2.2.2.2.2.2.2.2) hk.texts
  have hen := fun (d : Tables') k (h : Kept D d) => enter_kept h k
  have hah := And.intro ha hen
  clear ha hen
  unfold Prog.«parse.collect».modules
  cover enter := Prog.«parse.names».enter at hah
  obtain ⟨ha, hen⟩ := hah
  rw [hf]
  refine body_of (Q := fun y : Except Failure Unit × Tables' => y.1 = .ok () → Log D y.2 (max 0 D.files) [] ∧ y.2.first = d.first) ?_
  refine next_of (fun e => Log D e (max 0 D.files) [] ∧ e.first = d.first) (eachFlow_wp (fun k e => Kept D e ∧ Log D e k [] ∧ e.first = d.first)
    ⟨hk, h, rfl⟩ ?_ fun _ h => h.2)
    fun _ h _ => h
  intro k e _ _ ⟨hk, h, hfi⟩
  clear hm hf
  have hm : e.module = D.module := congrArg (·.2.2.2.2.2.2.2.2.2.2.2) hk.texts
  dsimp only
  rw [wp_ite]; refine ⟨fun _ h => (nomatch h), fun h1 => ?_⟩
  have h1 := not_or.mp h1
  have h2 := not_or.mp h1.2
  rw [wp_must]; refine ⟨fun _ _ h => (nomatch h), fun _ h3 => ?_⟩
  generalize hq : (((((e.set'item _).set'sort _).set'file_of _).set'inputs _).set'items _) = e2 at h3 ⊢
  have hx := ha e e2 _ k h (by rw [← hq]; exact hk.texts) (Classical.not_not.mp h2.2) (Int.not_le.mp h1.1) (Int.not_le.mp h2.1)
    (by rw [← hq, ← hm]) (by rw [← hq]) (by rw [← hq]) (by rw [← hq]) (by rw [← hq]) (by rw [← hq]) h3 rfl
  refine ⟨hen _ _ ?_, hx.1, hx.2.trans (by rw [← hq]; exact hfi)⟩
  rw [← hq]
  exact ⟨hk.texts, hk.begins, hk.first, Int.le_trans hk.items (Int.le_of_lt (Int.lt_succ _))⟩
