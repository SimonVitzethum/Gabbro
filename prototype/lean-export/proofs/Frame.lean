import ReadTrees
import Prog.parse
/-!
# What a function leaves alone in the desk

The uses of a file and the order of its declarations are found out in arrays of their own; nothing else changes.
-/
open Gab' Spec

/-- What the workers share: the arrays in which one worker finds out the uses of a file and their order are blank. -/
def Prog.desk.Desk.fixed (d : Desk) : Desk :=
  { d with home := 0, ready := [], short := [], meant := [], taken := 0, seen := [], low := [], next := [], again := [],
           placed := [], way := [], «open» := [], order := [] }

def Fixed (D d : Desk) : Prop := d.fixed = D.fixed

/-- All but the arrays in which the order is found out. -/
def Prog.desk.Desk.apart (d : Desk) : Desk :=
  { d with ready := [], seen := [], low := [], next := [], again := [], placed := [], way := [], «open» := [], order := [] }

def Apart (D d : Desk) : Prop := d.apart = D.apart

theorem Apart.rfl {D : Desk} : Apart D D := Eq.refl _
theorem Apart.trans {D d e : Desk} (h : Apart D d) (g : Apart d e) : Apart D e := Eq.trans g h

theorem Fixed.rfl {D : Desk} : Fixed D D := Eq.refl _
theorem Fixed.trans {D d e : Desk} (h : Fixed D d) (g : Fixed d e) : Fixed D e := Eq.trans g h

/-- Past a condition that ends the function. -/
macro "stops" : tactic => `(tactic| (rw [wp_ite]; refine ⟨fun _ => (by first | assumption | exact .rfl), fun _ => ?_⟩))
/-- Past a call that may fail. -/
macro "tries" : tactic => `(tactic| (rw [wp_must]; refine ⟨fun _ _ => (by first | assumption | exact .rfl), fun _ _ => ?_⟩))

theorem add_fixed (d : Desk) (a b : Int) : Fixed d (Prog.«parse.takes».add d a b).2 := by
  unfold Prog.«parse.takes».add
  refine body_of (Q := fun x : Except _ Unit × Desk => Fixed d x.2) ?_
  dsimp only
  rw [wp_ite]; exact ⟨fun _ => .rfl, fun _ => .rfl⟩

theorem step_in_apart (d : Desk) (a b c e : Int) : Apart d (Prog.«parse.order».step_in d a b c e).2 := by
  unfold Prog.«parse.order».step_in
  refine body_of (Q := fun x : Except _ Unit × Desk => Apart d x.2) ?_
  dsimp only
  rw [wp_ite]; refine ⟨fun _ => .rfl, fun _ => ?_⟩
  rw [wp_ite]; exact ⟨fun _ => .rfl, fun _ => .rfl⟩

theorem uses_one_fixed (d : Desk) (r : Prog.desk.Reading) : Fixed d (Prog.«parse.takes».one d r).2.1 := by
  have h := add_fixed
  unfold Prog.«parse.takes».one
  obtain ⟨f, hf⟩ : ∃ f, f = Prog.«parse.takes».add := ⟨_, rfl⟩
  rw [← hf] at h ⊢; clear hf
  refine body_of (Q := fun x : Except _ Unit × Desk × Prog.desk.Reading => Fixed d x.2.1) ?_
  dsimp only
  tries
  refine next_of (fun _ => True) (loop_wp (fun _ => True) trivial ?_ fun _ _ _ => trivial) ?_
  · intro ⟨n, b, r, l⟩ _ _
    dsimp only
    stops; tries; tries
    exact ⟨trivial, by dsimp only; omega⟩
  intro ⟨n, b, r, l⟩ _
  dsimp only
  stops; tries
  refine next_of (fun _ => True) ?_ ?_
  · rw [wp_ite]; refine ⟨fun _ => ?_, fun _ => trivial⟩
    tries; trivial
  intro ⟨s, r⟩ _
  dsimp only
  rw [wp_ite]; refine ⟨fun _ => ?_, fun _ => ?_⟩
  · rw [wp_must]; exact ⟨fun _ _ => h _ _ _, fun _ _ => h _ _ _⟩
  stops; stops
  refine next_of (fun e => Fixed d e) ?_ fun e he => ?_
  · rw [wp_ite]; refine ⟨fun _ => ?_, fun _ => .rfl⟩
    rw [wp_must]; exact ⟨fun _ _ => h _ _ _, fun _ _ => h _ _ _⟩
  refine next_of (fun e => Fixed d e) ?_ fun _ h => h
  rw [wp_ite]; refine ⟨fun _ => ?_, fun _ => he⟩
  rw [wp_must]; exact ⟨fun _ _ => he.trans (h _ _ _), fun _ _ => he.trans (h _ _ _)⟩

theorem uses_fixed (d : Desk) (r : Prog.desk.Reading) : Fixed d (Prog.«parse.takes».all d r).2.1 := by
  have h := uses_one_fixed
  unfold Prog.«parse.takes».all
  obtain ⟨f, hf⟩ : ∃ f, f = Prog.«parse.takes».one := ⟨_, rfl⟩
  rw [← hf] at h ⊢; clear hf
  refine body_of (Q := fun x : Except _ Unit × Desk × Prog.desk.Reading => Fixed d x.2.1) ?_
  have h1 : Fixed d (d.set'taken 0) := .rfl
  revert h1; generalize Prog.desk.Desk.set'taken d 0 = e; intro h1
  stops; tries; tries
  refine next_of (fun y => Fixed d y.2.2) (loop_wp (fun y => Fixed d y.2.2) h1 ?_ fun _ h _ => h) fun _ h => h
  intro ⟨n, r, e⟩ h2 _
  dsimp only at h2 ⊢
  stops; tries
  rw [wp_ite]; refine ⟨fun _ => ?_, fun _ => ?_⟩
  · tries; exact ⟨h2, by dsimp only; omega⟩
  refine next_of (fun y => Fixed d y.2.1) (loop_wp (fun y => Fixed d y.2.1) h2 ?_ fun _ h _ => h) fun _ h => ⟨h, by dsimp only; omega⟩
  intro ⟨m, e, r⟩ h3 _
  dsimp only at h3 ⊢
  stops
  have h4 := h3.trans (h e r)
  tries; tries
  exact ⟨h4, by dsimp only; omega⟩

theorem ite_apart {D a b : Desk} {c : Prop} [Decidable c] (h : Apart D a) (g : Apart D b) : Apart D (if c then a else b) := by
  split
  · exact h
  · exact g

theorem number_apart (d : Desk) (a b : Int) : Apart d (Prog.«parse.order».number d a b).2 := by
  unfold Prog.«parse.order».number
  refine body_of (Q := fun x : Except _ Unit × Desk => Apart d x.2) ?_
  stops
  refine next_of (fun y => Apart d y.2.2) (eachFlow_wp (fun _ y => Apart d y.2.2) .rfl ?_ fun _ h => h) fun _ h => h
  intro i ⟨n, w, e⟩ _ _ h2
  dsimp only at h2 ⊢
  stops
  exact h2

theorem sort_apart (d : Desk) (a b : Int) : Apart d (Prog.«parse.order».sort d a b).2 := by
  have h := step_in_apart
  have hn := number_apart
  unfold Prog.«parse.order».sort
  obtain ⟨g, hg⟩ : ∃ g, g = Prog.«parse.order».number := ⟨_, rfl⟩
  rw [← hg] at hn ⊢; clear hg
  obtain ⟨f, hf⟩ : ∃ f, f = Prog.«parse.order».step_in := ⟨_, rfl⟩
  rw [← hf] at h ⊢; clear hf
  refine body_of (Q := fun x : Except _ Unit × Desk => Apart d x.2) ?_
  stops
  generalize hh : Gab'.each _ _ _ _ = e
  have h1 : Apart d e := by
    rw [← hh]
    exact each_wp (fun _ e => Apart d e) .rfl (fun _ _ _ _ h => h) fun _ h => h
  clear hh
  dsimp only
  refine next_of (fun y => Apart d y.1) (eachFlow_wp (fun _ y => Apart d y.1) h1 ?_ fun _ h => h) fun _ h => by
    rw [wp_ite]; refine ⟨fun _ => h, fun _ => ?_⟩
    rw [wp_must]; exact ⟨fun _ _ => h.trans (hn _ _ _), fun _ _ => h.trans (hn _ _ _)⟩
  intro i ⟨e, n, w, p⟩ _ _ h2
  dsimp only at h2 ⊢
  rw [wp_ite]; refine ⟨fun _ => h2, fun _ => ?_⟩
  have h3 := h2.trans (h e i n 0 w)
  tries; stops
  refine next_of (fun y => Apart d y.2.1) (loop_wp (fun y => 0 ≤ y.1 ∧ Apart d y.2.1) ⟨(by decide : 0 ≤ 4 * Prog.desk.TOKENS), h3⟩ ?_ fun _ h _ => h.2) fun _ h => h
  intro ⟨l, e, n, w, o, p⟩ ⟨k1, k2⟩ _
  dsimp only at k1 k2 ⊢
  stops
  have k3 : 0 ≤ l - 1 ∧ (l - 1).toNat < l.toNat := by omega
  stops
  rw [wp_ite]; refine ⟨fun _ => ?_, fun _ => ?_⟩
  · rw [wp_ite]; refine ⟨fun _ => ⟨⟨k3.1, k2⟩, k3.2⟩, fun _ => ?_⟩
    rw [wp_ite]; refine ⟨fun _ => ?_, fun _ => ?_⟩
    · have k6 : ∀ c : Prop, ∀ _ : Decidable c, ∀ (a b : List Int) (g : List Bool) (i : Int), Apart d (f (if c then
          (e.set'next a).set'again g else e.set'next b) i n o w).2 := by
        intro c _ a b g i
        refine Apart.trans ?_ (h _ _ _ _ _)
        exact ite_apart k2 k2
      rw [wp_must]; refine ⟨fun _ _ => k6 _ _ _ _ _ _, fun _ _ => ?_⟩
      rw [wp_ite]; exact ⟨fun _ => k6 _ _ _ _ _ _, fun _ => ⟨⟨k3.1, k6 _ _ _ _ _ _⟩, k3.2⟩⟩
    · exact ⟨⟨k3.1, ite_apart (ite_apart k2 k2) (ite_apart k2 k2)⟩, k3.2⟩
  refine next_of (fun e => Apart d e) ?_ fun e k4 => ?_
  · rw [wp_ite]; refine ⟨fun _ => ?_, fun _ => k2⟩
    stops
    exact ite_apart k2 k2
  rw [wp_ite]; refine ⟨fun _ => ⟨⟨k3.1, k4⟩, k3.2⟩, fun _ => ?_⟩
  refine next_of (fun y => Apart d y.2.2.1) (loop_wp (fun y => Apart d y.2.2.1) k4 ?_ fun _ h _ => h) fun _ h => ⟨⟨k3.1, h⟩, k3.2⟩
  intro ⟨t, w, e, p⟩ k5 k7
  have k7 : t > 0 := of_decide_eq_true k7
  dsimp only at k5 ⊢
  stops; stops
  rw [wp_ite]; exact ⟨fun _ => k5, fun _ => ⟨k5, by dsimp only; omega⟩⟩

theorem Apart.fixed {D d : Desk} (h : Apart D d) : Fixed D d := by
  show d.apart.fixed = D.apart.fixed
  rw [show d.apart = D.apart from h]

theorem sort_fixed (d : Desk) (a b : Int) : Fixed d (Prog.«parse.order».sort d a b).2 := (sort_apart d a b).fixed

theorem file_fixed (d : Desk) (r : Reading) (k : Int) : Fixed d (Prog.parse.file d r k).2.1 := by
  have h := uses_fixed
  have g := sort_fixed
  unfold Prog.parse.file
  obtain ⟨f, hf⟩ : ∃ f, f = Prog.«parse.takes».all := ⟨_, rfl⟩
  rw [← hf] at h ⊢; clear hf
  obtain ⟨s, hs⟩ : ∃ s, s = Prog.«parse.order».sort := ⟨_, rfl⟩
  rw [← hs] at g ⊢; clear hs
  refine body_of (Q := fun x : Except _ Prog.parse.Range × Desk × Reading => Fixed d x.2.1) ?_
  dsimp only
  have h1 : Fixed d (f (d.set'home k) r).2.1 := (.rfl : Fixed d (d.set'home k)).trans (h _ _)
  tries; stops
  rw [wp_must]; exact ⟨fun _ _ => h1.trans (g _ _ _), fun _ _ => h1.trans (g _ _ _)⟩

#print axioms file_fixed
