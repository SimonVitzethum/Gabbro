module

public import Core.Trusted.Axiomatic.Thread.Exec

/-
  Two executions of machine B that differ in the place of two neighbouring events (`Swapped`): the events are the same
      up
  to the positions of the events they name, and one of the two is a quiet event of a context, which no record of cells,
  handles, locks, starts or crashes reads.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The position an event at `k` names, after the events moved by `f`: the moved one, or the position after its own,
    which
    an effect without its answer names (`AuthIdx`). -/
def cite (f : Nat → Nat) (k j : Nat) : Nat := if j = k + 1 then f k + 1 else f j

/-- The event with every position it names replaced. -/
def Ev.recite (g : Nat → Nat) : Ev → Ev
  | .access h e a d => .access h { e with rf := e.rf.map g } (a.map g) d
  | .send c m ch r a => .send c m ch r (a.map g)
  | .grant c d h a shp => .grant c d h (a.map g) shp
  | .crypto c k n p a d nf => .crypto c k n p (a.map g) d (nf.map g)
  | .ctEq c a b d fa fb told => .ctEq c a b d (fa.map g) (fb.map g) told
  | e => e

/-- The event names the position `j`. -/
def Ev.Refers : Ev → Nat → Prop
  | .access _ e a _, j => e.rf = some j ∨ a = some j
  | .send _ _ _ _ a, j => a = some j
  | .grant _ _ _ a _, j => a = some j
  | .crypto _ _ _ _ a _ nf, j => a = some j ∨ nf = some j
  | .ctEq _ _ _ _ fa fb _, j => fa = some j ∨ fb = some j
  | _, _ => False

/-- The event names positions of other events by its form. -/
def Ev.refers : Ev → Bool
  | .access .. | .send .. | .grant .. | .crypto .. | .ctEq .. => true
  | _ => false

/-- An event only its own context sees: no record of cells, handles, locks, starts or crashes changes at it. -/
def Ev.still : Ev → Bool
  | .access _ e a _ => !e.order.atomic && a.isNone
  | .crypto _ _ _ _ a _ _ => a.isNone
  | .tick _ _ rd => !rd
  | .erase .. | .wrap .. | .ctEq .. | .touch .. | .clause .. => true
  | _ => false

theorem Ev.recite_ctx (g : Nat → Nat) (e : Ev) : (e.recite g).ctx = e.ctx := by cases e <;> rfl
theorem Ev.recite_ofHw (g : Nat → Nat) (e : Ev) : (e.recite g).ofHw = e.ofHw := by cases e <;> rfl
theorem Ev.recite_refers (g : Nat → Nat) (e : Ev) : (e.recite g).refers = e.refers := by cases e <;> rfl
theorem Ev.recite_plain (g : Nat → Nat) {e : Ev} (h : e.refers = false) : e.recite g = e := by
  cases e <;> first | rfl | cases h
theorem Ev.recite_still (g : Nat → Nat) (e : Ev) : (e.recite g).still = e.still := by
  cases e with
  | access h e a d => cases a <;> rfl
  | crypto c k n p a d nf => cases a <;> rfl
  | _ => rfl

theorem map_back {g g' : Nat → Nat} {a : Option Nat} (h : ∀ j, a = some j → g' (g j) = j) : (a.map g).map g' = a := by
  cases a with
  | none => rfl
  | some j => exact congrArg some (h j rfl)

theorem Ev.recite_back {g g' : Nat → Nat} {e : Ev} (h : ∀ j, e.Refers j → g' (g j) = j) : (e.recite g).recite g' = e :=
    by
  cases e with
  | access hd e a d =>
      show Ev.access hd { e with rf := (e.rf.map g).map g' } ((a.map g).map g') d = _
      rw [map_back fun j hj => h j (Or.inl hj), map_back fun j hj => h j (Or.inr hj)]
  | send c m ch r a =>
      show Ev.send c m ch r ((a.map g).map g') = _
      rw [map_back fun j hj => h j hj]
  | grant c d hd a shp =>
      show Ev.grant c d hd ((a.map g).map g') shp = _
      rw [map_back fun j hj => h j hj]
  | crypto c k n p a d nf =>
      show Ev.crypto c k n p ((a.map g).map g') d ((nf.map g).map g') = _
      rw [map_back fun j hj => h j (Or.inl hj), map_back fun j hj => h j (Or.inr hj)]
  | ctEq c a b d fa fb told =>
      show Ev.ctEq c a b d ((fa.map g).map g') ((fb.map g).map g') told = _
      rw [map_back fun j hj => h j (Or.inl hj), map_back fun j hj => h j (Or.inr hj)]
  | _ => rfl

theorem map_named {g : Nat → Nat} {a : Option Nat} {j : Nat} (h : a.map g = some j) : ∃ i, a = some i ∧ g i = j :=
  Option.map_eq_some_iff.mp h

theorem Ev.recite_named {g : Nat → Nat} {e : Ev} {j : Nat} (h : (e.recite g).Refers j) : ∃ i, e.Refers i ∧ g i = j := by
  cases e with
  | access hd e a d =>
      rcases h with h | h
      · obtain ⟨i, h1, h2⟩ := map_named h; exact ⟨i, Or.inl h1, h2⟩
      · obtain ⟨i, h1, h2⟩ := map_named h; exact ⟨i, Or.inr h1, h2⟩
  | send c m ch r a => exact map_named h
  | grant c d hd a shp => exact map_named h
  | crypto c k n p a d nf =>
      rcases h with h | h
      · obtain ⟨i, h1, h2⟩ := map_named h; exact ⟨i, Or.inl h1, h2⟩
      · obtain ⟨i, h1, h2⟩ := map_named h; exact ⟨i, Or.inr h1, h2⟩
  | ctEq c a b d fa fb told =>
      rcases h with h | h
      · obtain ⟨i, h1, h2⟩ := map_named h; exact ⟨i, Or.inl h1, h2⟩
      · obtain ⟨i, h1, h2⟩ := map_named h; exact ⟨i, Or.inr h1, h2⟩
  | _ => exact False.elim h

/-- `y` is `x` with the neighbours `m` and `o` exchanged by `f`; the event at `m` is a quiet one of context `c`. -/
structure Swapped (x y : Execution) (f : Nat → Nat) (m o : Nat) (c : Ctx) : Prop where
  at_m : f m = o
  at_o : f o = m
  else_ : ∀ k, k ≠ m → k ≠ o → f k = k
  near : m = o + 1 ∨ o = m + 1
  size : y.size = x.size
  dom0 : y.domain0 = x.domain0
  dur : y.durRegion = x.durRegion
  img : y.img0 = x.img0
  free : ∀ k, y.free (f k) = x.free k
  ev : ∀ k, y.event (f k) = (x.event k).map (Ev.recite (cite f k))
  cites : ∀ k e j, x.event k = some e → e.Refers j → (j < k ∧ f j < f k) ∨ j = k + 1
  po : ∀ a b, y.po (f a) (f b) ↔ x.po a b
  handx : x.handoff = canonicalHandoff x.event
  handy : y.handoff = canonicalHandoff y.event
  quiet : ∃ e, x.event m = some e ∧ e.still = true ∧ e.ctx = c
  noCrash : x.event o ≠ some .crash ∧ x.event o ≠ some .crashWarm

namespace Swapped

variable {x y : Execution} {f : Nat → Nat} {m o : Nat} {c : Ctx}

theorem inv (S : Swapped x y f m o c) (k : Nat) : f (f k) = k := by
  by_cases h : k = m
  · rw [h, S.at_m, S.at_o]
  · by_cases h' : k = o
    · rw [h', S.at_o, S.at_m]
    · rw [S.else_ k h h', S.else_ k h h']

/-- Only the two neighbours change their order. -/
theorem lt (S : Swapped x y f m o c) (a b : Nat) (h : ¬ (a = m ∧ b = o)) (h' : ¬ (a = o ∧ b = m)) :
    f a < f b ↔ a < b := by
  have at_ : ∀ k, k = m ∧ f k = o ∨ k = o ∧ f k = m ∨ k ≠ m ∧ k ≠ o ∧ f k = k := fun k => by
    by_cases h1 : k = m
    · exact Or.inl ⟨h1, by rw [h1, S.at_m]⟩
    · by_cases h2 : k = o
      · exact Or.inr (Or.inl ⟨h2, by rw [h2, S.at_o]⟩)
      · exact Or.inr (Or.inr ⟨h1, h2, S.else_ k h1 h2⟩)
  have hn := S.near
  have h1 := at_ a
  have h2 := at_ b
  omega

theorem inj (S : Swapped x y f m o c) {a b : Nat} (h : f a = f b) : a = b := by rw [← S.inv a, h, S.inv]

/-- Positions named are moved and back. -/
theorem cite_back (S : Swapped x y f m o c) {k j : Nat} {e : Ev} (he : x.event k = some e) (hj : e.Refers j) :
    cite f (f k) (cite f k j) = j := by
  unfold cite
  rcases S.cites k e j he hj with ⟨h1, h2⟩ | rfl
  · rw [if_neg (Nat.ne_of_lt (Nat.lt_succ_of_lt h1)), if_neg (Nat.ne_of_lt (Nat.lt_succ_of_lt h2)), S.inv]
  · rw [if_pos rfl, if_pos rfl, S.inv]

theorem symm (S : Swapped x y f m o c) : Swapped y x f (f m) (f o) c where
  at_m := by rw [S.inv, S.at_o]
  at_o := by rw [S.inv, S.at_m]
  else_ k h h' := S.else_ k (fun h1 => h' (h1.trans S.at_o.symm)) fun h1 => h (h1.trans S.at_m.symm)
  near := by rw [S.at_m, S.at_o]; exact S.near.symm
  size := S.size.symm
  dom0 := S.dom0.symm
  dur := S.dur.symm
  img := S.img.symm
  free k := by rw [← S.free (f k), S.inv]
  ev k := by
    have h := S.ev (f k)
    rw [S.inv] at h
    rw [h]
    cases he : x.event (f k) with
    | none => rfl
    | some e =>
        show some e = some ((e.recite (cite f (f k))).recite (cite f k))
        have h1 := Ev.recite_back (g := cite f (f k)) (g' := cite f (f (f k))) (e := e) fun j hj => S.cite_back he hj
        rw [S.inv] at h1
        rw [h1]
  cites k e j he hj := by
    have h := S.ev (f k)
    rw [S.inv, he] at h
    cases he' : x.event (f k) with
    | none => rw [he'] at h; cases h
    | some e' =>
        rw [he'] at h
        cases h
        obtain ⟨i, h1, rfl⟩ := Ev.recite_named hj
        unfold cite
        rcases S.cites _ _ _ he' h1 with ⟨h2, h3⟩ | rfl
        · rw [if_neg (Nat.ne_of_lt (Nat.lt_succ_of_lt h2)), S.inv]
          rw [S.inv] at h3
          exact Or.inl ⟨h3, h2⟩
        · rw [if_pos rfl, S.inv]; exact Or.inr rfl
  po a b := by rw [← S.po (f a) (f b), S.inv, S.inv]
  handx := S.handy
  handy := S.handx
  quiet := by
    obtain ⟨e, h1, h2, h3⟩ := S.quiet
    exact ⟨_, by rw [S.ev, h1]; rfl, by rw [Ev.recite_still]; exact h2, by rw [Ev.recite_ctx]; exact h3⟩
  noCrash := by
    have h : ∀ {e : Ev}, y.event (f o) = some e → e.refers = false → x.event o = some e := by
      intro e h1 h2
      rw [S.ev] at h1
      cases h3 : x.event o with
      | none => rw [h3] at h1; cases h1
      | some e' =>
          rw [h3] at h1
          cases h1
          rw [Ev.recite_refers] at h2
          exact congrArg some (Ev.recite_plain _ h2).symm
    exact ⟨fun h1 => S.noCrash.1 (h h1 rfl), fun h1 => S.noCrash.2 (h h1 rfl)⟩

/-- An event that names no position is the same at its new place. -/
theorem same (S : Swapped x y f m o c) {k : Nat} {e : Ev} (he : e.refers = false) (h : x.event k = some e) :
    y.event (f k) = some e := by
  rw [S.ev, h]
  exact congrArg some (Ev.recite_plain _ he)

theorem same_back (S : Swapped x y f m o c) {k : Nat} {e : Ev} (he : e.refers = false) (h : y.event k = some e) :
    x.event (f k) = some e := S.symm.same he h

theorem same_iff (S : Swapped x y f m o c) {k : Nat} {e : Ev} (he : e.refers = false) :
    y.event (f k) = some e ↔ x.event k = some e :=
  ⟨fun h => by have h1 := S.same_back he h; rw [S.inv] at h1; exact h1, S.same he⟩

/-- An event at its new place. -/
theorem some_ (S : Swapped x y f m o c) {k : Nat} {e : Ev} (h : x.event k = some e) :
    y.event (f k) = some (e.recite (cite f k)) := by rw [S.ev, h]; rfl

/-- What a quiet event is not, `m` is not. -/
theorem ne (S : Swapped x y f m o c) {k : Nat} {e : Ev} (h : x.event k = some e) (he : e.still = false) : k ≠ m := by
  rintro rfl
  obtain ⟨e', h1, h2, -⟩ := S.quiet
  cases h.symm.trans h1
  exact Bool.false_ne_true (he.symm.trans h2)

/-- Two events other than the quiet one keep their order. -/
theorem lt_iff (S : Swapped x y f m o c) {a b : Nat} (ha : a ≠ m) (hb : b ≠ m) : f a < f b ↔ a < b :=
  S.lt a b (fun h => ha h.1) fun h => hb h.2

theorem exists_ (S : Swapped x y f m o c) {P : Nat → Prop} : (∃ k, P (f k)) ↔ ∃ k, P k :=
  ⟨fun ⟨k, h⟩ => ⟨f k, h⟩, fun ⟨k, h⟩ => ⟨f k, by rw [S.inv]; exact h⟩⟩

/-- A property of all positions of `y` is one of all moved positions. -/
theorem all (S : Swapped x y f m o c) {P : Nat → Prop} (h : ∀ k, P (f k)) (k : Nat) : P k := S.inv k ▸ h (f k)

end Swapped

end Gabbro.Core.Axiomatic
