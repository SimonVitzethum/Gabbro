module

public import Core.Trusted.Proofs.Ideal.MoveB.Sources

/-
  An execution with two neighbours exchanged (`Execution.exchange`), and an execution whose events are those of another
  one in the order of a list of places (`Placed`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref Gabbro.Core.IdealRun

/-- The place `o` and the one after it, exchanged. -/
def swapAt (o k : Nat) : Nat := if k = o + 1 then o else if k = o then o + 1 else k

theorem swapAt_new (o : Nat) : swapAt o (o + 1) = o := if_pos rfl
theorem swapAt_old (o : Nat) : swapAt o o = o + 1 := by rw [swapAt, if_neg (by omega), if_pos rfl]
theorem swapAt_else {o k : Nat} (h : k ≠ o + 1) (h' : k ≠ o) : swapAt o k = k := by rw [swapAt, if_neg h, if_neg h']

theorem swapAt_inv (o k : Nat) : swapAt o (swapAt o k) = k := by
  by_cases h : k = o + 1
  · rw [h, swapAt_new, swapAt_old]
  · by_cases h' : k = o
    · rw [h', swapAt_old, swapAt_new]
    · rw [swapAt_else h h', swapAt_else h h']

theorem swapAt_lt {o j k : Nat} (h : j < k) (hn : ¬ (j = o ∧ k = o + 1)) : swapAt o j < swapAt o k := by
  have at_ : ∀ k, k = o + 1 ∧ swapAt o k = o ∨ k = o ∧ swapAt o k = o + 1 ∨ k ≠ o + 1 ∧ k ≠ o ∧ swapAt o k = k :=
    fun k => by
      by_cases h : k = o + 1
      · exact Or.inl ⟨h, by rw [h, swapAt_new]⟩
      · by_cases h' : k = o
        · exact Or.inr (Or.inl ⟨h', by rw [h', swapAt_old]⟩)
        · exact Or.inr (Or.inr ⟨h, h', swapAt_else h h'⟩)
  have h1 := at_ j
  have h2 := at_ k
  omega

/-- The execution with the events at `o` and `o + 1` exchanged: the same events, naming each other where they stand
    now, in the same program order, with the hand-overs their order gives. -/
def Execution.exchange (z : Execution) (o : Nat) : Execution :=
  { z with
    event := fun k => (z.event (swapAt o k)).map (Ev.recite (cite (swapAt o) (swapAt o k)))
    po := fun a b => z.po (swapAt o a) (swapAt o b)
    handoff := canonicalHandoff fun k => (z.event (swapAt o k)).map (Ev.recite (cite (swapAt o) (swapAt o k)))
    free := fun k => z.free (swapAt o k) }

theorem Execution.exchange_at (z : Execution) (o k : Nat) :
    (z.exchange o).event (swapAt o k) = (z.event k).map (Ev.recite (cite (swapAt o) k)) := by
  show (z.event (swapAt o (swapAt o k))).map (Ev.recite (cite (swapAt o) (swapAt o (swapAt o k)))) = _
  rw [swapAt_inv]

theorem Execution.exchange_swapped {z : Execution} {o : Nat} {c : Ctx} (hh : z.handoff = canonicalHandoff z.event)
    (hn : ∀ k e j, z.event k = some e → e.Refers j → j < k ∨ j = k + 1)
    (hb : ∀ k h e a d w, z.event k = some (.access h e a d) → e.base = some w → w < k)
    (ho : ∀ e, z.event (o + 1) = some e → ¬ e.Refers o)
    (hq : ∃ e, z.event (o + 1) = some e ∧ e.still = true ∧ e.ctx = c) (hf : ¬ Fell z o)
    (hk : ∀ h e a d, z.event (o + 1) = some (.access h e a d) → allocAt h.base (z.event o) = false) :
    Swapped z (z.exchange o) (swapAt o) (o + 1) o c where
  at_m := swapAt_new o
  at_o := swapAt_old o
  else_ _ h h' := swapAt_else h h'
  near := Or.inl rfl
  size := rfl
  dom0 := rfl
  dur := rfl
  img := rfl
  free k := by show z.free _ = _; rw [swapAt_inv]
  ev k := z.exchange_at o k
  cites k e j he hj := (hn k e j he hj).imp (fun h => ⟨h, swapAt_lt h fun ⟨h1, h2⟩ => by
    subst h1; subst h2; exact ho e he hj⟩) id
  into := hb
  po a b := by show z.po _ _ ↔ _; rw [swapAt_inv, swapAt_inv]
  handx := hh
  handy := rfl
  quiet := hq
  noCrash := ⟨fun h => hf (Or.inl h), fun h => hf (Or.inr h)⟩
  kept := hk

/-- The events of `z` are those of `x` in the order of the places `L`, up to the positions they name: a position names
    the event it named, at its new place, or the position after the event itself. -/
structure Placed (x z : Execution) (L : List (Unit × Option Nat)) : Prop where
  perm : L.Perm x.places
  size : z.size = x.size
  dur : z.durRegion = x.durRegion
  at_ : ∀ k p, L[k]? = some p → ∃ i e g, p = ((), some i) ∧ x.event i = some e ∧ z.event k = some (e.recite g) ∧
    ∀ j, e.Refers j → (g j < k ∧ L[g j]? = some ((), some j)) ∨ (j = i + 1 ∧ g j = k + 1)

theorem Ev.recite_recite (g g' : Nat → Nat) (e : Ev) : (e.recite g).recite g' = e.recite fun j => g' (g j) := by
  have two : ∀ a : Option Nat, (a.map g).map g' = a.map fun j => g' (g j) := fun a => Option.map_map _ _ _
  cases e with
  | access h e a d =>
      show Ev.access h { e with rf := (e.rf.map g).map g', base := (e.base.map g).map g' } ((a.map g).map g') d = _
      rw [two, two, two]; rfl
  | send c m ch r a => exact congrArg _ (two a)
  | grant c d h a shp => exact congrArg (fun a => Ev.grant c d h a shp) (two a)
  | crypto c k n p a d nf =>
      show Ev.crypto c k n p ((a.map g).map g') d ((nf.map g).map g') = _
      rw [two, two]; rfl
  | ctEq c a b d fa fb told =>
      show Ev.ctEq c a b d ((fa.map g).map g') ((fb.map g).map g') told = _
      rw [two, two]; rfl
  | _ => rfl

theorem Ev.refers_recite {g : Nat → Nat} {e : Ev} {j : Nat} (h : e.Refers j) : (e.recite g).Refers (g j) := by
  have one : ∀ {a : Option Nat}, a = some j → a.map g = some (g j) := fun h => by rw [h]; rfl
  cases e with
  | access hd e a d => exact h.imp (Or.imp one one) one
  | send c m ch r a => exact one h
  | grant c d hd a shp => exact one h
  | crypto c k n p a d nf => exact h.imp one one
  | ctEq c a b d fa fb told => exact h.imp one one
  | _ => cases h

theorem Ev.recite_id {e : Ev} {g : Nat → Nat} (h : ∀ j, g j = j) : e.recite g = e := by
  have h1 : g = id := funext h
  subst h1
  have one : ∀ a : Option Nat, a.map id = a := fun a => Option.map_id_apply
  cases e with
  | access h e a d =>
      show Ev.access h { e with rf := e.rf.map id, base := e.base.map id } (a.map id) d = _
      rw [one, one, one]
  | send c m ch r a => exact congrArg _ (one a)
  | grant c d h a shp => exact congrArg (fun a => Ev.grant c d h a shp) (one a)
  | crypto c k n p a d nf =>
      show Ev.crypto c k n p (a.map id) d (nf.map id) = _
      rw [one, one]
  | ctEq c a b d fa fb told =>
      show Ev.ctEq c a b d (fa.map id) (fb.map id) told = _
      rw [one, one]
  | _ => rfl

theorem Placed.start {x : Execution} (hx : x.WellFormed)
    (hn : ∀ k e j, x.event k = some e → e.Refers j → j < k ∨ j = k + 1) : Placed x x x.places where
  perm := .refl _
  size := rfl
  dur := rfl
  at_ k p h := by
    obtain ⟨h1, rfl⟩ := Execution.places_at h
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp ((hx.domain k).mpr h1)
    refine ⟨k, e, id, rfl, he, he.trans (congrArg some (Ev.recite_id fun _ => rfl).symm), fun j hj => ?_⟩
    exact (hn k e j he hj).imp (fun h => ⟨h, Execution.places_get (Nat.lt_trans h h1)⟩) fun h => ⟨h, h⟩

/-- A list with two neighbours exchanged, read at a place. -/
theorem getElem?_exchange {α : Type} (l r : List α) (a b : α) (k : Nat) :
    (l ++ b :: a :: r)[k]? = (l ++ a :: b :: r)[swapAt l.length k]? := by
  by_cases h : k = l.length + 1
  · rw [h, swapAt_new, List.getElem?_append_right (Nat.le_succ _), List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self, show l.length.succ - l.length = 1 by omega]
    rfl
  · by_cases h' : k = l.length
    · rw [h', swapAt_old, List.getElem?_append_right (Nat.le_succ _), List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, show l.length.succ - l.length = 1 by omega]
      rfl
    · rw [swapAt_else h h']
      rcases Nat.lt_or_ge k l.length with h1 | h1
      · rw [List.getElem?_append_left h1, List.getElem?_append_left h1]
      · rw [List.getElem?_append_right h1, List.getElem?_append_right h1]
        obtain ⟨j, hj⟩ : ∃ j, k - l.length = j + 2 := ⟨k - l.length - 2, by omega⟩
        rw [hj]
        rfl

variable {x z : Execution} {l r : List (Unit × Option Nat)} {a b : Unit × Option Nat}

theorem Placed.exchange (P : Placed x z (l ++ a :: b :: r)) (hn : ∀ e, z.event (l.length + 1) = some e →
    ¬ e.Refers l.length) : Placed x (z.exchange l.length) (l ++ b :: a :: r) where
  perm := (List.Perm.append_left l (List.Perm.swap a b r)).trans P.perm
  size := P.size
  dur := P.dur
  at_ k p h := by
    rw [getElem?_exchange] at h
    obtain ⟨i, e, g, h1, h2, h3, h4⟩ := P.at_ _ _ h
    refine ⟨i, e, fun j => cite (swapAt l.length) (swapAt l.length k) (g j), h1, h2, ?_, fun j hj => ?_⟩
    · show (z.event (swapAt l.length k)).map _ = _
      rw [h3]
      exact congrArg some (Ev.recite_recite _ _ _)
    · rcases h4 j hj with ⟨h5, h6⟩ | ⟨h5, h6⟩
      · show (cite (swapAt l.length) (swapAt l.length k) (g j) < k ∧
          (l ++ b :: a :: r)[cite (swapAt l.length) (swapAt l.length k) (g j)]? = _) ∨ _
        rw [Swapped.cite_lt _ h5]
        refine Or.inl ⟨?_, by rw [getElem?_exchange, swapAt_inv]; exact h6⟩
        have h7 := swapAt_lt (o := l.length) h5 fun ⟨h8, h9⟩ => ?_
        · rwa [swapAt_inv] at h7
        · refine hn _ (h9 ▸ h3) ?_
          rw [← h8]
          exact Ev.refers_recite hj
      · refine Or.inr ⟨h5, ?_⟩
        show cite (swapAt l.length) (swapAt l.length k) (g j) = _
        rw [h6]
        show (if _ then _ else _) = _
        rw [if_pos rfl, swapAt_inv]

end Gabbro.Core.Axiomatic
