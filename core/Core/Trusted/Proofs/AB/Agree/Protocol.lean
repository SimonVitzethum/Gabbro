module

public import Core.Trusted.Proofs.AB.Agree.Hold

/-
  Tools for the agreement of A and B on protocols: the sends on a channel and the crashes that B lists in
  happens-before are the readings of the steps of A that send there or crash, in the order of the run.
-/

@[expose] public section

namespace Gabbro.Core.AB

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

variable {dR : Option (Nat × Nat)}

/-- Two increasing lists with the same members are equal. -/
theorem sorted_eq : ∀ l1 l2 : List Nat, l1.Pairwise (· < ·) → l2.Pairwise (· < ·) → (∀ x, x ∈ l1 ↔ x ∈ l2) →
    l1 = l2 := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 _ _ h
    cases l2 with
    | nil => rfl
    | cons b t => exact absurd ((h b).mpr (List.mem_cons.mpr (Or.inl rfl))) (by intro hm; cases hm)
  | cons a t1 ih =>
    intro l2 h1 h2 h
    cases l2 with
    | nil => exact absurd ((h a).mp (List.mem_cons.mpr (Or.inl rfl))) (by intro hm; cases hm)
    | cons b t2 =>
      rw [List.pairwise_cons] at h1 h2
      have hab : a = b := by
        rcases List.mem_cons.mp ((h a).mp (List.mem_cons.mpr (Or.inl rfl))) with e | ha2
        · exact e
        · rcases List.mem_cons.mp ((h b).mpr (List.mem_cons.mpr (Or.inl rfl))) with e | hb1
          · exact e.symm
          · have hlt1 : a < b := h1.1 b hb1
            have hlt2 : b < a := h2.1 a ha2
            omega
      subst hab
      congr 1
      refine ih t2 h1.2 h2.2 (fun x => ⟨fun hx => ?_, fun hx => ?_⟩)
      · rcases List.mem_cons.mp ((h x).mp (List.mem_cons.mpr (Or.inr hx))) with e | e
        · have hlt : a < x := h1.1 x hx
          omega
        · exact e
      · rcases List.mem_cons.mp ((h x).mpr (List.mem_cons.mpr (Or.inr hx))) with e | e
        · have hlt : a < x := h2.1 x hx
          omega
        · exact e

theorem filterMap_of_map_some {β : Type} {F : Nat → Option Ev} {sq : Ev → Option β} :
    ∀ (is : List Nat) (es : List Ev), is.map F = es.map some → es.filterMap sq = is.filterMap fun i => (F i).bind sq := by
  intro is
  induction is with
  | nil =>
    intro es h
    cases es with
    | nil => rfl
    | cons e es' => cases h
  | cons a t ih =>
    intro es h
    cases es with
    | nil => cases h
    | cons e es' =>
      rw [List.map_cons, List.map_cons] at h
      injection h with hFa htl
      simp only [List.filterMap_cons, hFa, Option.bind_some, ih es' htl]

theorem filterMap_range {α : Type} (h : Step → Option α) (run : Run) :
    ∀ n, n ≤ run.length → (run.take n).filterMap h = (List.range n).filterMap fun i => run[i]?.bind h := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    rw [List.take_succ, List.filterMap_append, ih (by omega), List.range_succ, List.filterMap_append]
    congr 1
    rw [filterMap_single]
    show run[n]?.toList.filterMap h = (run[n]?.bind h).toList
    cases run[n]? with
    | none => rfl
    | some r => exact filterMap_single h r

theorem filterMap_eq_range {α : Type} (h : Step → Option α) (run : Run) :
    run.filterMap h = (List.range run.length).filterMap fun i => run[i]?.bind h := by
  have := filterMap_range h run run.length (Nat.le_refl _)
  rwa [List.take_length] at this

theorem filterMap_congr_mem {α β : Type} {f g : α → Option β} :
    ∀ l : List α, (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a t ih =>
    intro h
    rw [List.filterMap_cons, List.filterMap_cons, h a (List.mem_cons.mpr (Or.inl rfl)),
      ih fun x hx => h x (List.mem_cons.mpr (Or.inr hx))]

/-- Whether the event at `i` is a send on channel `ch` or a crash. -/
def chanMember (x : Execution) (ch : Nat) (i : Nat) : Bool :=
  match x.event i with
  | some (.send _ _ ch' _ _) => Nat.beq ch' ch
  | some .crash => true
  | some .crashWarm => true
  | _ => false

theorem chanMember_iff {x : Execution} {ch i : Nat} :
    chanMember x ch i = true ↔ ∃ e, x.event i = some e ∧ ((∃ c m r a, e = .send c m ch r a) ∨ e = .crash ∨ e = .crashWarm) := by
  unfold chanMember
  cases h : x.event i with
  | none => exact ⟨fun h' => (by cases h'), fun ⟨_, he, _⟩ => (by cases he)⟩
  | some e =>
    cases e with
    | send c m ch' r a =>
      constructor
      · intro h'
        exact ⟨_, rfl, Or.inl ⟨c, m, r, a, by rw [Nat.eq_of_beq_eq_true h']⟩⟩
      · rintro ⟨e, he, ⟨c', m', r', a', he'⟩ | he' | he'⟩
        · injection he with he
          subst he
          injection he' with _ _ hch
          rw [hch]
          exact Nat.beq_refl ch
        · injection he with he
          subst he
          cases he'
        · injection he with he
          subst he
          cases he'
    | crash => exact ⟨fun _ => ⟨_, rfl, Or.inr (Or.inl rfl)⟩, fun _ => rfl⟩
    | crashWarm => exact ⟨fun _ => ⟨_, rfl, Or.inr (Or.inr rfl)⟩, fun _ => rfl⟩
    | _ =>
      constructor
      · intro h'
        cases h'
      · rintro ⟨e, he, ⟨c', m', r', a', he'⟩ | he' | he'⟩ <;> (injection he with he; subst he; cases he')

end Gabbro.Core.AB
