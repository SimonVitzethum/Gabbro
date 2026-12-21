module

public import Core.Trusted.Proofs.Axiomatic.Occurs.OccursEvery
import Mathlib.Tactic.IntervalCases


/- The device, drain and flush witness runs occur consistently, and every event occurs,
   split out of `OccursEvery` for size. -/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The event list of the device-write run: an allocation and a device write through its handle. -/
def evsDevW : List Ev :=
  [.alloc 0 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0,
   .devWrite ⟨0, 0, true⟩ ⟨0, .write, 0, .rlx, 0, none, 1, 0, 0⟩]

/-- The device-write run: a device writes through the handle the allocation at `0` gives context `0`. -/
def xDevW : Execution := Execution.ofList evsDevW (fun _ => 0)

/-- Every event of the device-write run is its allocation or its device write. -/
theorem xDevW_cases : ∀ i (e : Ev), xDevW.event i = some e →
    (i = 0 ∧ e = .alloc 0 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0) ∨
    (i = 1 ∧ e = .devWrite ⟨0, 0, true⟩ ⟨0, .write, 0, .rlx, 0, none, 1, 0, 0⟩) := by
  intro i e h
  have h' : evsDevW[i]? = some e := h
  have hlt : i < 2 := (List.getElem?_eq_some_iff.mp h').1
  interval_cases i
  · exact Or.inl ⟨rfl, (Option.some.inj h').symm⟩
  · exact Or.inr ⟨rfl, (Option.some.inj h').symm⟩

/-- The device-write run has no synchronisation. -/
theorem xDevW_noSw : ∀ i j, ¬ Sw xDevW i j := by
  intro i j h
  rcases h with ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, hw1, hw2⟩ | h | ⟨c, c', d, e, _, hi, hj⟩ |
    ⟨c, c', _, hi, hj, _⟩ |
    ⟨hij, hsub⟩ | ⟨_, _, _, _, _, _, _, hi, hj, _, _, hij, _, _, _⟩ |
    ⟨_, _, _, _, _, hi, hj, _, _, hij, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _, _, hi, hj, _, _, hij, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _, hi, hj, _, _, hij, _, _, _⟩ | ⟨_, _, _, hp, hj⟩ | ⟨_, _, _, _, hj, _⟩
  · rcases xDevW_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases h with ⟨_, ⟨_, _, _, _, hi, _, _⟩ | ⟨_, _, _, hi, _⟩ | ⟨_, _, _, _, _, _, hi, _, _⟩ | ⟨_, hi⟩ |
      ⟨_, _, _, _, _, hi, _, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hi, _⟩ | ⟨_, _, _, hi, _⟩ | ⟨hi, _⟩ | ⟨_, _, _, hi, _⟩⟩
    all_goals
      try rcases hi with hi | hi
    all_goals
      rcases xDevW_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xDevW_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xDevW_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases hsub with ⟨_, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, _, hi, _⟩ <;>
      rcases xDevW_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xDevW_cases j _ hj with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xDevW_cases j _ hj with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xDevW_cases j _ hj with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xDevW_cases j _ hj with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xDevW_cases j _ hj with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · rcases xDevW_cases j _ hj with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

theorem xDevW_po01 : xDevW.po 0 1 := ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩

/-- The device-write run ends no cell and loses no handle. -/
theorem xDevW_noEndsLoses : (∀ f base gen, ¬ xDevW.Ends f base gen) ∧
    (∀ c h l, ¬ xDevW.Loses c h l) := by
  constructor
  · intro f base gen hE
    simp only [Execution.Ends] at hE
    rcases hE with ⟨c, h, d, _, heq, _, _⟩ | ⟨c, h, _, heq, _, _⟩ | ⟨c, h, _, heq, _, _⟩ <;>
      rcases xDevW_cases _ _ heq with ⟨_, heq2⟩ | ⟨_, heq2⟩ <;> simp only [reduceCtorEq] at heq2
  · intro c h l hL
    simp only [Execution.Loses] at hL
    rcases hL with ⟨d, a, shp, heq⟩ | ⟨d, shp, heq⟩ | ⟨shp, heq⟩ | ⟨shp, heq⟩ | ⟨h0, shp, heq, -, -⟩ | ⟨shp, heq⟩ | heq | heq | heq | ⟨c0, hs, shp, heq⟩ | ⟨d, shp, heq⟩
    all_goals
      exact (xDevW_cases _ _ heq).elim (fun h => absurd (congrArg Ev.ctorIdx h.2) (by simp only [Ev.ctorIdx]; omega)) (fun h => absurd (congrArg Ev.ctorIdx h.2) (by simp only [Ev.ctorIdx]; omega))

/-- The device-write run is consistent: the allocation gives the handle the device write uses, in
    its generation, inside its extent, at its layout slot, and nothing else happens. -/
theorem xDevW_consistent : Consistent xDevW (some 0) (fun _ => none) (fun _ => true)
    (fun _ => false) true := by
  have hsize : ∀ a b s g o l k p, xDevW.Created a b s g o l k p →
      0 < s ∧ b + s ≤ 2 ^ 64 := by
    intro a b s g o l k p ha
    rcases ha with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩
    · rcases xDevW_cases a _ heq with ⟨_, heq2⟩ | ⟨_, heq2⟩
      · cases heq2
        exact ⟨by omega, by omega⟩
      · cases heq2
    · rcases xDevW_cases a _ heq with ⟨_, heq2⟩ | ⟨_, heq2⟩ <;> cases heq2
  refine ⟨ofList_wellFormed _ _ xDevW_noSw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    required_ofList _ _ ?_, crash_ofList _ _ ?_, exclusive_ofList _ _ ?_,
    readsFromReal_ofList _ _ ?_⟩
  · refine ⟨⟨?_, ?_⟩, spatialCompare_ofList _ _ ?_⟩
    · intro i h e a d hi
      rcases xDevW_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i hh e hi
      rcases xDevW_cases i _ hi with ⟨_, heq⟩ | ⟨rfl, heq⟩
      · cases heq
      · cases heq
        refine ⟨rfl, fun _ => rfl, by show (0 : Nat) < 2 ^ 64; omega, 0, 1, 0, 0, .data, 0,
          Or.inl ⟨0, 0, _, _, rfl⟩, le_rfl, by decide, by decide,
          by show (0 : Nat) + 1 ≤ 2 ^ 64; omega, fun _ h => by cases h⟩
    · simp only [evsDevW, List.all_cons, List.all_nil]
      rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i ev c h hi hu
      rcases xDevW_cases i _ hi with ⟨rfl, rfl⟩ | ⟨rfl, heq⟩
      · exact (hu : False).elim
      · cases heq
        obtain ⟨hHh, hctx⟩ := hu
        subst hHh
        subst hctx
        refine ⟨?_, ?_⟩
        · exact ⟨0, Hb.po xDevW_po01, Or.inl ⟨1, 0, 0, .data, 0, 0, _, _, rfl, rfl⟩,
            fun l _ _ => xDevW_noEndsLoses.2 _ _ _⟩
        · exact ⟨0, 1, 0, 0, .data, 0, Or.inl ⟨0, 0, _, _, rfl⟩, Hb.po xDevW_po01, noCrashBetween_ofList rfl,
            fun f hf => (xDevW_noEndsLoses.1 f 0 0 hf).elim⟩
    · intro i c key dest hev
      rcases xDevW_cases i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
    · intro i c key nl v purpose algo dur nf hev
      rcases xDevW_cases i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
    · intro f g base gen hf _
      exact (xDevW_noEndsLoses.1 f base gen hf).elim
    · intro a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2 hca hcb
      rcases hca with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
        rcases hcb with ⟨c', dur', _, _, heq'⟩ | ⟨c', dur', _, _, _, heq'⟩ <;>
        rcases xDevW_cases a _ heq with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;>
        rcases xDevW_cases b _ heq' with ⟨rfl, heq'⟩ | ⟨rfl, heq'⟩ <;>
        cases heq <;> cases heq' <;> rfl
    · intro i l w h e hi _
      rcases xDevW_cases i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
    · intro i l hi
      rcases xDevW_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i h e v hi
      rcases xDevW_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨hsize, ?_⟩
    intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne _ _
    rcases ha with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
      rcases hb with ⟨c', dur', _, _, heq'⟩ | ⟨c', dur', _, _, _, heq'⟩ <;>
      rcases xDevW_cases a _ heq with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;>
      rcases xDevW_cases b _ heq' with ⟨rfl, heq'⟩ | ⟨rfl, heq'⟩ <;>
      cases heq <;> cases heq' <;> exact absurd rfl hne
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj _ _ _ _
      rcases xDevW_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i j h e a d l w hh ee _ hdrain _ _ _
      rcases xDevW_cases j _ hdrain with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i j l w hh ee h e a d hdrain _ _ _
      rcases xDevW_cases i _ hdrain with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i j h e a d h' e' v w hi _ _ _ _
      rcases xDevW_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i j h' e' v w h e a d hi _ _ _ _
      rcases xDevW_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨?_, ?_, ?_⟩
    · intro i h e a d hi
      rcases xDevW_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c m ch r a hi
      rcases xDevW_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d h a shp hi
      rcases xDevW_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i c h shp hi
      rcases xDevW_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c l r shp hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        rcases xDevW_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro w hw hwi
        rcases xDevW_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d h shp hi
      rcases xDevW_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d l r shp hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        rcases xDevW_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro w hw hwi
        rcases xDevW_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c₀ c hs l r shp hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        rcases xDevW_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro w hw hwi
        rcases xDevW_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c d h a shp hi
    rcases xDevW_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨?_, ?_⟩
    · intro i c l rank hi
      rcases xDevW_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c l hi
      rcases xDevW_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i e a c m hi hc _
    rcases xDevW_cases i _ hi with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hc
  · intro i c a b dur fa fb n hi _
    rcases xDevW_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c m ch r a hi
    rcases xDevW_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · intro i h e a d hi _
      rcases xDevW_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c key nonce purpose algo d nf hi
      rcases xDevW_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c key dest hi
      rcases xDevW_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c a b dur fa fb hi
      rcases xDevW_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c key dest j h e a d hi _ _ _
      rcases xDevW_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c key dest j c' a b dur fa fb hi _ _ _
      rcases xDevW_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c key dest j c' h hi _ _ _
      rcases xDevW_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i hi
      rcases xDevW_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i hi
      rcases xDevW_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨?_, ?_⟩
    · intro i c d' shp hi
      rcases xDevW_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d' shp hi
      rcases xDevW_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro d b hb
    cases hb
  · simp only [evsDevW, List.all_cons, List.all_nil]
    rfl
  · simp only [evsDevW, List.all_cons, List.all_nil]
    rfl
  · simp only [evsDevW, List.all_cons, List.all_nil]
    rfl
  · simp only [evsDevW, List.all_cons, List.all_nil]
    rfl

/-- The event list of the drain run: an allocation, a device write through its handle, a landed
    drain of that write, a second device write, and a drain taking it as the newest. -/
def evsDrainBoth : List Ev :=
  [.alloc 0 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0,
   .devWrite ⟨0, 0, true⟩ ⟨0, .write, 0, .rlx, 0, none, 1, 0, 0⟩,
   .drainDevTo ⟨0, 0, true⟩ ⟨0, .write, 0, .rlx, 0, none, 1, 0, 0⟩ 0,
   .devWrite ⟨0, 0, true⟩ ⟨0, .write, 0, .rlx, 0, none, 1, 0, 0⟩,
   .drainDev 0]

/-- The drain run: a landed drain and a newest drain, each with its queued write present. -/
def xDrainBoth : Execution := Execution.ofList evsDrainBoth (fun _ => 0)

/-- Every event of the drain run is one of its five events. -/
theorem xDrainBoth_cases : ∀ i (e : Ev), xDrainBoth.event i = some e →
    (i = 0 ∧ e = .alloc 0 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0) ∨
    (i = 1 ∧ e = .devWrite ⟨0, 0, true⟩ ⟨0, .write, 0, .rlx, 0, none, 1, 0, 0⟩) ∨
    (i = 2 ∧ e = .drainDevTo ⟨0, 0, true⟩ ⟨0, .write, 0, .rlx, 0, none, 1, 0, 0⟩ 0) ∨
    (i = 3 ∧ e = .devWrite ⟨0, 0, true⟩ ⟨0, .write, 0, .rlx, 0, none, 1, 0, 0⟩) ∨
    (i = 4 ∧ e = .drainDev 0) := by
  intro i e h
  have h' : evsDrainBoth[i]? = some e := h
  have hlt : i < 5 := (List.getElem?_eq_some_iff.mp h').1
  interval_cases i
  · exact Or.inl ⟨rfl, (Option.some.inj h').symm⟩
  · exact Or.inr (Or.inl ⟨rfl, (Option.some.inj h').symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, (Option.some.inj h').symm⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, (Option.some.inj h').symm⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, (Option.some.inj h').symm⟩)))

/-- Synchronisation of the drain run goes forward: its only edges are the queued writes to
    their drains. -/
theorem xDrainBoth_sw : ∀ i j, Sw xDrainBoth i j → i < j := by
  intro i j h
  rcases h with ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, hw1, hw2⟩ | h | ⟨c, c', d, e, _, hi, hj⟩ |
    ⟨c, c', _, hi, hj, _⟩ |
    ⟨hij, hsub⟩ | ⟨_, _, _, _, _, _, _, hi, hj, _, _, hij, _, _, _⟩ |
    ⟨_, _, _, _, _, hi, hj, _, _, hij, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _, _, hi, hj, _, _, hij, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _, hi, hj, _, _, hij, _, _, _⟩ | ⟨_, _, _, hn, -⟩ | ⟨_, _, _, _, _, hpdr⟩
  · rcases xDrainBoth_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;>
      cases heq
  · rcases h with ⟨_, ⟨_, _, _, _, hi, _, _⟩ | ⟨_, _, _, hi, _⟩ | ⟨_, _, _, _, _, _, hi, _, _⟩ | ⟨_, hi⟩ |
      ⟨_, _, _, _, _, hi, _, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hi, _⟩ | ⟨_, _, _, hi, _⟩ |
      ⟨hi, _⟩ | ⟨_, _, _, hi, _⟩⟩
    all_goals
      try rcases hi with hi | hi
    all_goals
      rcases xDrainBoth_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;>
        cases heq
  · rcases xDrainBoth_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;>
      cases heq
  · rcases xDrainBoth_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;>
      cases heq
  · rcases hsub with ⟨_, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, _, hi, _⟩ <;>
      rcases xDrainBoth_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;>
        cases heq
  · exact hij
  · exact hij
  · exact hij
  · exact hij
  · exact hn.2.2.2.1
  · exact hpdr.2.2.2.1

theorem xDrainBoth_po01 : xDrainBoth.po 0 1 := ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩

/-- The drain run ends no cell and loses no handle. -/
theorem xDrainBoth_noEndsLoses : (∀ f base gen, ¬ xDrainBoth.Ends f base gen) ∧
    (∀ c h l, ¬ xDrainBoth.Loses c h l) := by
  constructor
  · intro f base gen hE
    simp only [Execution.Ends] at hE
    rcases hE with ⟨c, h, d, _, heq, _, _⟩ | ⟨c, h, _, heq, _, _⟩ | ⟨c, h, _, heq, _, _⟩ <;>
      rcases xDrainBoth_cases _ _ heq with ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ <;>
        simp only [reduceCtorEq] at heq2
  · intro c h l hL
    simp only [Execution.Loses] at hL
    rcases hL with ⟨d, a, shp, heq⟩ | ⟨d, shp, heq⟩ | ⟨shp, heq⟩ | ⟨shp, heq⟩ |
      ⟨h0, shp, heq, -, -⟩ | ⟨shp, heq⟩ | heq | heq | heq | ⟨c0, hs, shp, heq⟩ | ⟨d, shp, heq⟩
    all_goals
      rcases xDrainBoth_cases _ _ heq with h | h | h | h | h <;>
        exact absurd (congrArg Ev.ctorIdx h.2) (by simp only [Ev.ctorIdx]; omega)

/-- The drain run is consistent: the allocation gives the handle both device writes use, the
    landed drain takes the first and the drain takes the second as newest, and nothing else
    happens. -/
theorem xDrainBoth_consistent : Consistent xDrainBoth (some 0) (fun _ => none) (fun _ => true)
    (fun _ => false) true := by
  have hsize : ∀ a b s g o l k p, xDrainBoth.Created a b s g o l k p →
      0 < s ∧ b + s ≤ 2 ^ 64 := by
    intro a b s g o l k p ha
    rcases ha with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩
    · rcases xDrainBoth_cases a _ heq with ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩
      · cases heq2
        exact ⟨by omega, by omega⟩
      all_goals cases heq2
    · rcases xDrainBoth_cases a _ heq with ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ <;>
        cases heq2
  refine ⟨ofList_wf _ _ xDrainBoth_sw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    required_ofList _ _ ?_, crash_ofList _ _ ?_, exclusive_ofList _ _ ?_,
    readsFromReal_ofList _ _ ?_⟩
  · refine ⟨⟨?_, ?_⟩, spatialCompare_ofList _ _ ?_⟩
    · intro i h e a d hi
      rcases xDrainBoth_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;>
        cases heq
    · intro i hh e hi
      rcases xDrainBoth_cases i _ hi with ⟨_, heq⟩ | ⟨rfl, heq⟩ | ⟨_, heq⟩ | ⟨rfl, heq⟩ | ⟨_, heq⟩
      · cases heq
      · cases heq
        refine ⟨rfl, fun _ => rfl, by show (0 : Nat) < 2 ^ 64; omega, 0, 1, 0, 0, .data, 0,
          Or.inl ⟨0, 0, _, _, rfl⟩, le_rfl, by decide, by decide,
          by show (0 : Nat) + 1 ≤ 2 ^ 64; omega, fun _ h => by cases h⟩
      · cases heq
      · cases heq
        refine ⟨rfl, fun _ => rfl, by show (0 : Nat) < 2 ^ 64; omega, 0, 1, 0, 0, .data, 0,
          Or.inl ⟨0, 0, _, _, rfl⟩, le_rfl, by decide, by decide,
          by show (0 : Nat) + 1 ≤ 2 ^ 64; omega, fun _ h => by cases h⟩
      · cases heq
    · simp only [evsDrainBoth, List.all_cons, List.all_nil]
      rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i ev c h hi hu
      rcases xDrainBoth_cases i _ hi with ⟨rfl, rfl⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩
      · exact (hu : False).elim
      · cases heq
        obtain ⟨hHh, hctx⟩ := hu
        subst hHh
        subst hctx
        refine ⟨?_, ?_⟩
        · exact ⟨0, Hb.po xDrainBoth_po01, Or.inl ⟨1, 0, 0, .data, 0, 0, _, _, rfl, rfl⟩,
            fun l _ _ => xDrainBoth_noEndsLoses.2 _ _ _⟩
        · exact ⟨0, 1, 0, 0, .data, 0, Or.inl ⟨0, 0, _, _, rfl⟩, Hb.po xDrainBoth_po01,
            noCrashBetween_ofList rfl,
            fun f hf => (xDrainBoth_noEndsLoses.1 f 0 0 hf).elim⟩
      · cases heq
        exact (hu : False).elim
      · cases heq
        obtain ⟨hHh, hctx⟩ := hu
        subst hHh
        subst hctx
        refine ⟨?_, ?_⟩
        · exact ⟨0, Hb.po (ofList_po_mk _ _ _ _ _ _ (by omega) rfl rfl rfl rfl rfl),
            Or.inl ⟨1, 0, 0, .data, 0, 0, _, _, rfl, rfl⟩,
            fun l _ _ => xDrainBoth_noEndsLoses.2 _ _ _⟩
        · exact ⟨0, 1, 0, 0, .data, 0, Or.inl ⟨0, 0, _, _, rfl⟩,
            Hb.po (ofList_po_mk _ _ _ _ _ _ (by omega) rfl rfl rfl rfl rfl),
            noCrashBetween_ofList rfl,
            fun f hf => (xDrainBoth_noEndsLoses.1 f 0 0 hf).elim⟩
      · cases heq
        exact (hu : False).elim
    · intro i c key dest hev
      rcases xDrainBoth_cases i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;>
        cases heq
    · intro i c key nl v purpose algo dur nf hev
      rcases xDrainBoth_cases i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;>
        cases heq
    · intro f g base gen hf _
      exact (xDrainBoth_noEndsLoses.1 f base gen hf).elim
    · intro a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2 hca hcb
      rcases hca with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
        rcases hcb with ⟨c', dur', _, _, heq'⟩ | ⟨c', dur', _, _, _, heq'⟩ <;>
        rcases xDrainBoth_cases a _ heq with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;>
        rcases xDrainBoth_cases b _ heq' with ⟨rfl, heq'⟩ | ⟨rfl, heq'⟩ | ⟨rfl, heq'⟩ | ⟨rfl, heq'⟩ |
          ⟨rfl, heq'⟩ <;>
        cases heq <;> cases heq' <;> rfl
    · intro i l w h e hi hn
      rcases xDrainBoth_cases i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩
      · cases heq
      · cases heq
      · cases heq
      · cases heq
      · cases heq
        obtain ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ :=
          xDrainBoth_cases w _ hn.1
        · cases heq
        · cases heq
          refine ⟨?_, ?_, ?_⟩
          · exact ⟨0, 1, 0, 0, .data, 0, Or.inl ⟨0, 0, _, _, rfl⟩, Hb.po xDrainBoth_po01,
              noCrashBetween_ofList rfl,
              fun f hf => (xDrainBoth_noEndsLoses.1 f 0 0 hf).elim⟩
          · rintro ⟨f, -, hf⟩
            exact (xDrainBoth_noEndsLoses.1 f 0 0 hf).elim
          · rintro ⟨k, -, -, hk, -⟩
            exact xDrainBoth_noEndsLoses.2 _ _ _ hk
        · cases heq
        · cases heq
          refine ⟨?_, ?_, ?_⟩
          · exact ⟨0, 1, 0, 0, .data, 0, Or.inl ⟨0, 0, _, _, rfl⟩,
              Hb.po (ofList_po_mk _ _ _ _ _ _ (by omega) rfl rfl rfl rfl rfl),
              noCrashBetween_ofList rfl,
              fun f hf => (xDrainBoth_noEndsLoses.1 f 0 0 hf).elim⟩
          · rintro ⟨f, -, hf⟩
            exact (xDrainBoth_noEndsLoses.1 f 0 0 hf).elim
          · rintro ⟨k, -, -, hk, -⟩
            exact xDrainBoth_noEndsLoses.2 _ _ _ hk
        · cases heq
    · intro i l hi
      rcases xDrainBoth_cases i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩
      · cases heq
      · cases heq
      · cases heq
      · cases heq
      · cases heq
        refine ⟨3, ⟨0, 0, true⟩, ⟨0, .write, 0, .rlx, 0, none, 1, 0, 0⟩, rfl, rfl, rfl,
          by omega, ?_, ?_, ?_, ?_, ?_⟩
        · intro w' h' e' hw1 hw2 hev' _
          rcases xDrainBoth_cases w' _ hev' with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
            ⟨rfl, heq⟩ <;>
            cases heq
          all_goals exact absurd hw1 (by omega)
        · intro k hk1 hk2 hkEv
          rcases xDrainBoth_cases k _ hkEv with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
            ⟨rfl, heq⟩ <;>
            cases heq
          all_goals omega
        · intro k hk1 hk2 hkEv
          rcases xDrainBoth_cases k _ hkEv with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
            ⟨rfl, heq⟩ <;>
            cases heq
          all_goals omega
        · intro k hk1 hk2 d hkEv
          rcases xDrainBoth_cases k _ hkEv with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ |
            ⟨rfl, heq⟩ <;>
            cases heq
          all_goals omega
        · intro k hk1 hk2 h' e' v'
          exact (by omega : False).elim
    · intro i h e v hi
      rcases xDrainBoth_cases i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩
      · cases heq
      · cases heq
      · cases heq
        refine ⟨1, rfl, rfl, rfl, by omega, ?_⟩
        intro k hk1 hk2
        exact (by omega : False).elim
      · cases heq
      · cases heq
  · refine ⟨hsize, ?_⟩
    intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne _ _
    rcases ha with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
      rcases hb with ⟨c', dur', _, _, heq'⟩ | ⟨c', dur', _, _, _, heq'⟩ <;>
      rcases xDrainBoth_cases a _ heq with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;>
      rcases xDrainBoth_cases b _ heq' with ⟨rfl, heq'⟩ | ⟨rfl, heq'⟩ | ⟨rfl, heq'⟩ | ⟨rfl, heq'⟩ |
        ⟨rfl, heq'⟩ <;>
      cases heq <;> cases heq' <;> exact absurd rfl hne
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj _ _ _ _
      rcases xDrainBoth_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;>
        cases heq
    · intro i j h e a d l w hh ee hi hdrain _ _ _
      rcases xDrainBoth_cases j _ hdrain with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
      all_goals cases heq
      rcases xDrainBoth_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;>
        cases heq
    · intro i j l w hh ee h e a d hdrain hj _ _ _
      rcases xDrainBoth_cases i _ hdrain with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
      all_goals cases heq
      rcases xDrainBoth_cases j _ hj with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;>
        cases heq
    · intro i j h e a d h' e' v w hi _ _ _ _
      rcases xDrainBoth_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;>
        cases heq
    · intro i j h' e' v w h e a d hi hj _ _ _
      rcases xDrainBoth_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩
      all_goals cases heq
      rcases xDrainBoth_cases j _ hj with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;>
        cases heq
  · refine ⟨?_, ?_, ?_⟩
    · intro i h e a d hi
      rcases xDrainBoth_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;>
        cases heq
    · intro i c m ch r a hi
      rcases xDrainBoth_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;>
        cases heq
    · intro i c d h a shp hi
      rcases xDrainBoth_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;>
        cases heq
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i c h shp hi
      rcases xDrainBoth_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;>
        cases heq
    · intro i c l r shp hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        rcases xDrainBoth_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;>
          cases heq
      · intro w hw hwi
        rcases xDrainBoth_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;>
          cases heq
    · intro i c d h shp hi
      rcases xDrainBoth_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;>
        cases heq
    · intro i c d l r shp hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        rcases xDrainBoth_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;>
          cases heq
      · intro w hw hwi
        rcases xDrainBoth_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;>
          cases heq
    · intro i c₀ c hs l r shp hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        rcases xDrainBoth_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;>
          cases heq
      · intro w hw hwi
        rcases xDrainBoth_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;>
          cases heq
  · intro i c d h a shp hi
    rcases xDrainBoth_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;>
      cases heq
  · refine ⟨?_, ?_⟩
    · intro i c l rank hi
      rcases xDrainBoth_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;>
        cases heq
    · intro i c l hi
      rcases xDrainBoth_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;>
        cases heq
  · intro i e a c m hi hc _
    rcases xDrainBoth_cases i _ hi with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      cases hc
  · intro i c a b dur fa fb n hi _
    rcases xDrainBoth_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;>
      cases heq
  · intro i c m ch r a hi
    rcases xDrainBoth_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;>
      cases heq
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · intro i h e a d hi _
      rcases xDrainBoth_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;>
        cases heq
    · intro i c key nonce purpose algo d nf hi
      rcases xDrainBoth_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;>
        cases heq
    · intro i c key dest hi
      rcases xDrainBoth_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;>
        cases heq
    · intro i c a b dur fa fb hi
      rcases xDrainBoth_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;>
        cases heq
    · intro i c key dest j h e a d hi _ _ _
      rcases xDrainBoth_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;>
        cases heq
    · intro i c key dest j c' a b dur fa fb hi _ _ _
      rcases xDrainBoth_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;>
        cases heq
    · intro i c key dest j c' h hi _ _ _
      rcases xDrainBoth_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;>
        cases heq
    · intro i hi
      rcases xDrainBoth_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;>
        cases heq
    · intro i hi
      rcases xDrainBoth_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;>
        cases heq
  · refine ⟨?_, ?_⟩
    · intro i c d' shp hi
      rcases xDrainBoth_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;>
        cases heq
    · intro i c d' shp hi
      rcases xDrainBoth_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;>
        cases heq
  · intro d b hb
    cases hb
  · simp only [evsDrainBoth, List.all_cons, List.all_nil]
    rfl
  · simp only [evsDrainBoth, List.all_cons, List.all_nil]
    rfl
  · simp only [evsDrainBoth, List.all_cons, List.all_nil]
    rfl
  · simp only [evsDrainBoth, List.all_cons, List.all_nil]
    rfl

/-- The one-event run of a translation-cache flush. -/
def xFlush : Execution := Execution.ofList [.flushDev 0 0 0] (fun _ => 0)

/-- The only event of the flush run is at index `0`. -/
theorem xFlush_cases : ∀ i (e : Ev), xFlush.event i = some e → i = 0 ∧ e = .flushDev 0 0 0 := by
  intro i e h
  have h' : ([.flushDev 0 0 0] : List Ev)[i]? = some e := h
  have hlt : i < 1 := (List.getElem?_eq_some_iff.mp h').1
  have hi0 : i = 0 := by omega
  subst hi0
  simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
  exact ⟨rfl, h'.symm⟩

/-- The flush run is consistent. -/
theorem xFlush_consistent : Consistent xFlush (some 0) (fun _ => none) (fun _ => true)
    (fun _ => false) true :=
  consistent_single_dev _ xFlush_cases (fun c h hu => False.elim hu) rfl
    (by intro k hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (fun h => by cases h) (fun h => by cases h) rfl rfl rfl rfl rfl

/-- The one-event run of an undeclared read. -/
def xUndR : Execution := Execution.ofList [.undRead 0 0] (fun _ => 0)

/-- The only event of the undeclared-read run is at index `0`. -/
theorem xUndR_cases : ∀ i (e : Ev), xUndR.event i = some e → i = 0 ∧ e = .undRead 0 0 := by
  intro i e h
  have h' : ([.undRead 0 0] : List Ev)[i]? = some e := h
  have hlt : i < 1 := (List.getElem?_eq_some_iff.mp h').1
  have hi0 : i = 0 := by omega
  subst hi0
  simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
  exact ⟨rfl, h'.symm⟩

/-- The undeclared-read run is consistent. -/
theorem xUndR_consistent : Consistent xUndR (some 0) (fun _ => none) (fun _ => true)
    (fun _ => false) true :=
  consistent_single_dev _ xUndR_cases (fun c h hu => False.elim hu) rfl
    (by intro k hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (fun h => by cases h) (fun h => by cases h) rfl rfl rfl rfl rfl

/-- The one-event run of an undeclared write. -/
def xUndW : Execution := Execution.ofList [.undWrite 0 0] (fun _ => 0)

/-- The only event of the undeclared-write run is at index `0`. -/
theorem xUndW_cases : ∀ i (e : Ev), xUndW.event i = some e → i = 0 ∧ e = .undWrite 0 0 := by
  intro i e h
  have h' : ([.undWrite 0 0] : List Ev)[i]? = some e := h
  have hlt : i < 1 := (List.getElem?_eq_some_iff.mp h').1
  have hi0 : i = 0 := by omega
  subst hi0
  simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
  exact ⟨rfl, h'.symm⟩

/-- The undeclared-write run is consistent. -/
theorem xUndW_consistent : Consistent xUndW (some 0) (fun _ => none) (fun _ => true)
    (fun _ => false) true :=
  consistent_single_dev _ xUndW_cases (fun c h hu => False.elim hu) rfl
    (by intro k hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (fun h => by cases h) (fun h => by cases h) rfl rfl rfl rfl rfl

/-- The one-event run of an undeclared register setting. -/
def xUndS : Execution := Execution.ofList [.undSet 0 0 0 0 ⟨0, 0, false⟩ 0] (fun _ => 0)

/-- The only event of the undeclared-register run is at index `0`. -/
theorem xUndS_cases : ∀ i (e : Ev), xUndS.event i = some e →
    i = 0 ∧ e = .undSet 0 0 0 0 ⟨0, 0, false⟩ 0 := by
  intro i e h
  have h' : ([.undSet 0 0 0 0 ⟨0, 0, false⟩ 0] : List Ev)[i]? = some e := h
  have hlt : i < 1 := (List.getElem?_eq_some_iff.mp h').1
  have hi0 : i = 0 := by omega
  subst hi0
  simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
  exact ⟨rfl, h'.symm⟩

/-- The undeclared-register run is consistent. -/
theorem xUndS_consistent : Consistent xUndS (some 0) (fun _ => none) (fun _ => true)
    (fun _ => false) true :=
  consistent_single_dev _ xUndS_cases (fun c h hu => False.elim hu) rfl
    (by intro k hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (fun h => by cases h) (fun h => by cases h) rfl rfl rfl rfl rfl

end Gabbro.Core.Axiomatic
