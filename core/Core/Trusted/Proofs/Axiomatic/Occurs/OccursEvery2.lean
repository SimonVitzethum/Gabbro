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
    ⟨_, _, _, _, _, _, _, hi, hj, _, _, hij, _, _, _⟩ | ⟨_, _, _, hp, hj⟩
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
    cases hL with
    | inl hL => exact (xDevW_cases _ _ hL.2.2.2).elim (fun h => absurd (congrArg Ev.ctorIdx h.2) (by simp only [Ev.ctorIdx]; decide)) (fun h => absurd (congrArg Ev.ctorIdx h.2) (by simp only [Ev.ctorIdx]; decide))
      | inr hL =>
      cases hL with
      | inl hL => exact (xDevW_cases _ _ hL.2.2).elim (fun h => absurd (congrArg Ev.ctorIdx h.2) (by simp only [Ev.ctorIdx]; decide)) (fun h => absurd (congrArg Ev.ctorIdx h.2) (by simp only [Ev.ctorIdx]; decide))
        | inr hL =>
        cases hL with
        | inl hL => exact (xDevW_cases _ _ hL.2).elim (fun h => absurd (congrArg Ev.ctorIdx h.2) (by simp only [Ev.ctorIdx]; decide)) (fun h => absurd (congrArg Ev.ctorIdx h.2) (by simp only [Ev.ctorIdx]; decide))
          | inr hL =>
          cases hL with
          | inl hL => exact (xDevW_cases _ _ hL.2).elim (fun h => absurd (congrArg Ev.ctorIdx h.2) (by simp only [Ev.ctorIdx]; decide)) (fun h => absurd (congrArg Ev.ctorIdx h.2) (by simp only [Ev.ctorIdx]; decide))
            | inr hL =>
            cases hL with
            | inl hL => exact (xDevW_cases _ _ hL.2.2.1).elim (fun h => absurd (congrArg Ev.ctorIdx h.2) (by simp only [Ev.ctorIdx]; decide)) (fun h => absurd (congrArg Ev.ctorIdx h.2) (by simp only [Ev.ctorIdx]; decide))
              | inr hL =>
              cases hL with
              | inl hL => exact (xDevW_cases _ _ hL.2).elim (fun h => absurd (congrArg Ev.ctorIdx h.2) (by simp only [Ev.ctorIdx]; decide)) (fun h => absurd (congrArg Ev.ctorIdx h.2) (by simp only [Ev.ctorIdx]; decide))
                | inr hL =>
                cases hL with
                | inl hL => exact (xDevW_cases _ _ hL).elim (fun h => absurd (congrArg Ev.ctorIdx h.2) (by simp only [Ev.ctorIdx]; decide)) (fun h => absurd (congrArg Ev.ctorIdx h.2) (by simp only [Ev.ctorIdx]; decide))
                  | inr hL =>
                  cases hL with
                  | inl hL => exact (xDevW_cases _ _ hL).elim (fun h => absurd (congrArg Ev.ctorIdx h.2) (by simp only [Ev.ctorIdx]; decide)) (fun h => absurd (congrArg Ev.ctorIdx h.2) (by simp only [Ev.ctorIdx]; decide))
                    | inr hL =>
                    cases hL with
                    | inl hL => exact (xDevW_cases _ _ hL).elim (fun h => absurd (congrArg Ev.ctorIdx h.2) (by simp only [Ev.ctorIdx]; decide)) (fun h => absurd (congrArg Ev.ctorIdx h.2) (by simp only [Ev.ctorIdx]; decide))
                      | inr hL =>
                      cases hL with
                      | inl hL => exact (xDevW_cases _ _ hL.2.2.2).elim (fun h => absurd (congrArg Ev.ctorIdx h.2) (by simp only [Ev.ctorIdx]; decide)) (fun h => absurd (congrArg Ev.ctorIdx h.2) (by simp only [Ev.ctorIdx]; decide))
                        | inr hL =>
                        exact (xDevW_cases _ _ hL.2.2).elim (fun h => absurd (congrArg Ev.ctorIdx h.2) (by simp only [Ev.ctorIdx]; decide)) (fun h => absurd (congrArg Ev.ctorIdx h.2) (by simp only [Ev.ctorIdx]; decide))

/-- The device-write run is consistent: the allocation gives the handle the device write uses, in
    its generation, inside its extent, at its layout slot, and nothing else happens. -/
theorem xDevW_consistent : Consistent xDevW (some 0) (fun _ => none) (fun _ => true)
    (fun _ => false) := by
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
        refine ⟨fun _ => rfl, by show (0 : Nat) < 2 ^ 64; omega, 0, 1, 0, 0, .data, 0,
          Or.inl ⟨0, 0, _, _, rfl⟩, le_rfl, by decide, by decide,
          by show (0 : Nat) + 1 ≤ 2 ^ 64; omega, fun _ h => by cases h⟩
    · simp only [evsDevW, List.all_cons, List.all_nil]
      rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · refine ⟨hsize, ?_⟩
    intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne _ _
    rcases ha with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
      rcases hb with ⟨c', dur', _, _, heq'⟩ | ⟨c', dur', _, _, _, heq'⟩ <;>
      rcases xDevW_cases a _ heq with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;>
      rcases xDevW_cases b _ heq' with ⟨rfl, heq'⟩ | ⟨rfl, heq'⟩ <;>
      cases heq <;> cases heq' <;> exact absurd rfl hne
  · refine ⟨?_, ?_, ?_⟩
    · intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj _ _ _ _
      rcases xDevW_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i j h e a d l w hh ee _ hdrain _ _ _
      rcases xDevW_cases j _ hdrain with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i j l w hh ee h e a d hdrain _ _ _
      rcases xDevW_cases i _ hdrain with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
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
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    · refine ⟨?_, ?_⟩
      · intro i c key dest j c' h hi _ _ _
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

/-- The one-event run of a device drain. -/
def xDrain : Execution := Execution.ofList [.drainDev 0] (fun _ => 0)

/-- The only event of the drain run is at index `0`. -/
theorem xDrain_cases : ∀ i (e : Ev), xDrain.event i = some e → i = 0 ∧ e = .drainDev 0 := by
  intro i e h
  have h' : ([.drainDev 0] : List Ev)[i]? = some e := h
  have hlt : i < 1 := (List.getElem?_eq_some_iff.mp h').1
  have hi0 : i = 0 := by omega
  subst hi0
  simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
  exact ⟨rfl, h'.symm⟩

/-- The drain run is consistent. -/
theorem xDrain_consistent : Consistent xDrain (some 0) (fun _ => none) (fun _ => true)
    (fun _ => false) :=
  consistent_single_dev _ xDrain_cases (fun c h hu => False.elim hu) rfl
    (by intro k hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (fun h => by cases h) rfl rfl rfl rfl rfl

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
    (fun _ => false) :=
  consistent_single_dev _ xFlush_cases (fun c h hu => False.elim hu) rfl
    (by intro k hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (fun h => by cases h) rfl rfl rfl rfl rfl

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
    (fun _ => false) :=
  consistent_single_dev _ xUndR_cases (fun c h hu => False.elim hu) rfl
    (by intro k hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (fun h => by cases h) rfl rfl rfl rfl rfl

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
    (fun _ => false) :=
  consistent_single_dev _ xUndW_cases (fun c h hu => False.elim hu) rfl
    (by intro k hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (fun h => by cases h) rfl rfl rfl rfl rfl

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
    (fun _ => false) :=
  consistent_single_dev _ xUndS_cases (fun c h hu => False.elim hu) rfl
    (by intro k hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (fun h => by cases h) rfl rfl rfl rfl rfl

/-- The one-event run of a copy-out. -/
def xCopyO : Execution := Execution.ofList [.copyOut 0 0] (fun _ => 0)

/-- The only event of the copy-out run is at index `0`. -/
theorem xCopyO_cases : ∀ i (e : Ev), xCopyO.event i = some e → i = 0 ∧ e = .copyOut 0 0 := by
  intro i e h
  have h' : ([.copyOut 0 0] : List Ev)[i]? = some e := h
  have hlt : i < 1 := (List.getElem?_eq_some_iff.mp h').1
  have hi0 : i = 0 := by omega
  subst hi0
  simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
  exact ⟨rfl, h'.symm⟩

/-- The copy-out run is consistent. -/
theorem xCopyO_consistent : Consistent xCopyO (some 0) (fun _ => none) (fun _ => true)
    (fun _ => false) :=
  consistent_single_dev _ xCopyO_cases (fun c h hu => False.elim hu) rfl
    (by intro k hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (fun h => by cases h) rfl rfl rfl rfl rfl

/-- The one-event run of a physical observation. -/
def xPhysO : Execution := Execution.ofList [.physObs 0 0] (fun _ => 0)

/-- The only event of the physical-observation run is at index `0`. -/
theorem xPhysO_cases : ∀ i (e : Ev), xPhysO.event i = some e → i = 0 ∧ e = .physObs 0 0 := by
  intro i e h
  have h' : ([.physObs 0 0] : List Ev)[i]? = some e := h
  have hlt : i < 1 := (List.getElem?_eq_some_iff.mp h').1
  have hi0 : i = 0 := by omega
  subst hi0
  simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
  exact ⟨rfl, h'.symm⟩

/-- The physical-observation run is consistent. -/
theorem xPhysO_consistent : Consistent xPhysO (some 0) (fun _ => none) (fun _ => true)
    (fun _ => false) :=
  consistent_single_dev _ xPhysO_cases (fun c h hu => False.elim hu) rfl
    (by intro k hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (fun h => by cases h) rfl rfl rfl rfl rfl


/-- The one-event run of a wall-clock jump. -/
def xClockJ : Execution := Execution.ofList [.clockJump 0 0] (fun _ => 0)

theorem xClockJ_cases : ∀ i (e : Ev), xClockJ.event i = some e → i = 0 ∧ e = .clockJump 0 0 := by
  intro i e h
  have h' : ([.clockJump 0 0] : List Ev)[i]? = some e := h
  have hlt : i < 1 := (List.getElem?_eq_some_iff.mp h').1
  have hi0 : i = 0 := by omega
  subst hi0
  simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
  exact ⟨rfl, h'.symm⟩

theorem xClockJ_consistent : Consistent xClockJ (some 0) (fun _ => none) (fun _ => true)
    (fun _ => false) :=
  consistent_single_dev _ xClockJ_cases (fun c h hu => False.elim hu) rfl
    (by intro k hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (fun h => by cases h) rfl rfl rfl rfl rfl

/-- The one-event run of a partial device reset. -/
def xReset : Execution := Execution.ofList [.resetDev 0] (fun _ => 0)

theorem xReset_cases : ∀ i (e : Ev), xReset.event i = some e → i = 0 ∧ e = .resetDev 0 := by
  intro i e h
  have h' : ([.resetDev 0] : List Ev)[i]? = some e := h
  have hlt : i < 1 := (List.getElem?_eq_some_iff.mp h').1
  have hi0 : i = 0 := by omega
  subst hi0
  simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
  exact ⟨rfl, h'.symm⟩

theorem xReset_consistent : Consistent xReset (some 0) (fun _ => none) (fun _ => true)
    (fun _ => false) :=
  consistent_single_dev _ xReset_cases (fun c h hu => False.elim hu) rfl
    (by intro k hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    (fun h => by cases h) rfl rfl rfl rfl rfl

/-- The one-event run of an unzeroed allocation. -/
def xFresh : Execution :=
  Execution.ofList [.allocFresh 0 0 1 0 0 0 .data 0 0 (fun _ => none) 0 (fun _ => 0)] (fun _ => 0)

/-- The only event of the unzeroed-allocation run is at index `0`. -/
theorem xFresh_cases : ∀ i (e : Ev), xFresh.event i = some e →
    i = 0 ∧ e = .allocFresh 0 0 1 0 0 0 .data 0 0 (fun _ => none) 0 (fun _ => 0) := by
  intro i e h
  have h' : ([.allocFresh 0 0 1 0 0 0 .data 0 0 (fun _ => none) 0 (fun _ => 0)] : List Ev)[i]? = some e := h
  have hlt : i < 1 := (List.getElem?_eq_some_iff.mp h').1
  have hi0 : i = 0 := by omega
  subst hi0
  simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
  exact ⟨rfl, h'.symm⟩

/-- The unzeroed allocation synchronises with nothing. -/
theorem xFresh_noSw : ∀ i j, ¬ Sw xFresh i j := by
  intro i j h
  rcases h with ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, hw1, hw2⟩ | h | ⟨c, c', d, e, _, hi, hj⟩ |
    ⟨c, c', _shp, hi, hj⟩ |
    ⟨_, ⟨_, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, _, hi, _⟩⟩ | ⟨_, _, _, _, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _, hi, _, _, _, _, _⟩ | ⟨_, _, _, hn, hj⟩
  · rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · rcases h with ⟨_, ⟨_, _, _, _, hi, _, _⟩ | ⟨_, _, _, hi, _⟩ | ⟨_, _, _, _, _, _, hi, _, _⟩ | ⟨_, hi⟩ |
      ⟨_, _, _, _, _, hi, _, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, hi, _⟩ | ⟨hi, _⟩ | ⟨_, _, _, hi, _⟩⟩
    all_goals
      try rcases hi with hi | hi
    all_goals
      rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega

  · rcases xFresh_cases _ _ hn.1 with ⟨rfl, heq⟩ <;> cases heq <;> omega
/-- The unzeroed-allocation run is well formed. -/
theorem xFresh_wf : xFresh.WellFormed := ofList_wellFormed _ _ xFresh_noSw

/-- Spatial safety of the unzeroed-allocation run: it has no access and no comparison. -/
theorem xFresh_spatial : Spatial xFresh := by
  refine ⟨⟨?_, ?_⟩, fun i _ _ _ _ _ _ hi => by
    rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega⟩
  · intro i h e a d hi
    rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i h e hi
    rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega

/-- Temporality of the unzeroed-allocation run: the unzeroed allocation uses no handle, ends no cell and
    creates none. -/
theorem xFresh_temporal : Temporal xFresh := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i ev c h hev huses
    rcases xFresh_cases i ev hev with ⟨_, rfl⟩
    cases huses
  · intro i c key dest hev
    rcases xFresh_cases i _ hev with ⟨rfl, heq⟩ <;> cases heq
  · intro i c key nl v purpose algo dur nf hev
    rcases xFresh_cases i _ hev with ⟨rfl, heq⟩ <;> cases heq
  · intro f g base gen hf hg
    simp only [Execution.Ends] at hf
    rcases hf with ⟨c, h, d, _, heq, _, _⟩ | ⟨c, h, _, heq, _, _⟩ | ⟨c, h, _, heq, _, _⟩ <;>
      rcases xFresh_cases _ _ heq with ⟨_, h2⟩ <;> cases h2
  · intro a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2 hca hcb
    rcases hca with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
      rcases hcb with ⟨c', dur', _, _, heq'⟩ | ⟨c', dur', _, _, _, heq'⟩ <;>
      rcases xFresh_cases a _ heq with ⟨ha0, heq⟩ <;>
      rcases xFresh_cases b _ heq' with ⟨hb0, heq'⟩ <;>
      cases heq <;> cases heq' <;> exact ha0.trans hb0.symm
  · intro i l w hh ee hi _
    rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega

/-- Disjointness of the unzeroed-allocation run: it creates no cell. -/
theorem xFresh_disjoint : Disjoint xFresh := by
  have hsize : ∀ a b s g o l k p, xFresh.Created a b s g o l k p →
      0 < s ∧ b + s ≤ 2 ^ 64 := by
    intro a b s g o l k p ha
    rcases ha with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
      rcases xFresh_cases _ _ heq with ⟨rfl, heq⟩ <;> cases heq <;> exact ⟨by omega, by omega⟩
  refine ⟨hsize, ?_⟩
  intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne h1 h2
  rcases ha with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
    rcases hb with ⟨c', dur', _, _, heq'⟩ | ⟨c', dur', _, _, _, heq'⟩ <;>
    rcases xFresh_cases _ _ heq with ⟨rfl, heq⟩ <;> rcases xFresh_cases _ _ heq' with ⟨rfl, heq'⟩ <;>
    cases heq <;> cases heq' <;> exact absurd rfl hne

/-- Race freedom of the unzeroed-allocation run: it has no access. -/
theorem xFresh_raceFree : RaceFree xFresh := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj hctx hlo hwr hat
    rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i j h e a d l w hh ee hi _ _ _ _
    rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i j l w hh ee h e a d _ hj _ _ _
    rcases xFresh_cases _ _ hj with ⟨_, heq⟩; cases heq

/-- Currency of the unzeroed-allocation run: it has no access, send or grant. -/
theorem xFresh_current : Current xFresh := by
  refine ⟨?_, ?_, ?_⟩
  · intro i h e a d hi
    rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i c m ch r a hi
    rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i c d h a shp hi
    rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega

/-- The unzeroed-allocation run leaks nothing: it ends no context. -/
theorem xFresh_noLeak : NoLeak xFresh := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i c h shp hi _
    rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i c l r shp hi
    refine ⟨?_, ?_⟩
    · intro a ha hai
      rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
    · intro w hw hwi
      rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i c d h shp hi _
    rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i c d l r shp hi
    refine ⟨?_, ?_⟩
    · intro a ha hai
      rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
    · intro w hw hwi
      rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i c₀ c hsx l r shp hi
    refine ⟨?_, ?_⟩
    · intro a ha hai
      rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
    · intro w hw hwi
      rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega

/-- Confinement of the unzeroed-allocation run: it grants nothing. -/
theorem xFresh_confined : Confined xFresh := by
  intro i c d h a shp hi
  rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega

/-- Lock discipline of the unzeroed-allocation run: it acquires and releases no lock. -/
theorem xFresh_lockDiscipline : LockDiscipline xFresh := by
  constructor
  · intro i c l rank hi
    rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i c l hi
    rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega

/-- Answer provenance of the unzeroed-allocation run: the unzeroed allocation cites no answer. -/
theorem xFresh_askProvenance : AskProvenance xFresh := by
  intro i e a c m hi hc _
  rcases xFresh_cases i e hi with ⟨_, rfl⟩
  cases hc

/-- Constant time of the unzeroed-allocation run: it compares nothing. -/
theorem xFresh_constTime : ConstTime xFresh (some 0) := by
  intro i c a b dur fa fb n hi _
  rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega

/-- No downward flow in the unzeroed-allocation run: it sends nothing. -/
theorem xFresh_noDownFlow : NoDownFlow xFresh := by
  intro i c m ch r a hi
  rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega

/-- Cryptographic hygiene of the unzeroed-allocation run: it accesses, encrypts, wraps and compares
    nothing. -/
theorem xFresh_cryptoHygiene : CryptoHygiene xFresh := by
  have hnw : ∀ i c key dest, xFresh.event i ≠ some (.wrap c key dest) := by
    intro i c key dest hi
    rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  refine ⟨?_, ?_, ?_, ?_, CryptoHygiene.wrapClauses_of_noWrap hnw ?_⟩
  · intro i h e a d hi n size owner label purpose hc
    rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i c key nonce purpose algo d nf hi
    rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i c key dest hi
    rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i c a b dur fa fb hct
    rcases xFresh_cases i _ hct with ⟨_, heq⟩; cases heq
  · intro i hi
    rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega

/-- Erasure of the unzeroed-allocation run: it switches no domain. -/
theorem xFresh_erasure : Erasure xFresh (fun _ => false) := by
  refine ⟨fun i c d' shp hi => ?_, fun i c d' shp hi => ?_⟩
  all_goals rcases xFresh_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega

/-- Budgets of the unzeroed-allocation run: its only event takes no time. -/
theorem xFresh_budgetsMet : BudgetsMet xFresh (fun _ => some 0) := by
  intro d b hb is hnodup _ hall
  have hzero : (is.filterMap fun i => (xFresh.event i).map Ev.archDuration).sum = 0 := by
    rw [List.sum_eq_zero_iff_forall_eq_nat]
    intro x hx
    obtain ⟨i, hi, hxi⟩ := List.mem_filterMap.mp hx
    rcases (Option.map_eq_some_iff.mp hxi) with ⟨e, hev, rfl⟩
    rcases xFresh_cases i e hev with ⟨_, rfl⟩
    rfl
  rw [hzero]
  exact Nat.zero_le b

/-- The unzeroed-allocation run is consistent. -/
theorem xFresh_consistent : Consistent xFresh (some 0) (fun _ => some 0) (fun _ => true) (fun _ => false) :=
  ⟨xFresh_wf, xFresh_spatial, xFresh_temporal, xFresh_disjoint, xFresh_raceFree, xFresh_current, xFresh_noLeak,
    xFresh_confined, xFresh_lockDiscipline, xFresh_askProvenance, xFresh_constTime, xFresh_noDownFlow,
    xFresh_cryptoHygiene, xFresh_erasure, xFresh_budgetsMet, required_ofList _ _ rfl, crash_ofList _ _ rfl,
    exclusive_ofList _ _ rfl, readsFromReal_ofList _ _ rfl⟩


/-- The one-event run of a warm restart. -/
def xCrashW : Execution := Execution.ofList [.crashWarm] (fun _ => 0)

/-- The only event of the warm-restart run is at index `0`. -/
theorem xCrashW_cases : ∀ i (e : Ev), xCrashW.event i = some e → i = 0 ∧ e = .crashWarm := by
  intro i e h
  have h' : ([.crashWarm] : List Ev)[i]? = some e := h
  have hlt : i < 1 := (List.getElem?_eq_some_iff.mp h').1
  have hi0 : i = 0 := by omega
  subst hi0
  simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
  exact ⟨rfl, h'.symm⟩

theorem xCrashW_noSw : ∀ i j, ¬ Sw xCrashW i j := by
  intro i j h
  rcases h with ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, hw1, hw2⟩ | h | ⟨c, c', d, e, _, hi, hj⟩ |
    ⟨c, c', _shp, hi, hj⟩ |
    ⟨_, ⟨_, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, _, hi, _⟩⟩ | ⟨_, _, _, _, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _, hi, _, _, _, _, _⟩ | ⟨_, _, _, hn, hj⟩
  · rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · rcases h with ⟨_, ⟨_, _, _, _, hi, _, _⟩ | ⟨_, _, _, hi, _⟩ | ⟨_, _, _, _, _, _, hi, _, _⟩ | ⟨⟨_, hi0⟩, hi⟩ |
      ⟨_, _, _, _, _, hi, _, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, hi, _⟩ | ⟨hi, ⟨_, hj0⟩⟩ | ⟨_, _, _, hi, _⟩⟩
    all_goals
      try rcases hi with hi | hi
    all_goals
      try rcases xCrashW_cases _ _ hi0 with ⟨rfl, heq⟩
    all_goals
      try rcases xCrashW_cases _ _ hj0 with ⟨rfl, heq⟩
    all_goals
      rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega

  · rcases xCrashW_cases _ _ hj with ⟨rfl, heq⟩ <;> cases heq <;>
      rcases xCrashW_cases _ _ hn.1 with ⟨rfl, heq⟩ <;> cases heq
/-- The crashWarm run is well formed. -/
theorem xCrashW_wf : xCrashW.WellFormed := ofList_wellFormed _ _ xCrashW_noSw

/-- Spatial safety of the crashWarm run: it has no access and no comparison. -/
theorem xCrashW_spatial : Spatial xCrashW := by
  refine ⟨⟨?_, ?_⟩, fun i _ _ _ _ _ _ hi => by
    rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega⟩
  · intro i h e a d hi
    rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i h e hi
    rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega

/-- Temporality of the crashWarm run: the crashWarm event uses no handle, ends no cell and
    creates none. -/
theorem xCrashW_temporal : Temporal xCrashW := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i ev c h hev huses
    rcases xCrashW_cases i ev hev with ⟨_, rfl⟩
    cases huses
  · intro i c key dest hev
    rcases xCrashW_cases i _ hev with ⟨rfl, heq⟩ <;> cases heq
  · intro i c key nl v purpose algo dur nf hev
    rcases xCrashW_cases i _ hev with ⟨rfl, heq⟩ <;> cases heq
  · intro f g base gen hf hg
    simp only [Execution.Ends] at hf
    rcases hf with ⟨c, h, d, _, heq, _, _⟩ | ⟨c, h, _, heq, _, _⟩ | ⟨c, h, _, heq, _, _⟩ <;>
      rcases xCrashW_cases _ _ heq with ⟨_, h2⟩ <;> cases h2
  · intro a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2 hca hcb
    rcases hca with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
      rcases xCrashW_cases _ _ heq with ⟨_, heq⟩ <;> cases heq
  · intro i l w hh ee hi _
    rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega

/-- Disjointness of the crashWarm run: it creates no cell. -/
theorem xCrashW_disjoint : Disjoint xCrashW := by
  have hsize : ∀ a b s g o l k p, xCrashW.Created a b s g o l k p →
      0 < s ∧ b + s ≤ 2 ^ 64 := by
    intro a b s g o l k p ha
    rcases ha with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
      rcases xCrashW_cases _ _ heq with ⟨_, heq⟩ <;> cases heq
  refine ⟨hsize, ?_⟩
  intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne h1 h2
  rcases ha with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
    rcases xCrashW_cases _ _ heq with ⟨_, heq⟩ <;> cases heq

/-- Race freedom of the crashWarm run: it has no access. -/
theorem xCrashW_raceFree : RaceFree xCrashW := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj hctx hlo hwr hat
    rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i j h e a d l w hh ee hi _ _ _ _
    rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i j l w hh ee h e a d _ hj _ _ _
    rcases xCrashW_cases _ _ hj with ⟨_, heq⟩; cases heq

/-- Currency of the crashWarm run: it has no access, send or grant. -/
theorem xCrashW_current : Current xCrashW := by
  refine ⟨?_, ?_, ?_⟩
  · intro i h e a d hi
    rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i c m ch r a hi
    rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i c d h a shp hi
    rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega

/-- The crashWarm run leaks nothing: it ends no context. -/
theorem xCrashW_noLeak : NoLeak xCrashW := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i c h shp hi _
    rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i c l r shp hi
    refine ⟨?_, ?_⟩
    · intro a ha hai
      rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
    · intro w hw hwi
      rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i c d h shp hi _
    rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i c d l r shp hi
    refine ⟨?_, ?_⟩
    · intro a ha hai
      rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
    · intro w hw hwi
      rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i c₀ c hsx l r shp hi
    refine ⟨?_, ?_⟩
    · intro a ha hai
      rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
    · intro w hw hwi
      rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega

/-- Confinement of the crashWarm run: it grants nothing. -/
theorem xCrashW_confined : Confined xCrashW := by
  intro i c d h a shp hi
  rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega

/-- Lock discipline of the crashWarm run: it acquires and releases no lock. -/
theorem xCrashW_lockDiscipline : LockDiscipline xCrashW := by
  constructor
  · intro i c l rank hi
    rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i c l hi
    rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega

/-- Answer provenance of the crashWarm run: the crashWarm event cites no answer. -/
theorem xCrashW_askProvenance : AskProvenance xCrashW := by
  intro i e a c m hi hc _
  rcases xCrashW_cases i e hi with ⟨_, rfl⟩
  cases hc

/-- Constant time of the crashWarm run: it compares nothing. -/
theorem xCrashW_constTime : ConstTime xCrashW (some 0) := by
  intro i c a b dur fa fb n hi _
  rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega

/-- No downward flow in the crashWarm run: it sends nothing. -/
theorem xCrashW_noDownFlow : NoDownFlow xCrashW := by
  intro i c m ch r a hi
  rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega

/-- Cryptographic hygiene of the crashWarm run: it accesses, encrypts, wraps and compares
    nothing. -/
theorem xCrashW_cryptoHygiene : CryptoHygiene xCrashW := by
  have hnw : ∀ i c key dest, xCrashW.event i ≠ some (.wrap c key dest) := by
    intro i c key dest hi
    rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  refine ⟨?_, ?_, ?_, ?_, CryptoHygiene.wrapClauses_of_noWrap hnw ?_⟩
  · intro i h e a d hi n size owner label purpose hc
    rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i c key nonce purpose algo d nf hi
    rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i c key dest hi
    rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega
  · intro i c a b dur fa fb hct
    rcases xCrashW_cases i _ hct with ⟨_, heq⟩; cases heq
  · intro i hi
    rcases xCrashW_cases _ _ hi with ⟨rfl, heq⟩ <;> cases heq <;> omega

/-- Erasure of the crashWarm run: it switches no domain. -/
theorem xCrashW_erasure : Erasure xCrashW (fun _ => false) := by
  refine ⟨fun i c d' shp hi => ?_, fun i c d' shp hi => ?_⟩
  all_goals rcases xCrashW_cases _ _ hi with ⟨_, heq⟩ <;> cases heq

/-- Budgets of the crashWarm run: its only event takes no time. -/
theorem xCrashW_budgetsMet : BudgetsMet xCrashW (fun _ => some 0) := by
  intro d b hb is hnodup _ hall
  have hzero : (is.filterMap fun i => (xCrashW.event i).map Ev.archDuration).sum = 0 := by
    rw [List.sum_eq_zero_iff_forall_eq_nat]
    intro x hx
    obtain ⟨i, hi, hxi⟩ := List.mem_filterMap.mp hx
    rcases (Option.map_eq_some_iff.mp hxi) with ⟨e, hev, rfl⟩
    rcases xCrashW_cases i e hev with ⟨_, rfl⟩
    rfl
  rw [hzero]
  exact Nat.zero_le b

/-- The crashWarm run is consistent. -/
theorem xCrashW_consistent : Consistent xCrashW (some 0) (fun _ => some 0) (fun _ => true) (fun _ => false) :=
  ⟨xCrashW_wf, xCrashW_spatial, xCrashW_temporal, xCrashW_disjoint, xCrashW_raceFree, xCrashW_current, xCrashW_noLeak,
    xCrashW_confined, xCrashW_lockDiscipline, xCrashW_askProvenance, xCrashW_constTime, xCrashW_noDownFlow,
    xCrashW_cryptoHygiene, xCrashW_erasure, xCrashW_budgetsMet, required_ofList _ _ rfl, (fun k _ img _ => rfl),
    exclusive_ofList _ _ rfl, readsFromReal_ofList _ _ rfl⟩


/-- Every kind of event except `restore` occurs in a consistent run (see `EveryEventOccurs`). -/
theorem everyEventOccurs : EveryEventOccurs := by
  intro e hre
  cases e with
  | alloc _ _ _ _ _ _ _ _ _ shp => exact ⟨occursX, 0, _, _, _, occursConsistent, 1, _, occursAtAlloc, rfl⟩
  | allocFail _ _ _ _ _ _ _ _ _ _ => exact ⟨xAF, 0, (fun _ => some 0), (fun _ => true), (fun _ => false), xAF_consistent, 0, _, occursAtAllocFail, rfl⟩
  | free _ _ _ shp => exact ⟨occursX, 0, _, _, _, occursConsistent, 20, _, occursAtFree, rfl⟩
  | access _ _ _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 11, _, occursAtAccess, rfl⟩
  | send _ _ _ _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 23, _, occursAtSend, rfl⟩
  | recv _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 26, _, occursAtRecv, rfl⟩
  | grant _ _ _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 14, _, occursAtGrant, rfl⟩
  | quarantine _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 19, _, occursAtQuarantine, rfl⟩
  | endCtx _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 27, _, occursAtEndCtx, rfl⟩
  | fault _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 41, _, occursAtFault, rfl⟩
  | lockWait _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 30, _, occursAtLockWait, rfl⟩
  | touch _ _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 50, _, occursAtTouch, rfl⟩
  | spec _ _ _ _ _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 51, _, occursAtSpec, rfl⟩
  | noise _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 52, _, occursAtNoise, rfl⟩
  | writeBack _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 53, _, occursAtWriteBack, rfl⟩
  | spawn _ _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 25, _, occursAtSpawn, rfl⟩
  | join _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 28, _, occursAtJoin, rfl⟩
  | switchDomain _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 49, _, occursAtSwitchDomain, rfl⟩
  | clockRead _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 31, _, occursAtClockRead, rfl⟩
  | crypto _ _ _ _ _ _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 16, _, occursAtCrypto, rfl⟩
  | wrap _ _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 15, _, occursAtWrap, rfl⟩
  | lockAcquire _ _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 32, _, occursAtLockAcquire, rfl⟩
  | lockRelease _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 33, _, occursAtLockRelease, rfl⟩
  | ask _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 24, _, occursAtAsk, rfl⟩
  | ctEq _ _ _ _ _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 34, _, occursAtCtEq, rfl⟩
  | crash => exact ⟨occursX, 0, _, _, _, occursConsistent, 0, _, occursAtCrash, rfl⟩
  | persist _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 12, _, occursAtPersist, rfl⟩
  | mark _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 39, _, occursAtMark, rfl⟩
  | require _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 40, _, occursAtRequire, rfl⟩
  | protect _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 18, _, occursAtProtect, rfl⟩
  | fence _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 36, _, occursAtFence, rfl⟩
  | revoke _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 21, _, occursAtRevoke, rfl⟩
  | erase _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 13, _, occursAtErase, rfl⟩
  | clause _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 37, _, occursAtClause, rfl⟩
  | share _ _ _ => exact ⟨xShare, 0, _, _, _, xShare_consistent, 1, _, rfl, rfl⟩
  | devWrite _ _ => exact ⟨xDevW, 0, _, _, _, xDevW_consistent, 1, _, rfl, rfl⟩
  | drainDev _ => exact ⟨xDrain, 0, _, _, _, xDrain_consistent, 0, _, rfl, rfl⟩
  | flushDev _ _ _ => exact ⟨xFlush, 0, _, _, _, xFlush_consistent, 0, _, rfl, rfl⟩
  | tick _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 38, _, occursAtTick, rfl⟩
  | glitch _ _ _ _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 54, _, occursAtGlitch, rfl⟩
  | preempt _ _ _ => exact ⟨occursX, 0, _, _, _, occursConsistent, 55, _, occursAtPreempt, rfl⟩
  | undRead _ _ => exact ⟨xUndR, 0, _, _, _, xUndR_consistent, 0, _, rfl, rfl⟩
  | undWrite _ _ => exact ⟨xUndW, 0, _, _, _, xUndW_consistent, 0, _, rfl, rfl⟩
  | undSet _ _ _ _ _ _ => exact ⟨xUndS, 0, _, _, _, xUndS_consistent, 0, _, rfl, rfl⟩
  | copyOut _ _ => exact ⟨xCopyO, 0, _, _, _, xCopyO_consistent, 0, _, rfl, rfl⟩
  | clockJump _ _ => exact ⟨xClockJ, 0, _, _, _, xClockJ_consistent, 0, _, rfl, rfl⟩
  | resetDev _ => exact ⟨xReset, 0, _, _, _, xReset_consistent, 0, _, rfl, rfl⟩
  | allocFresh _ _ _ _ _ _ _ _ _ _ _ _ => exact ⟨xFresh, 0, _, _, _, xFresh_consistent, 0, _, rfl, rfl⟩
  | crashWarm => exact ⟨xCrashW, 0, _, _, _, xCrashW_consistent, 0, _, rfl, rfl⟩
  | physObs _ _ => exact ⟨xPhysO, 0, _, _, _, xPhysO_consistent, 0, _, rfl, rfl⟩
  | restore => exact (hre rfl).elim

/-- Well-formedness with a crash is satisfiable: the occurrence witness is well formed and its first event is a crash. -/
theorem wellFormed_erfuellbar : ∃ x : Execution, x.WellFormed ∧ ∃ k, x.event k = some .crash :=
  ⟨occursX, occursConsistent.wellFormed, 0, occursAtCrash⟩

end Gabbro.Core.Axiomatic

