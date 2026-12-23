module

public import Core.Trusted.Proofs.Axiomatic.Extra.Lock
public import Core.Trusted.Proofs.Axiomatic.IndepA.IndepACommon
import Mathlib.Tactic.IntervalCases

/-
  Reads-from independence over B with a faithful run: a cell is allocated, written `5`, then read as
  `7` naming the write. The read breaks `ReadsFromReal` alone and keeps `FaithfulB` (its source is
  coherent) and every other leg.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The handle of the reads-from run's cell. -/
def hRf2 : Handle := ⟨0, 0, true⟩

/-- Allocation, a write of `5`, and a read of `7` naming the write. -/
def evsRf2 : List Ev :=
  [.alloc 0 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0,
   .access hRf2 ⟨0, .write, 0, .na, 5, none, 1, 0, 0⟩ none 0,
   .access hRf2 ⟨0, .read, 0, .na, 7, some 1, 1, 0, 0⟩ none 0]

def xRf2 : Execution := Execution.ofList evsRf2 (fun _ => 0)

def PRf2 : BParams := BParams.neutral (some 0) (fun _ => some 0) (fun _ => true)

/-- Every event of the reads-from run is one of its three entries. -/
theorem xRf2_cases : ∀ i (e : Ev), xRf2.event i = some e →
    (i = 0 ∧ e = .alloc 0 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0) ∨
      (i = 1 ∧ e = .access hRf2 ⟨0, .write, 0, .na, 5, none, 1, 0, 0⟩ none 0) ∨
      (i = 2 ∧ e = .access hRf2 ⟨0, .read, 0, .na, 7, some 1, 1, 0, 0⟩ none 0) := by
  intro i e h
  have h' : ([.alloc 0 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0,
      .access hRf2 ⟨0, .write, 0, .na, 5, none, 1, 0, 0⟩ none 0,
      .access hRf2 ⟨0, .read, 0, .na, 7, some 1, 1, 0, 0⟩ none 0] : List Ev)[i]? = some e := h
  have hlt : i < 3 := (List.getElem?_eq_some_iff.mp h').1
  interval_cases i
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
    exact Or.inl ⟨rfl, h'.symm⟩
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h'
    exact Or.inr (Or.inl ⟨rfl, h'.symm⟩)
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h'
    exact Or.inr (Or.inr ⟨rfl, h'.symm⟩)

/-- Membership in the reads-from list is one of its three entries. -/
theorem xRf2_mem_cases : ∀ {e : Ev}, e ∈ evsRf2 →
    e = .alloc 0 0 1 0 0 0 .data 0 0 (fun _ => some (0, 1)) 0 ∨
      e = .access hRf2 ⟨0, .write, 0, .na, 5, none, 1, 0, 0⟩ none 0 ∨
      e = .access hRf2 ⟨0, .read, 0, .na, 7, some 1, 1, 0, 0⟩ none 0 := by
  intro e he
  simp only [evsRf2, List.mem_cons, List.not_mem_nil, or_false] at he
  exact he

/-- The reads-from run has no synchronisation. -/
theorem xRf2_noSw : ∀ i j, ¬ Sw xRf2 i j := by
  intro i j h
  rcases h with ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, hw1, hw2⟩ | h | ⟨c, c', d, e, _, hi, hj⟩ |
    ⟨c, c', _shp, hi, hj⟩ |
    ⟨_, ⟨_, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, _, hi, _⟩⟩ | ⟨_, _, _, _, _, _, _, hi, hj, _, _, _, _⟩ |
    ⟨_, _, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _, hi, _, _, _, _, _⟩ | ⟨_, _, _, hp, -⟩ | ⟨_, _, _, hi, _, _⟩ | ⟨_, _, _, _, _, _, hi, _, _, _⟩
  · obtain ⟨hr1, _, _⟩ := hw2
    have hc := xRf2_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨rfl, he⟩ | ⟨rfl, he⟩
    · cases heq
    · cases he
      cases hr1
    · cases he
      cases hr1
  · rcases h with ⟨_, ⟨_, _, _, _, hi, _, _⟩ | ⟨_, _, _, _, _, _, hi, _, _⟩ | ⟨_, hi⟩ |
      ⟨_, _, _, _, _, hi, _, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, hi, _⟩ | ⟨hi, _⟩ | ⟨_, _, _, hi, _⟩⟩
    all_goals
      solve
        | (have hc := xRf2_cases _ _ hi; rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq)
        | (rcases hi with hi | hi <;> (have hc := xRf2_cases _ _ hi; rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq))
        | (have hc := xRf2_cases _ _ hj; rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq)
  · have hc := xRf2_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xRf2_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xRf2_cases _ _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xRf2_cases _ _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xRf2_cases j _ hj
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xRf2_cases _ _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xRf2_cases _ _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xRf2_cases _ _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xRf2_cases i _ hp.1
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xRf2_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xRf2_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- The reads-from run is well formed. -/
theorem xRf2_wf : xRf2.WellFormed := ofList_wellFormed _ _ xRf2_noSw

/-- Happens-before of the reads-from run goes forward. -/
theorem xRf2_hb : ∀ a b, Hb xRf2 a b → a < b := ofList_hb_lt xRf2_noSw

/-- Program order of the reads-from run links allocation to the write and the write to the read. -/
theorem xRf2_po01 : xRf2.po 0 1 := ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩

theorem xRf2_po02 : xRf2.po 0 2 := ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩

theorem xRf2_po12 : xRf2.po 1 2 := ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩

/-- The reads-from run ends no cell and loses no handle. -/
theorem xRf2_noEndsLoses : (∀ f base gen, ¬ xRf2.Ends f base gen) ∧
    (∀ c h l, ¬ xRf2.Loses c h l) := by
  constructor
  · intro f base gen hE
    simp only [Execution.Ends] at hE
    rcases hE with ⟨c, h, d, shp, heq, _, _⟩ | ⟨c, h, _, heq, _, _⟩ | ⟨c, h, _, heq, _, _⟩ <;>
      rcases xRf2_mem_cases (List.mem_of_getElem? heq) with h | h | h <;> cases h
  · intro c h l hL
    simp only [Execution.Loses] at hL
    rcases hL with ⟨d, a, _, heq⟩ | ⟨d, _, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, _, heq, -, -⟩ | ⟨_, heq⟩ | heq | heq | heq | ⟨_, _, _, heq⟩ | ⟨d, _, heq⟩ <;>
      rcases xRf2_mem_cases (List.mem_of_getElem? heq) with h | h | h <;> cases h

/-- The reads-from run is faithful: its read names the write coherently, and no update surely survives. -/
theorem xRf2_faithful : FaithfulB xRf2 := by
  refine ⟨fun j h e a d hj hk hr => ?_, fun j h e a d w hj hw => ?_⟩
  · rcases xRf2_cases j _ hj with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩
    · cases heq
    · cases heq
      cases hk
    · cases heq
      cases hr
  · rcases xRf2_cases j _ hj with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩
    · cases heq
    · cases heq
      cases hw
    · cases heq
      cases hw
      refine ⟨fun k hk _ _ => ?_, fun u hu hb1 hb2 => ?_⟩
      · rcases hk with hk | hk <;>
          (rcases xRf2_cases k _ hk with ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ <;> cases heq2)
      · intro hsurv
        have h1lt : 1 < u := xRf2_hb 1 u hb1
        have h2lt : u < 2 := xRf2_hb u 2 hb2
        omega

/-- The reads-from run keeps every one of the nineteen guarantees of B but reads-from. -/
theorem xRf2_independent_core :
    (∀ j, j < guaranteeCount → j ≠ 18 → (GuaranteeList xRf2 (fun ch => ch) (some 0) (fun _ => some 0) (fun _ => true)
      (fun _ => false) true)[j]!) ∧
    ¬ (GuaranteeList xRf2 (fun ch => ch) (some 0) (fun _ => some 0) (fun _ => true) (fun _ => false) true)[18]! := by
  refine ⟨?_, ?_⟩
  · intro j hj hne
    have hj' : j < 19 := hj
    have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨
        j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 := by omega
    rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    · show xRf2.WellFormed
      exact xRf2_wf
    · show Spatial xRf2
      refine ⟨⟨?_, ?_⟩, spatialCompare_ofList _ _ rfl⟩
      · intro i h e a d hi
        rcases xRf2_cases i _ hi with ⟨_, heq⟩ | ⟨rfl, he⟩ | ⟨rfl, he⟩
        · cases heq
        · cases he
          refine ⟨?_, ?_, ?_⟩
          · intro _
            rfl
          · show (0 : Nat) < 2 ^ 64
            omega
          · exact ⟨0, 1, 0, 0, .data, 0, Or.inl ⟨0, 0, _, _, rfl⟩, le_rfl,
              (by show (0 : Nat) < 0 + 1; omega), (by show (0 : Nat) < 1; omega),
              (by show (0 : Nat) + 1 ≤ 2 ^ 64; omega), fun _ h => by cases h⟩
        · cases he
          refine ⟨?_, ?_, ?_⟩
          · intro hw
            cases hw
          · show (0 : Nat) < 2 ^ 64
            omega
          · exact ⟨0, 1, 0, 0, .data, 0, Or.inl ⟨0, 0, _, _, rfl⟩, le_rfl,
              (by show (0 : Nat) < 0 + 1; omega), (by show (0 : Nat) < 2; omega),
              (by show (0 : Nat) + 1 ≤ 2 ^ 64; omega), fun _ h => by cases h⟩
      · intro i h e hi
        rcases xRf2_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · show Temporal xRf2
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i ev c h hi hu
        rcases xRf2_cases i _ hi with ⟨_, rfl⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩
        · exact (hu : False).elim
        · cases heq
          obtain ⟨rfl, rfl⟩ := hu
          refine Or.inl ?_
          exact ⟨⟨0, Hb.po xRf2_po01, Or.inl ⟨1, 0, 0, .data, 0, 0, _, _, rfl, rfl⟩,
            fun l _ _ => xRf2_noEndsLoses.2 _ _ _⟩,
            ⟨0, 1, 0, 0, .data, 0, Or.inl ⟨0, 0, _, _, rfl⟩, Hb.po xRf2_po01,
              noCrashBetween_ofList rfl, fun f hf => (xRf2_noEndsLoses.1 f 0 0 hf).elim⟩⟩
        · cases heq
          obtain ⟨rfl, rfl⟩ := hu
          refine Or.inl ?_
          exact ⟨⟨0, Hb.po xRf2_po02, Or.inl ⟨1, 0, 0, .data, 0, 0, _, _, rfl, rfl⟩,
            fun l _ _ => xRf2_noEndsLoses.2 _ _ _⟩,
            ⟨0, 1, 0, 0, .data, 0, Or.inl ⟨0, 0, _, _, rfl⟩, Hb.po xRf2_po02,
              noCrashBetween_ofList rfl, fun f hf => (xRf2_noEndsLoses.1 f 0 0 hf).elim⟩⟩
      · intro i c key dest hi
        rcases xRf2_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro i c key nl v purpose algo dur nf hi
        rcases xRf2_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro f g base gen hf _
        rcases hf with ⟨c, h, d, shp, heq, _, _⟩ | ⟨c, h, _, heq, _, _⟩ | ⟨c, h, _, heq, _, _⟩ <;>
          (rcases xRf2_cases _ _ heq with ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ <;> cases heq2)
      · intro a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2 hca hcb
        have ha0 : a = 0 := by
          rcases hca with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
            rcases xRf2_cases a _ heq with ⟨h, _⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ <;>
            first | exact h | cases heq2
        have hb0 : b = 0 := by
          rcases hcb with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
            rcases xRf2_cases b _ heq with ⟨h, _⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ <;>
            first | exact h | cases heq2
        exact ha0.trans hb0.symm
      · intro i l w h e hi _
        rcases xRf2_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro i l hi
        rcases xRf2_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro i h e v hi
        rcases xRf2_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro i h e v w hi _
        rcases xRf2_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · show Disjoint xRf2
      refine ⟨?_, ?_⟩
      · intro a b s g o l k p ha
        rcases ha with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
          rcases xRf2_cases a _ heq with ⟨_, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩ <;> cases heq2 <;>
          exact ⟨by omega, by omega⟩
      · intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne h1 h2
        rcases ha with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
          rcases hb with ⟨c', dur', _, _, heq'⟩ | ⟨c', dur', _, _, _, heq'⟩
        all_goals
          have ha0 : a = 0 := by
            have hc := xRf2_cases a _ heq
            rcases hc with ⟨h, _⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩
            · exact h
            · cases heq2
            · cases heq2
          have hb0 : b = 0 := by
            have hc := xRf2_cases b _ heq'
            rcases hc with ⟨h, _⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩
            · exact h
            · cases heq2
            · cases heq2
          exact absurd (ha0.trans hb0.symm) hne
    · show RaceFree xRf2
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj hctx hlo hwr hat
        rcases xRf2_cases i _ hi with ⟨_, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩
        · cases heq
        · cases heq
          rcases xRf2_cases j _ hj with ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩
          · cases heq2
          · cases heq2
            exact (hctx rfl).elim
          · cases heq2
            exact (hctx rfl).elim
        · cases heq
          rcases xRf2_cases j _ hj with ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩ | ⟨rfl, heq2⟩
          · cases heq2
          · cases heq2
            exact (hctx rfl).elim
          · cases heq2
            exact (hctx rfl).elim
      · intro i j h e a d l w hh ee _ hdrain _ _ _
        rcases xRf2_cases j _ hdrain with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro i j l w hh ee h e a d hdrain _ _ _
        rcases xRf2_cases i _ hdrain with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro i j h e a d h' e' v w _ hdrain _ _
        rcases xRf2_cases j _ hdrain with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro i j h' e' v w h e a d hdrain _ _ _
        rcases xRf2_cases i _ hdrain with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · show Current xRf2
      refine ⟨fun i h e a d hi => ?_, fun i c m ch r a hi => ?_, fun i c d h a shp hi => ?_⟩ <;>
        (rcases xRf2_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq)
    · show NoLeak xRf2
      refine noLeak_of_held ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro i c h shp hi _
        rcases xRf2_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro i c l r shp hi
        rcases xRf2_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro i c d h shp hi _
        rcases xRf2_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro i c d l r shp hi
        rcases xRf2_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro i c₀ c hs l r shp hi
        rcases xRf2_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · show Confined xRf2
      intro i c d h a shp hi
      rcases xRf2_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · show LockDiscipline xRf2
      refine ⟨fun i c l rank hi => ?_, fun i c l hi => ?_⟩ <;>
        (rcases xRf2_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq)
    · show AskProvenance xRf2
      intro i e a c m he hcite _
      rcases xRf2_cases _ _ he with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hcite
    · show ConstTime xRf2 (some 0)
      intro i c a b dur fa fb told n hi _
      rcases xRf2_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · show NoDownFlow xRf2 (fun ch => ch)
      intro i c m ch r a hi
      rcases xRf2_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · show CryptoHygiene xRf2
      refine ⟨?_, ?_, ?_, ?_, CryptoHygiene.wrapClauses_of_noWrap ?_ ?_ ?_⟩
      · intro i h e a d hi n size owner label purpose hc
        rcases hc with ⟨c, dur, _, _, hn⟩ | ⟨c, dur, _, _, _, hn⟩ <;>
          rcases xRf2_cases n _ hn with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;>
          first | (simp only [Ev.alloc.injEq, reduceCtorEq, and_false, false_and] at heq) | cases heq
      · intro i c key nonce purpose algo d nf hi
        rcases xRf2_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro i c key dest hi
        rcases xRf2_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro i c a b dur fa fb told hct
        rcases xRf2_cases _ _ hct with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro i c key dest hi
        rcases xRf2_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro i hi
        rcases xRf2_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro i hi
        rcases xRf2_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · show Erasure xRf2 (fun _ => false)
      refine ⟨fun i c d' shp hi => ?_, fun i c d' shp hi => ?_, fun i h hi => ?_,
        fun i h hi => ?_⟩
      · rcases xRf2_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · rcases xRf2_cases _ _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · rcases hi with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩ <;>
          (rcases xRf2_cases _ _ he with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq)
      · rcases hi with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩ <;>
          (rcases xRf2_cases _ _ he with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq)
    · show BudgetsMet xRf2 (fun _ => some 0)
      exact ofList_budgetsMet _ 0 0
        (by intro e he
            rcases xRf2_mem_cases he with rfl | rfl | rfl <;> exact le_rfl)
        (by show (0 : Nat) ≤ 0; omega)
    · show Required xRf2
      exact required_ofList _ _ rfl
    · show CrashConsistent xRf2 (fun _ => true) true
      exact crash_ofList _ _ rfl
    · show LockExclusive xRf2
      exact exclusive_ofList _ _ rfl
  · show ¬ ReadsFromReal xRf2
    intro h
    have h2 := h 2 hRf2 ⟨0, .read, 0, .na, 7, some 1, 1, 0, 0⟩ none 0 1 rfl rfl
    rcases h2 with ⟨h', e', a', d', hev, -, -, -, -, hval⟩ | h2 | h2 | h2 | h2 | h2 | h2
    · rcases xRf2_cases 1 _ hev with ⟨hidx, _⟩ | ⟨_, heq⟩ | ⟨hidx, _⟩
      · cases hidx
      · cases heq
        have hv := hval rfl
        cases hv
      · cases hidx
    · have hv := h2.2.2.2 rfl
      cases hv
    · obtain ⟨v, hv, -⟩ := h2
      rcases xRf2_cases 1 _ hv with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · obtain ⟨l', w, hh, e', hev, -⟩ := h2
      rcases xRf2_cases 1 _ hev with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · obtain ⟨h', e', v', w, hev, -⟩ := h2
      rcases xRf2_cases 1 _ hev with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · obtain ⟨c, base, size, gen, owner, label, kind, purpose, d, ly, shp, content, hev, -⟩ := h2
      rcases xRf2_cases 1 _ hev with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · have hv := h2.2.2.2 rfl
      cases hv

/-- The reads-from run keeps every further leg but reads-from. -/
theorem extra_xRf2 : ∀ j, j < 20 →
    (bExtraList xRf2 PRf2).getD j True := by
  exact extra_of_neutral (storesWithinLabel_of rfl) (clausesKept_of rfl) (sharesConfined_of rfl)
    (typed_of rfl) (askOnce_of rfl) (spawnOnce_of rfl rfl rfl) (lockRanked_of rfl)
    (erasesOrdered_of rfl rfl rfl rfl) (crashScoped_noCrash rfl) (switchesDeclared_of rfl)
    (fun _ => outsideCleared_of rfl rfl _) xRf2_faithful (joinEnded_of rfl) (lockFifo_of rfl)
    (preemptSilent_of_noPreempt xRf2_wf rfl)

end Gabbro.Core.Axiomatic
