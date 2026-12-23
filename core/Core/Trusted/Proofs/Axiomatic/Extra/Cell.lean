module

public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBBase
public import Core.Trusted.Proofs.Axiomatic.NoRf
public import Core.Trusted.Proofs.Axiomatic.Extra.Assemble
import Init.Omega
import Mathlib.Tactic.IntervalCases

/-
  A run of one cell: context `0` creates a data cell of one word with the label `lbl` and the layout `ly`, and
  writes data of label `wl` into it through the handle the creation gave it. Whatever the labels and the layout,
  the run keeps the nineteen guarantees of B; with a mismatched label it stores data above its cell, with a layout
  that declares no slot it is untyped, and under a memory limit of zero it is over its limit.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The handle of the cell run. -/
def hC : Handle := ⟨0, 0, true⟩

/-- The write of the cell run, of data of label `wl`. -/
def eW (wl : Nat) : Event := ⟨0, .write, 0, .na, 0, none, 1, 0, wl⟩

/-- The events of the cell run. -/
def cellEvs (lbl wl : Nat) (ly : Nat → Option (Nat × Nat)) : List Ev :=
  [.alloc 0 0 1 0 0 lbl .data 0 0 ly 0, .access hC (eW wl) none 0]

/-- The cell run. -/
def xCell (lbl wl : Nat) (ly : Nat → Option (Nat × Nat)) : Execution := Execution.ofList (cellEvs lbl wl ly) (fun _ => 0)

variable {lbl wl : Nat} {ly : Nat → Option (Nat × Nat)}

/-- Every event of the cell run is one of its two list entries. -/
theorem xCell_cases : ∀ i (e : Ev), (xCell lbl wl ly).event i = some e →
    (i = 0 ∧ e = .alloc 0 0 1 0 0 lbl .data 0 0 ly 0) ∨ (i = 1 ∧ e = .access hC (eW wl) none 0) := by
  intro i e h
  have h' : ([.alloc 0 0 1 0 0 lbl .data 0 0 ly 0, .access hC (eW wl) none 0] : List Ev)[i]? = some e := h
  have hlt : i < 2 := (List.getElem?_eq_some_iff.mp h').1
  interval_cases i
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
    exact Or.inl ⟨rfl, h'.symm⟩
  · simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at h'
    exact Or.inr ⟨rfl, h'.symm⟩

/-- Membership in the cell list is one of the two entries. -/
theorem xCell_mem_cases : ∀ {e : Ev}, e ∈ (cellEvs lbl wl ly) →
    e = .alloc 0 0 1 0 0 lbl .data 0 0 ly 0 ∨ e = .access hC (eW wl) none 0 := by
  intro e he
  simp only [cellEvs, List.mem_cons, List.not_mem_nil, or_false] at he
  exact he

/-- An event of the cell run lies in its list. -/
theorem xCell_mem_of {l : Nat} {e : Ev} (h : (xCell lbl wl ly).event l = some e) : e ∈ (cellEvs lbl wl ly) :=
  List.mem_of_getElem? h

/-- The cell run has no synchronisation. -/
theorem xCell_noSw : ∀ i j, ¬ Sw (xCell lbl wl ly) i j := by
  intro i j h
  rcases h with ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, hw1, hw2⟩ | h | ⟨c, c', d, e, _, hi, hj⟩ |
    ⟨c, c', _shp, hi, hj⟩ |
    ⟨_, ⟨_, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, _, hi, _⟩⟩ | ⟨_, _, _, _, _, _, _, hi, hj, _, _, _, _⟩ |
    ⟨_, _, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _, hi, _, _, _, _, _⟩ | ⟨_, _, _, hp, -⟩ | ⟨_, _, _, hi, _, _⟩ | ⟨_, _, _, _, _, _, hi, _, _, _⟩
  · obtain ⟨hr1, _, _⟩ := hw2
    have hc := xCell_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨rfl, he⟩
    · cases heq
    · cases he
      cases hr1
  · rcases h with ⟨_, ⟨_, _, _, _, hi, _, _⟩ | ⟨_, _, _, _, _, _, hi, _, _⟩ | ⟨_, hi⟩ |
      ⟨_, _, _, _, _, hi, _, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, hi, _⟩ | ⟨hi, _⟩ | ⟨_, _, _, hi, _⟩⟩
    all_goals
      first
        | (have hc := xCell_cases _ _ hi; rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq)
        | (rcases hi with hi | hi <;> (have hc := xCell_cases _ _ hi; rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq))
  · have hc := xCell_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xCell_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xCell_cases _ _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xCell_cases _ _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xCell_cases j _ hj
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xCell_cases _ _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xCell_cases _ _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xCell_cases _ _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

  · have hc := xCell_cases i _ hp.1
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xCell_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xCell_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- Happens-before of the cell run goes forward. -/
theorem xCell_hb : ∀ a b, Hb (xCell lbl wl ly) a b → a < b := ofList_hb_lt xCell_noSw

/-- The cell run is well formed. -/
theorem xCell_wf : (xCell lbl wl ly).WellFormed := ofList_wellFormed _ _ xCell_noSw

/-- Program order of the cell run links allocation to the read. -/
theorem xCell_po01 : (xCell lbl wl ly).po 0 1 := ⟨by omega, _, _, rfl, rfl, rfl, rfl, rfl⟩

/-- The cell run ends no cell and loses no handle. -/
theorem xCell_noEndsLoses : (∀ f base gen, ¬ (xCell lbl wl ly).Ends f base gen) ∧
    (∀ c h l, ¬ (xCell lbl wl ly).Loses c h l) := by
  constructor
  · intro f base gen hE
    simp only [Execution.Ends] at hE
    rcases hE with ⟨c, h, d, shp, heq, _, _⟩ | ⟨c, h, _, heq, _, _⟩ | ⟨c, h, _, heq, _, _⟩ <;>
      rcases xCell_mem_cases (xCell_mem_of heq) with h | h <;> cases h
  · intro c h l hL
    simp only [Execution.Loses] at hL
    rcases hL with ⟨d, a, _, heq⟩ | ⟨d, _, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, _, heq, -, -⟩ | ⟨_, heq⟩ | heq | heq | heq | ⟨_, _, _, heq⟩ | ⟨d, _, heq⟩ <;>
      rcases xCell_mem_cases (xCell_mem_of heq) with h | h <;> cases h

/-- The cell run is spatially safe. -/
theorem xCell_spatial : Spatial (xCell lbl wl ly) := by
  refine ⟨⟨?_, ?_⟩, spatialCompare_ofList _ _ rfl⟩
  · intro i h e a d hi
    have hc := xCell_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨rfl, he⟩
    · cases heq
    · cases he
      refine ⟨?_, ?_, ?_⟩
      · intro _
        rfl
      · show (0 : Nat) < 2 ^ 64
        omega
      · exact ⟨0, 1, 0, lbl, .data, 0, Or.inl ⟨0, 0, _, _, rfl⟩, le_rfl, (by show (0:ℕ) < 1; omega), (by omega), (by show (0 : Nat) + 1 ≤ 2 ^ 64; omega), fun _ h => by cases h⟩
  · intro i h e hi
    rcases xCell_cases i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

/-- The cell run is temporally safe. -/
theorem xCell_temporal : Temporal (xCell lbl wl ly) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩⟩
  · intro i ev c h hi hu
    have hc := xCell_cases i _ hi
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, he⟩
    · exact (hu : False).elim
    · cases he
      have hu' : h = hC ∧ ((eW wl)).ctx = c := hu
      obtain ⟨hHh, hctx⟩ := hu'
      subst hHh
      subst hctx
      refine Or.inl ⟨?_, ?_⟩
      · exact ⟨0, Hb.po xCell_po01, Or.inl ⟨1, 0, lbl, .data, 0, 0, _, _, rfl, rfl⟩,
          fun l _ _ => xCell_noEndsLoses.2 _ _ _⟩
      · exact ⟨0, 1, 0, lbl, .data, 0, Or.inl ⟨0, 0, _, _, rfl⟩, Hb.po xCell_po01, noCrashBetween_ofList rfl,
          fun f hf => (xCell_noEndsLoses.1 f 0 0 hf).elim⟩
  · intro i c key dest hev
    rcases xCell_cases i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i c key nl v purpose algo dur nf hev
    rcases xCell_cases i _ hev with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro f g base gen hf hg
    exact (xCell_noEndsLoses.1 f base gen hf).elim
  · intro a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2 hca hcb
    rcases hca with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
      rcases hcb with ⟨c', dur', _, _, heq'⟩ | ⟨c', dur', _, _, _, heq'⟩
    all_goals
      have ha0 : a = 0 := by
        have hc := xCell_cases a _ heq
        rcases hc with ⟨h, _⟩ | ⟨_, heq2⟩
        · exact h
        · cases heq2
      have hb0 : b = 0 := by
        have hc := xCell_cases b _ heq'
        rcases hc with ⟨h, _⟩ | ⟨_, heq2⟩
        · exact h
        · cases heq2
      exact ha0.trans hb0.symm

  · intro i l w h e hi _
    rcases xCell_cases i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i l hi
    rcases xCell_cases i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i h e v hi
    rcases xCell_cases i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
  · intro i h e v w hi _
    rcases xCell_cases i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

/-- The cell run is disjoint and race free. -/

theorem xCell_disjointRace : Disjoint (xCell lbl wl ly) ∧ RaceFree (xCell lbl wl ly) := by
  have hsize : ∀ a b s g o l k p, (xCell lbl wl ly).Created a b s g o l k p →
      0 < s ∧ b + s ≤ 2 ^ 64 := by
    intro a b s g o l k p ha
    rcases ha with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
      rcases xCell_cases a _ heq with ⟨_, heq2⟩ | ⟨_, heq2⟩
    · cases heq2
      exact ⟨by omega, by omega⟩
    · cases heq2
    · cases heq2
    · cases heq2
  refine ⟨?_, ?_⟩
  · refine ⟨hsize, ?_⟩
    intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne h1 h2
    rcases ha with ⟨c, dur, _, _, heq⟩ | ⟨c, dur, _, _, _, heq⟩ <;>
      rcases hb with ⟨c', dur', _, _, heq'⟩ | ⟨c', dur', _, _, _, heq'⟩
    all_goals
      have ha0 : a = 0 := by
        have hc := xCell_cases a _ heq
        rcases hc with ⟨h, _⟩ | ⟨_, heq2⟩
        · exact h
        · cases heq2
      have hb0 : b = 0 := by
        have hc := xCell_cases b _ heq'
        rcases hc with ⟨h, _⟩ | ⟨_, heq2⟩
        · exact h
        · cases heq2
      exact absurd (ha0.trans hb0.symm) hne
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj hctx hlo hwr hat
      have hi1 : i = 1 := by
        have hc := xCell_cases i _ hi
        rcases hc with ⟨_, heq⟩ | ⟨h, _⟩
        · cases heq
        · exact h
      have hj1 : j = 1 := by
        have hc := xCell_cases j _ hj
        rcases hc with ⟨_, heq⟩ | ⟨h, _⟩
        · cases heq
        · exact h
      subst hi1
      subst hj1
      rw [hj] at hi
      simp only [Option.some.injEq, Ev.access.injEq] at hi
      have he12 : e2 = e1 := hi.2.1
      rw [he12] at hctx
      exact (hctx rfl).elim
    · intro i j h e a d l w hh ee _ hdrain _ _ _
      rcases xCell_cases j _ hdrain with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
    · intro i j l w hh ee h e a d hdrain _ _ _
      rcases xCell_cases i _ hdrain with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
    · intro i j h e a d h' e' v w hi hj _ _ _
      rcases xCell_cases i _ hi with ⟨_, heq⟩ | ⟨rfl, heq⟩
      · cases heq
      · cases heq
        rcases xCell_cases j _ hj with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq
    · intro i j h' e' v w h e a d hi _ _ _ _
      rcases xCell_cases i _ hi with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ <;> cases heq

/-- The cell run has no pending effects, leaks or grants. -/
theorem xCell_noEffectLeak : Current (xCell lbl wl ly) ∧ NoLeak (xCell lbl wl ly) ∧ Confined (xCell lbl wl ly) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro i h e a d hi
      have hc := xCell_cases i _ hi
      rcases hc with ⟨rfl, heq⟩ | ⟨rfl, heq⟩
      · cases heq
      · rw [Ev.access.injEq] at heq
        cases heq.2.2.1
    · intro i c m ch r a hi
      have hc := xCell_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d h a shp hi
      have hc := xCell_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i c h shp hi hh
      have hc := xCell_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c l r shp hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        have hc := xCell_cases i _ hi
        rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro w hw hwi
        have hc := xCell_cases i _ hi
        rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d h shp hi hh
      have hc := xCell_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d l r shp hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        have hc := xCell_cases i _ hi
        rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro w hw hwi
        have hc := xCell_cases i _ hi
        rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c₀ c hsx l r shp hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        have hc := xCell_cases i _ hi
        rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
      · intro w hw hwi
        have hc := xCell_cases i _ hi
        rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c d h a shp hi
    have hc := xCell_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
/-- The cell run keeps locks, provenance, phases, time, barriers, jumps and flows. -/
theorem xCell_controlFlow :
    LockDiscipline (xCell lbl wl ly) ∧ AskProvenance (xCell lbl wl ly) ∧ ConstTime (xCell lbl wl ly) (some 0) ∧ NoDownFlow (xCell lbl wl ly) (fun ch => ch) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro i c l rank hi
      have hc := xCell_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c l hi
      have hc := xCell_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro _ _ i c m _ _ hi
    have hc := xCell_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c a b dur _ _ _ _ hi
    have hc := xCell_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c m ch r a hi
    have hc := xCell_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- The cell run keeps secrets, take-back order and budgets. -/
theorem xCell_rest :
    (∀ o : Gabbro.Core.Ref.Ctx → Bool, Erasure (xCell lbl wl ly) o) ∧ BudgetsMet (xCell lbl wl ly) (fun _ => some 0) := by
  refine ⟨?_, ?_⟩
  · intro o
    refine ⟨fun i c d' shp hi => ?_, fun i c d' shp hi => ?_, fun i h hend => ?_, fun i h hend => ?_⟩
    · rcases xCell_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · rcases xCell_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · rcases hend with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩ <;>
        rcases xCell_cases i _ he with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · rcases hend with ⟨c, dur, shp, he⟩ | ⟨c, shp, he⟩ | ⟨c, shp, he⟩ <;>
        rcases xCell_cases i _ he with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · exact ofList_budgetsMet _ 0 0
      (by intro e he
          rcases xCell_mem_cases he with rfl | rfl <;> exact le_rfl)
      (by show (0:ℕ) ≤ 0; omega)

/-- The cell run keeps cryptographic hygiene: it touches no key cell. -/
theorem xCell_crypto : CryptoHygiene (xCell lbl wl ly) := by
  refine ⟨?_, ?_, ?_, ?_, CryptoHygiene.wrapClauses_of_noWrap ?_ ?_ ?_⟩
  · intro i h e a d hi n size owner label purpose hc
    rcases hc with ⟨c, dur, _, _, hn⟩ | ⟨c, dur, _, _, _, hn⟩ <;>
      rcases xCell_cases n _ hn with ⟨_, heq⟩ | ⟨_, heq⟩ <;>
      first | (simp only [Ev.alloc.injEq, reduceCtorEq, and_false, false_and] at heq) | cases heq
  · intro i c key nonce purpose algo d nf hi
    rcases xCell_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c key dest hi
    rcases xCell_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c a b dur fa fb told hct
    constructor <;> intro n size owner label purpose hc
    · rcases xCell_cases i _ hct with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · rcases xCell_cases i _ hct with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c key dest hi
    rcases xCell_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

  · intro i hi
    rcases xCell_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

  · intro i hi
    rcases xCell_cases i _ hi with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- The cell run keeps every one of the nineteen guarantees of B. -/
theorem xCell_guarantees {o : Gabbro.Core.Ref.Ctx → Bool} : ∀ j, j < guaranteeCount →
    (GuaranteeList (xCell lbl wl ly) (fun ch => ch) (some 0) (fun _ => some 0) (fun _ => true) o true)[j]! := by
  intro j hj
  have hj' : j < 19 := hj
  interval_cases j
  · exact xCell_wf
  · exact xCell_spatial
  · exact xCell_temporal
  · exact xCell_disjointRace.1
  · exact xCell_disjointRace.2
  · exact xCell_noEffectLeak.1
  · exact xCell_noEffectLeak.2.1
  · exact xCell_noEffectLeak.2.2
  · exact xCell_controlFlow.1
  · exact xCell_controlFlow.2.1
  · exact xCell_controlFlow.2.2.1
  · exact xCell_controlFlow.2.2.2
  · exact xCell_crypto
  · exact xCell_rest.1 o
  · exact xCell_rest.2
  · exact required_ofList _ _ rfl
  · exact crash_ofList _ _ rfl
  · exact exclusive_ofList _ _ rfl
  · exact readsFromReal_ofList _ _ rfl

end Gabbro.Core.Axiomatic
