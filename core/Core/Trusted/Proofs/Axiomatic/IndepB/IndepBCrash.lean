module

public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBBase
import Init.Omega
import Mathlib.Tactic.IntervalCases

/-
  Independence of guarantee 13 of machine B (`NonVacuous.GuaranteeList`): crash
  consistency. The witness writes and crashes without an intervening persist; the write
  is spatially and temporally safe.
-/


@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The handle used by the crash run. -/
def hC : Handle := ⟨0, 0, true, 0⟩

/-- The write event used by the crash run. -/
def eWr : Event := ⟨0, .write, 0, .na, 0, none⟩

/-- The event list for crash-consistency independence: allocation, write, crash. -/
def evsC : List Ev := [.alloc 0 0 1 0 0 0 .data 0 0, .access hC eWr none 0, .crash]

/-- The run for crash-consistency independence. -/
def xCrash : Execution := Execution.ofList evsC (fun _ => 0) (fun _ => [])

/-- Every event of the crash run is one of its three list entries. -/
theorem xCrash_cases : ∀ i (e : Ev), xCrash.event i = some e →
    (i = 0 ∧ e = .alloc 0 0 1 0 0 0 .data 0 0) ∨
    (i = 1 ∧ e = .access hC eWr none 0) ∨ (i = 2 ∧ e = .crash) := by
  intro i e h
  have h' : ([.alloc 0 0 1 0 0 0 .data 0 0, .access hC eWr none 0, .crash] : List Ev)[i]? = some e := h
  have hlt : i < 3 := (List.getElem?_eq_some_iff.mp h').1
  interval_cases i
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
    exact Or.inl ⟨rfl, h'.symm⟩
  · simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at h'
    exact Or.inr (Or.inl ⟨rfl, h'.symm⟩)
  · simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at h'
    exact Or.inr (Or.inr ⟨rfl, h'.symm⟩)

/-- Membership in the crash list is one of the three entries. -/
theorem xCrash_mem_cases : ∀ {e : Ev}, e ∈ evsC →
    e = .alloc 0 0 1 0 0 0 .data 0 0 ∨ e = .access hC eWr none 0 ∨ e = .crash := by
  intro e he
  simp only [evsC, List.mem_cons, List.not_mem_nil, or_false] at he
  exact he

/-- An event of the crash run lies in its list. -/
theorem xCrash_mem_of {l : Nat} {e : Ev} (h : xCrash.event l = some e) : e ∈ evsC :=
  List.mem_of_getElem? h

/-- The crash run has no synchronisation. -/
theorem xCrash_noSw : ∀ i j, ¬ Sw xCrash i j := by
  intro i j h
  rcases h with ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, hw1, hw2⟩ | h | ⟨c, c', d, e, hi, hj⟩ |
    ⟨c, c', hi, hj⟩ | ⟨c, c', m, q, hi, hj⟩
  · obtain ⟨hr1, _, _⟩ := hw2
    have hc := xCrash_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨rfl, he⟩ | ⟨_, heq⟩
    · cases heq
    · cases he
      cases hr1
    · cases heq
  · obtain ⟨_, _, _, _, _, hi, _, _⟩ := h
    have hc := xCrash_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xCrash_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xCrash_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xCrash_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- Happens-before of the crash run goes forward. -/
theorem xCrash_hb : ∀ a b, Hb xCrash a b → a < b := ofList_hb_lt xCrash_noSw

/-- The crash run is well formed. -/
theorem xCrash_wf : xCrash.WellFormed := ofList_wellFormed _ _ _ xCrash_noSw

/-- Program order links allocation to the write and the write to the crash. -/
theorem xCrash_po01 : xCrash.po 0 1 := ⟨by omega, _, _, rfl, rfl, rfl⟩

/-- Program order links the write to the crash. -/
theorem xCrash_po12 : xCrash.po 1 2 := ⟨by omega, _, _, rfl, rfl, rfl⟩

/-- The crash run ends no cell. -/
theorem xCrash_noEnds : ∀ f base gen, ¬ xCrash.Ends f base gen := by
  intro f base gen hE
  simp only [Execution.Ends] at hE
  rcases hE with ⟨c, h, d, heq, _, _⟩ | ⟨c, h, heq, _, _⟩ | ⟨c, h, heq, _, _⟩ | ⟨c, h, heq, _, _⟩ <;>
    rcases xCrash_mem_cases (xCrash_mem_of heq) with h | h | h <;> cases h

/-- The crash run gives away no handle except by allocation. -/
theorem xCrash_noLoses : ∀ c h l, ¬ xCrash.Loses c h l := by
  intro c h l hL
  simp only [Execution.Loses] at hL
  rcases hL with ⟨d, a, heq⟩ | ⟨d, heq⟩ | heq | heq | heq | ⟨r, heq⟩ | heq <;>
    rcases xCrash_mem_cases (xCrash_mem_of heq) with h | h | h <;> cases h

/-- The crash run is spatially safe. -/
theorem xCrash_spatial : Spatial xCrash := by
  intro i h e a d hi
  have hc := xCrash_cases i _ hi
  rcases hc with ⟨_, heq⟩ | ⟨rfl, he⟩ | ⟨_, heq⟩
  · cases heq
  · cases he
    constructor
    · intro _
      rfl
    · exact ⟨0, 1, 0, 0, .data, 0, ⟨0, 0, rfl⟩, le_rfl, (by show (0:ℕ) < 1; omega)⟩
  · cases heq

/-- The crash run is temporally safe. -/
theorem xCrash_temporal : Temporal xCrash := by
  refine ⟨?_, ?_, ?_⟩
  · intro i ev c h hi hu
    have hc := xCrash_cases i _ hi
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, he⟩ | ⟨rfl, rfl⟩
    · exact (hu : False).elim
    · cases he
      have hu' : h = hC ∧ (eWr).ctx = c := hu
      obtain ⟨hHh, hctx⟩ := hu'
      subst hHh
      subst hctx
      refine ⟨?_, ?_⟩
      · exact ⟨0, Hb.po xCrash_po01, Or.inl ⟨1, 0, 0, .data, 0, 0, rfl, rfl⟩,
          fun l _ _ => xCrash_noLoses _ _ _⟩
      · exact ⟨0, 1, 0, 0, .data, 0, ⟨0, 0, rfl⟩, Hb.po xCrash_po01,
          fun f hf => (xCrash_noEnds f 0 0 hf).elim⟩
    · exact (hu : False).elim
  · intro f g base gen hf hg
    exact (xCrash_noEnds f base gen hf).elim
  · intro a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2 hca hcb
    obtain ⟨c, dur, heq⟩ := hca
    obtain ⟨c', dur', heq'⟩ := hcb
    have ha0 : a = 0 := by
      have hc := xCrash_cases a _ heq
      rcases hc with ⟨h, _⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩
      · exact h
      · cases heq2
      · cases heq2
    have hb0 : b = 0 := by
      have hc := xCrash_cases b _ heq'
      rcases hc with ⟨h, _⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩
      · exact h
      · cases heq2
      · cases heq2
    exact ha0.trans hb0.symm

/-- The crash run is disjoint and race free. -/
theorem xCrash_disjointRace : Disjoint xCrash ∧ RaceFree xCrash := by
  refine ⟨?_, ?_⟩
  · intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne h1 h2
    obtain ⟨c, dur, heq⟩ := ha
    obtain ⟨c', dur', heq'⟩ := hb
    have ha0 : a = 0 := by
      have hc := xCrash_cases a _ heq
      rcases hc with ⟨h, _⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩
      · exact h
      · cases heq2
      · cases heq2
    have hb0 : b = 0 := by
      have hc := xCrash_cases b _ heq'
      rcases hc with ⟨h, _⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩
      · exact h
      · cases heq2
      · cases heq2
    exact absurd (ha0.trans hb0.symm) hne
  · intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj hctx hlo hwr hat
    have hi1 : i = 1 := by
      have hc := xCrash_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨h, _⟩ | ⟨_, heq⟩
      · cases heq
      · exact h
      · cases heq
    have hj1 : j = 1 := by
      have hc := xCrash_cases j _ hj
      rcases hc with ⟨_, heq⟩ | ⟨h, _⟩ | ⟨_, heq⟩
      · cases heq
      · exact h
      · cases heq
    subst hi1
    subst hj1
    rw [hj] at hi
    simp only [Option.some.injEq, Ev.access.injEq] at hi
    have he12 : e2 = e1 := hi.2.1
    rw [he12] at hctx
    exact (hctx rfl).elim

/-- The crash run has no pending effects, leaks, grants or shrunk rights. -/
theorem xCrash_noEffectLeak : Current xCrash ∧ NoLeak xCrash ∧ Confined xCrash ∧ RightsShrink xCrash := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro i h e a d hi
      have hc := xCrash_cases i _ hi
      rcases hc with ⟨rfl, heq⟩ | ⟨rfl, heq⟩ | ⟨rfl, heq⟩
      · cases heq
      · rw [Ev.access.injEq] at heq
        cases heq.2.2.1
      · cases heq
    · intro i c m ch r a hi
      have hc := xCrash_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d h a hi
      have hc := xCrash_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c h hi hh
    have hc := xCrash_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c d h a hi
    have hc := xCrash_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c h r hi
    have hc := xCrash_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- No context of the crash run is ever inactive. -/
theorem xCrash_active : ActiveOnly xCrash := by
  intro i e hi hin
  obtain ⟨s, hs, hstat, _⟩ := hin
  rcases hstat with h | ⟨k, h⟩ <;>
    (have hc := xCrash_cases s _ h;
     rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq)

/-- The crash run keeps locks, provenance, phases, time, barriers, jumps and flows. -/
theorem xCrash_controlFlow : LockDiscipline xCrash ∧ AskProvenance xCrash ∧ DevicePhase xCrash ∧
    ConstTime xCrash 0 ∧ BarrierComplete xCrash ∧ JumpDeclared xCrash ∧ NoDownFlow xCrash := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro i c l rank hi
      have hc := xCrash_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c l hi
      have hc := xCrash_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c m hi
    have hc := xCrash_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c dev phase hi
    have hc := xCrash_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c a b dur hi
    have hc := xCrash_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨fun i c g _ hi => ?_, fun i c g _ hi => ?_⟩
    all_goals
      have hc := xCrash_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c s hi
    have hc := xCrash_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c m ch r a hi
    have hc := xCrash_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- The crash run keeps hygiene, erasure, take-back order and budgets. -/
theorem xCrash_rest : CryptoHygiene xCrash ∧ Erasure xCrash ∧ TakeBackOrder xCrash ∧
    BudgetsMet xCrash (fun _ => some 8) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro i h e a d hi n size owner label purpose hc
      obtain ⟨c, dur, heq⟩ := hc
      have hcases := xCrash_cases n _ heq
      rcases hcases with ⟨rfl, heq2⟩ | ⟨_, heq2⟩ | ⟨_, heq2⟩
      · simp only [Ev.alloc.injEq, reduceCtorEq, false_and, and_false] at heq2
      · cases heq2
      · cases heq2
    · intro i c key nonce purpose algo d hi
      have hc := xCrash_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c key dest hi
      have hc := xCrash_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c d' hi d hdom n base size gen label kind purpose hcr hlabel hlt
    have hc := xCrash_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c h hi n size owner label kind purpose hcr hlabel
    have hc := xCrash_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · exact ofList_budgetsMet _ 0 8
      (by intro e he
          rcases xCrash_mem_cases he with rfl | rfl | rfl <;> exact le_rfl)
      (by show (0:ℕ) ≤ 8; omega)

/-- The crash run violates crash consistency: the write before the crash was never persisted. -/
theorem xCrash_viol : ¬ CrashConsistent xCrash := by
  intro h
  have hwrites : xCrash.WritesAt 1 0 := ⟨hC, eWr, none, 0, rfl, rfl, rfl⟩
  have hb12 : Hb xCrash 1 2 := Hb.po xCrash_po12
  have hc := h 2 rfl 1 0 hwrites hb12
  obtain ⟨p, c, hh, hp1, _, _, _⟩ := hc
  have hcases := xCrash_cases p _ hp1
  rcases hcases with ⟨_, heq⟩ | ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- Crash consistency is independent: the crash run satisfies every other guarantee. -/
theorem crashConsistent_independent : ∃ x d budget,
    (∀ j, j < guaranteeCount → j ≠ 13 → (GuaranteeList x d budget)[j]!) ∧
    ¬ (GuaranteeList x d budget)[13]! := by
  refine ⟨xCrash, 0, fun _ => some 8, ?_, ?_⟩
  · intro j hj hne
    have hj' : j < 22 := hj
    interval_cases j
    · show xCrash.WellFormed; exact xCrash_wf
    · show Spatial xCrash; exact xCrash_spatial
    · show Temporal xCrash; exact xCrash_temporal
    · show Disjoint xCrash; exact xCrash_disjointRace.1
    · show RaceFree xCrash; exact xCrash_disjointRace.2
    · show Current xCrash; exact xCrash_noEffectLeak.1
    · show NoLeak xCrash; exact xCrash_noEffectLeak.2.1
    · show Confined xCrash; exact xCrash_noEffectLeak.2.2.1
    · show RightsShrink xCrash; exact xCrash_noEffectLeak.2.2.2
    · show LockDiscipline xCrash; exact xCrash_controlFlow.1
    · show AskProvenance xCrash; exact xCrash_controlFlow.2.1
    · show DevicePhase xCrash; exact xCrash_controlFlow.2.2.1
    · show ActiveOnly xCrash; exact xCrash_active
    · exact (hne rfl).elim
    · show ConstTime xCrash 0; exact xCrash_controlFlow.2.2.2.1
    · show BarrierComplete xCrash; exact xCrash_controlFlow.2.2.2.2.1
    · show JumpDeclared xCrash; exact xCrash_controlFlow.2.2.2.2.2.1
    · show NoDownFlow xCrash; exact xCrash_controlFlow.2.2.2.2.2.2
    · show CryptoHygiene xCrash; exact xCrash_rest.1
    · show Erasure xCrash; exact xCrash_rest.2.1
    · show TakeBackOrder xCrash; exact xCrash_rest.2.2.1
    · show BudgetsMet xCrash (fun _ => some 8); exact xCrash_rest.2.2.2
  · show ¬ CrashConsistent xCrash; exact xCrash_viol

end Gabbro.Core.Axiomatic
