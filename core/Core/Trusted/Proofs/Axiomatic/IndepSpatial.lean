module

public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBBase
import Init.Omega
import Mathlib.Tactic.IntervalCases

/-
  Independence of guarantee 1 of machine B (`NonVacuous.GuaranteeList`): spatial
  safety. The witness allocates one cell of size 1 and performs an in-bounds-held,
  live write just outside its extent; every other guarantee holds.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The handle used by the spatial run. -/
def hS : Handle := ⟨0, 0, true, 0⟩

/-- The out-of-bounds write event used by the spatial run. -/
def eOut : Event := ⟨0, .write, 1, .na, 0, none⟩

/-- The event list for spatial independence: allocation, out-of-bounds write. -/
def evsS : List Ev := [.alloc 0 0 1 0 0 0 .data 0 0, .access hS eOut none 0]

/-- The run for spatial independence. -/
def xSpatial : Execution := Execution.ofList evsS (fun _ => 0) (fun _ => [])

/-- Every event of the spatial run is one of its two list entries. -/
theorem xSpatial_cases : ∀ i (e : Ev), xSpatial.event i = some e →
    (i = 0 ∧ e = .alloc 0 0 1 0 0 0 .data 0 0) ∨ (i = 1 ∧ e = .access hS eOut none 0) := by
  intro i e h
  have h' : ([.alloc 0 0 1 0 0 0 .data 0 0, .access hS eOut none 0] : List Ev)[i]? = some e := h
  have hlt : i < 2 := (List.getElem?_eq_some_iff.mp h').1
  interval_cases i
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
    exact Or.inl ⟨rfl, h'.symm⟩
  · simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at h'
    exact Or.inr ⟨rfl, h'.symm⟩

/-- Membership in the spatial list is one of the two entries. -/
theorem xSpatial_mem_cases : ∀ {e : Ev}, e ∈ evsS →
    e = .alloc 0 0 1 0 0 0 .data 0 0 ∨ e = .access hS eOut none 0 := by
  intro e he
  simp only [evsS, List.mem_cons, List.not_mem_nil, or_false] at he
  exact he

/-- An event of the spatial run lies in its list. -/
theorem xSpatial_mem_of {l : Nat} {e : Ev} (h : xSpatial.event l = some e) : e ∈ evsS :=
  List.mem_of_getElem? h

/-- The spatial run has no synchronisation. -/
theorem xSpatial_noSw : ∀ i j, ¬ Sw xSpatial i j := by
  intro i j h
  rcases h with ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, hw1, hw2⟩ | h | ⟨c, c', d, e, hi, hj⟩ |
    ⟨c, c', hi, hj⟩ | ⟨c, c', m, q, hi, hj⟩
  · obtain ⟨hr1, _, _⟩ := hw2
    have hc := xSpatial_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨rfl, he⟩
    · cases heq
    · cases he
      cases hr1
  · obtain ⟨_, _, _, _, _, hi, _, _⟩ := h
    have hc := xSpatial_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xSpatial_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xSpatial_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xSpatial_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- Happens-before of the spatial run goes forward. -/
theorem xSpatial_hb : ∀ a b, Hb xSpatial a b → a < b := ofList_hb_lt xSpatial_noSw

/-- The spatial run is well formed. -/
theorem xSpatial_wf : xSpatial.WellFormed := ofList_wellFormed _ _ _ xSpatial_noSw

/-- Program order links allocation to the write. -/
theorem xSpatial_po01 : xSpatial.po 0 1 := ⟨by omega, _, _, rfl, rfl, rfl⟩

/-- The spatial run ends no cell. -/
theorem xSpatial_noEnds : ∀ f base gen, ¬ xSpatial.Ends f base gen := by
  intro f base gen hE
  simp only [Execution.Ends] at hE
  rcases hE with ⟨c, h, d, heq, _, _⟩ | ⟨c, h, heq, _, _⟩ | ⟨c, h, heq, _, _⟩ | ⟨c, h, heq, _, _⟩ <;>
    rcases xSpatial_mem_cases (xSpatial_mem_of heq) with h | h <;> cases h

/-- The spatial run loses no handle. -/
theorem xSpatial_noLoses : ∀ c h l, ¬ xSpatial.Loses c h l := by
  intro c h l hL
  simp only [Execution.Loses] at hL
  rcases hL with ⟨d, a, heq⟩ | ⟨d, heq⟩ | heq | heq | heq | ⟨r, heq⟩ | heq <;>
    rcases xSpatial_mem_cases (xSpatial_mem_of heq) with h | h <;> cases h

/-- The spatial run gives the handle by allocation. -/
theorem xSpatial_gives : xSpatial.Gives 0 hS 0 :=
  Or.inl ⟨1, 0, 0, .data, 0, 0, rfl, rfl⟩

/-- The spatial run holds the handle at the write. -/
theorem xSpatial_holds : xSpatial.Holds 0 hS 1 :=
  ⟨0, Hb.po xSpatial_po01, xSpatial_gives, fun l _ _ => xSpatial_noLoses _ _ _⟩

/-- The spatial run keeps the cell live at the write. -/
theorem xSpatial_live : xSpatial.LiveAt 1 0 0 :=
  ⟨0, 1, 0, 0, .data, 0, ⟨0, 0, rfl⟩, Hb.po xSpatial_po01,
    fun f hf => (xSpatial_noEnds f 0 0 hf).elim⟩

/-- The spatial run is temporally safe. -/
theorem xSpatial_temporal : Temporal xSpatial := by
  refine ⟨?_, ?_, ?_⟩
  · intro i ev c h hi hu
    have hc := xSpatial_cases i _ hi
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, he⟩
    · exact (hu : False).elim
    · cases he
      have hu' : h = hS ∧ eOut.ctx = c := hu
      obtain ⟨hHh, hctx⟩ := hu'
      subst hHh
      subst hctx
      exact ⟨xSpatial_holds, xSpatial_live⟩
  · intro f g base gen hf hg
    exact (xSpatial_noEnds f base gen hf).elim
  · intro a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2 hca hcb
    obtain ⟨c, dur, heq⟩ := hca
    obtain ⟨c', dur', heq'⟩ := hcb
    have ha0 : a = 0 := by
      have hc := xSpatial_cases a _ heq
      rcases hc with ⟨h, _⟩ | ⟨_, heq2⟩
      · exact h
      · cases heq2
    have hb0 : b = 0 := by
      have hc := xSpatial_cases b _ heq'
      rcases hc with ⟨h, _⟩ | ⟨_, heq2⟩
      · exact h
      · cases heq2
    exact ha0.trans hb0.symm

/-- The spatial run is disjoint and race free. -/
theorem xSpatial_disjointRace : Disjoint xSpatial ∧ RaceFree xSpatial := by
  refine ⟨?_, ?_⟩
  · intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne h1 h2
    obtain ⟨c, dur, heq⟩ := ha
    obtain ⟨c', dur', heq'⟩ := hb
    have ha0 : a = 0 := by
      have hc := xSpatial_cases a _ heq
      rcases hc with ⟨h, _⟩ | ⟨_, heq2⟩
      · exact h
      · cases heq2
    have hb0 : b = 0 := by
      have hc := xSpatial_cases b _ heq'
      rcases hc with ⟨h, _⟩ | ⟨_, heq2⟩
      · exact h
      · cases heq2
    exact absurd (ha0.trans hb0.symm) hne
  · intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj hctx hlo hwr hat
    have hi1 : i = 1 := by
      have hc := xSpatial_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨h, _⟩
      · cases heq
      · exact h
    have hj1 : j = 1 := by
      have hc := xSpatial_cases j _ hj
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

/-- The spatial run has no pending effects, leaks, grants or shrunk rights. -/
theorem xSpatial_noEffectLeak : Current xSpatial ∧ NoLeak xSpatial ∧ Confined xSpatial ∧ RightsShrink xSpatial := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro i h e a d hi
      have hc := xSpatial_cases i _ hi
      rcases hc with ⟨rfl, heq⟩ | ⟨rfl, heq⟩
      · cases heq
      · rw [Ev.access.injEq] at heq
        cases heq.2.2.1
    · intro i c m ch r a hi
      have hc := xSpatial_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d h a hi
      have hc := xSpatial_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c h hi hh
    have hc := xSpatial_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c d h a hi
    have hc := xSpatial_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c h r hi
    have hc := xSpatial_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- No context of the spatial run is ever inactive. -/
theorem xSpatial_active : ActiveOnly xSpatial := by
  intro i e hi hin
  obtain ⟨s, hs, hstat, _⟩ := hin
  rcases hstat with h | ⟨k, h⟩ <;>
    (have hc := xSpatial_cases s _ h;
     rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq)

/-- The spatial run keeps locks, provenance, phases, time, barriers, jumps and flows. -/
theorem xSpatial_controlFlow : LockDiscipline xSpatial ∧ AskProvenance xSpatial ∧ DevicePhase xSpatial ∧
    ConstTime xSpatial 0 ∧ BarrierComplete xSpatial ∧ JumpDeclared xSpatial ∧ NoDownFlow xSpatial := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro i c l rank hi
      have hc := xSpatial_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c l hi
      have hc := xSpatial_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c m hi
    have hc := xSpatial_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c dev phase hi
    have hc := xSpatial_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c a b dur hi
    have hc := xSpatial_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨fun i c g _ hi => ?_, fun i c g _ hi => ?_⟩
    all_goals
      have hc := xSpatial_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c s hi
    have hc := xSpatial_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c m ch r a hi
    have hc := xSpatial_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- The spatial run keeps hygiene, erasure, take-back order and budgets. -/
theorem xSpatial_rest : CryptoHygiene xSpatial ∧ Erasure xSpatial ∧ TakeBackOrder xSpatial ∧
    BudgetsMet xSpatial (fun _ => some 8) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro i h e a d hi n size owner label purpose hc
      obtain ⟨c, dur, heq⟩ := hc
      have hcases := xSpatial_cases n _ heq
      rcases hcases with ⟨rfl, heq2⟩ | ⟨_, heq2⟩
      · simp only [Ev.alloc.injEq, reduceCtorEq, false_and, and_false] at heq2
      · cases heq2
    · intro i c key nonce purpose algo d hi
      have hc := xSpatial_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c key dest hi
      have hc := xSpatial_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c d' hi d hdom n base size gen label kind purpose hcr hlabel hlt
    have hc := xSpatial_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c h hi n size owner label kind purpose hcr hlabel
    have hc := xSpatial_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · exact ofList_budgetsMet _ 0 8
      (by intro e he
          rcases xSpatial_mem_cases he with rfl | rfl <;> exact le_rfl)
      (by show (0:ℕ) ≤ 8; omega)

/-- The spatial run violates spatial safety: the write lies outside its cell. -/
theorem xSpatial_viol : ¬ Spatial xSpatial := by
  intro h
  obtain ⟨_, n, size, owner, label, kind, purpose, hc, _, hlt⟩ :=
    h 1 hS eOut none 0 rfl
  obtain ⟨c, dur, heq⟩ := hc
  have hn : n = 0 := by
    have hcases := xSpatial_cases n _ heq
    rcases hcases with ⟨h0, _⟩ | ⟨_, heq2⟩
    · exact h0
    · cases heq2
  subst hn
  have heq2 : (.alloc 0 0 1 0 0 0 .data 0 0 : Ev) =
      .alloc c 0 size 0 owner label kind purpose dur :=
    Option.some_inj.mp heq
  simp only [Ev.alloc.injEq] at heq2
  have hlt' : (1 : Nat) < 0 + size := hlt
  omega

/-- The spatial run is crash consistent: it never crashes. -/
theorem xSpatial_crash : CrashConsistent xSpatial := by
  intro i hi w l hw hb
  have hc := xSpatial_cases i _ hi
  rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- Spatial safety is independent: the spatial run satisfies every other guarantee. -/
theorem spatial_independent : ∃ x d budget,
    (∀ j, j < guaranteeCount → j ≠ 1 → (GuaranteeList x d budget)[j]!) ∧
    ¬ (GuaranteeList x d budget)[1]! := by
  refine ⟨xSpatial, 0, fun _ => some 8, ?_, ?_⟩
  · intro j hj hne
    have hj' : j < 22 := hj
    interval_cases j
    · show xSpatial.WellFormed; exact xSpatial_wf
    · exact (hne rfl).elim
    · show Temporal xSpatial; exact xSpatial_temporal
    · show Disjoint xSpatial; exact xSpatial_disjointRace.1
    · show RaceFree xSpatial; exact xSpatial_disjointRace.2
    · show Current xSpatial; exact xSpatial_noEffectLeak.1
    · show NoLeak xSpatial; exact xSpatial_noEffectLeak.2.1
    · show Confined xSpatial; exact xSpatial_noEffectLeak.2.2.1
    · show RightsShrink xSpatial; exact xSpatial_noEffectLeak.2.2.2
    · show LockDiscipline xSpatial; exact xSpatial_controlFlow.1
    · show AskProvenance xSpatial; exact xSpatial_controlFlow.2.1
    · show DevicePhase xSpatial; exact xSpatial_controlFlow.2.2.1
    · show ActiveOnly xSpatial; exact xSpatial_active
    · show CrashConsistent xSpatial; exact xSpatial_crash
    · show ConstTime xSpatial 0; exact xSpatial_controlFlow.2.2.2.1
    · show BarrierComplete xSpatial; exact xSpatial_controlFlow.2.2.2.2.1
    · show JumpDeclared xSpatial; exact xSpatial_controlFlow.2.2.2.2.2.1
    · show NoDownFlow xSpatial; exact xSpatial_controlFlow.2.2.2.2.2.2
    · show CryptoHygiene xSpatial; exact xSpatial_rest.1
    · show Erasure xSpatial; exact xSpatial_rest.2.1
    · show TakeBackOrder xSpatial; exact xSpatial_rest.2.2.1
    · show BudgetsMet xSpatial (fun _ => some 8); exact xSpatial_rest.2.2.2
  · show ¬ Spatial xSpatial; exact xSpatial_viol

end Gabbro.Core.Axiomatic
