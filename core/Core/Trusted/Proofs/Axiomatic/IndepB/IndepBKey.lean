module

public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBBase
import Init.Omega
import Mathlib.Tactic.IntervalCases

/-
  Independence of guarantee 18 of machine B (`NonVacuous.GuaranteeList`): cryptographic
  hygiene. The witness reads a key cell, which is spatially and temporally safe but
  breaks the ban on touching key cells.
-/


@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The handle used by the key run. -/
def hK : Handle := ⟨0, 0, true, 0⟩

/-- The read event used by the key run. -/
def eK : Event := ⟨0, .read, 0, .na, 0, none⟩

/-- The event list for hygiene independence: a key allocation, then a read of it. -/
def evsK : List Ev := [.alloc 0 0 1 0 0 0 .key 0 0, .access hK eK none 0]

/-- The run for hygiene independence. -/
def xKey : Execution := Execution.ofList evsK (fun _ => 0) (fun _ => [])

/-- Every event of the key run is one of its two list entries. -/
theorem xKey_cases : ∀ i (e : Ev), xKey.event i = some e →
    (i = 0 ∧ e = .alloc 0 0 1 0 0 0 .key 0 0) ∨ (i = 1 ∧ e = .access hK eK none 0) := by
  intro i e h
  have h' : ([.alloc 0 0 1 0 0 0 .key 0 0, .access hK eK none 0] : List Ev)[i]? = some e := h
  have hlt : i < 2 := (List.getElem?_eq_some_iff.mp h').1
  interval_cases i
  · simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
    exact Or.inl ⟨rfl, h'.symm⟩
  · simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at h'
    exact Or.inr ⟨rfl, h'.symm⟩

/-- Membership in the key list is one of the two entries. -/
theorem xKey_mem_cases : ∀ {e : Ev}, e ∈ evsK →
    e = .alloc 0 0 1 0 0 0 .key 0 0 ∨ e = .access hK eK none 0 := by
  intro e he
  simp only [evsK, List.mem_cons, List.not_mem_nil, or_false] at he
  exact he

/-- An event of the key run lies in its list. -/
theorem xKey_mem_of {l : Nat} {e : Ev} (h : xKey.event l = some e) : e ∈ evsK :=
  List.mem_of_getElem? h

/-- The key run has no synchronisation. -/
theorem xKey_noSw : ∀ i j, ¬ Sw xKey i j := by
  intro i j h
  rcases h with ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, hw1, hw2⟩ | h | ⟨c, c', d, e, hi, hj⟩ |
    ⟨c, c', hi, hj⟩ | ⟨c, c', m, q, hi, hj⟩
  · obtain ⟨hr1, _, _⟩ := hw2
    have hc := xKey_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨rfl, he⟩
    · cases heq
    · cases he
      cases hr1
  · obtain ⟨_, _, _, _, _, hi, _, _⟩ := h
    have hc := xKey_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xKey_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xKey_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · have hc := xKey_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- Happens-before of the key run goes forward. -/
theorem xKey_hb : ∀ a b, Hb xKey a b → a < b := ofList_hb_lt xKey_noSw

/-- The key run is well formed. -/
theorem xKey_wf : xKey.WellFormed := ofList_wellFormed _ _ _ xKey_noSw

/-- Program order of the key run links allocation to the read. -/
theorem xKey_po01 : xKey.po 0 1 := ⟨by omega, _, _, rfl, rfl, rfl⟩

/-- The key run ends no cell and loses no handle. -/
theorem xKey_noEndsLoses : (∀ f base gen, ¬ xKey.Ends f base gen) ∧
    (∀ c h l, ¬ xKey.Loses c h l) := by
  constructor
  · intro f base gen hE
    simp only [Execution.Ends] at hE
    rcases hE with ⟨c, h, d, heq, _, _⟩ | ⟨c, h, heq, _, _⟩ | ⟨c, h, heq, _, _⟩ | ⟨c, h, heq, _, _⟩ <;>
      rcases xKey_mem_cases (xKey_mem_of heq) with h | h <;> cases h
  · intro c h l hL
    simp only [Execution.Loses] at hL
    rcases hL with ⟨d, a, heq⟩ | ⟨d, heq⟩ | heq | heq | heq | ⟨r, heq⟩ | heq <;>
      rcases xKey_mem_cases (xKey_mem_of heq) with h | h <;> cases h

/-- The key run is spatially safe. -/
theorem xKey_spatial : Spatial xKey := by
  intro i h e a d hi
  have hc := xKey_cases i _ hi
  rcases hc with ⟨_, heq⟩ | ⟨rfl, he⟩
  · cases heq
  · cases he
    constructor
    · intro hw
      cases hw
    · exact ⟨0, 1, 0, 0, .key, 0, ⟨0, 0, rfl⟩, le_rfl, (by show (0:ℕ) < 1; omega)⟩

/-- The key run is temporally safe. -/
theorem xKey_temporal : Temporal xKey := by
  refine ⟨?_, ?_, ?_⟩
  · intro i ev c h hi hu
    have hc := xKey_cases i _ hi
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, he⟩
    · exact (hu : False).elim
    · cases he
      have hu' : h = hK ∧ (eK).ctx = c := hu
      obtain ⟨hHh, hctx⟩ := hu'
      subst hHh
      subst hctx
      refine ⟨?_, ?_⟩
      · exact ⟨0, Hb.po xKey_po01, Or.inl ⟨1, 0, 0, .key, 0, 0, rfl, rfl⟩,
          fun l _ _ => xKey_noEndsLoses.2 _ _ _⟩
      · exact ⟨0, 1, 0, 0, .key, 0, ⟨0, 0, rfl⟩, Hb.po xKey_po01,
          fun f hf => (xKey_noEndsLoses.1 f 0 0 hf).elim⟩
  · intro f g base gen hf hg
    exact (xKey_noEndsLoses.1 f base gen hf).elim
  · intro a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2 hca hcb
    obtain ⟨c, dur, heq⟩ := hca
    obtain ⟨c', dur', heq'⟩ := hcb
    have ha0 : a = 0 := by
      have hc := xKey_cases a _ heq
      rcases hc with ⟨h, _⟩ | ⟨_, heq2⟩
      · exact h
      · cases heq2
    have hb0 : b = 0 := by
      have hc := xKey_cases b _ heq'
      rcases hc with ⟨h, _⟩ | ⟨_, heq2⟩
      · exact h
      · cases heq2
    exact ha0.trans hb0.symm

/-- The key run is disjoint and race free. -/
theorem xKey_disjointRace : Disjoint xKey ∧ RaceFree xKey := by
  refine ⟨?_, ?_⟩
  · intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne h1 h2
    obtain ⟨c, dur, heq⟩ := ha
    obtain ⟨c', dur', heq'⟩ := hb
    have ha0 : a = 0 := by
      have hc := xKey_cases a _ heq
      rcases hc with ⟨h, _⟩ | ⟨_, heq2⟩
      · exact h
      · cases heq2
    have hb0 : b = 0 := by
      have hc := xKey_cases b _ heq'
      rcases hc with ⟨h, _⟩ | ⟨_, heq2⟩
      · exact h
      · cases heq2
    exact absurd (ha0.trans hb0.symm) hne
  · intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj hctx hlo hwr hat
    have hi1 : i = 1 := by
      have hc := xKey_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨h, _⟩
      · cases heq
      · exact h
    have hj1 : j = 1 := by
      have hc := xKey_cases j _ hj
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

/-- The key run has no pending effects, leaks, grants or shrunk rights. -/
theorem xKey_noEffectLeak : Current xKey ∧ NoLeak xKey ∧ Confined xKey ∧ RightsShrink xKey := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro i h e a d hi
      have hc := xKey_cases i _ hi
      rcases hc with ⟨rfl, heq⟩ | ⟨rfl, heq⟩
      · cases heq
      · rw [Ev.access.injEq] at heq
        cases heq.2.2.1
    · intro i c m ch r a hi
      have hc := xKey_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c d h a hi
      have hc := xKey_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c h hi hh
    have hc := xKey_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c d h a hi
    have hc := xKey_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c h r hi
    have hc := xKey_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- No context of the key run is ever inactive. -/
theorem xKey_active : ActiveOnly xKey := by
  intro i e hi hin
  obtain ⟨s, hs, hstat, _⟩ := hin
  rcases hstat with h | ⟨k, h⟩ <;>
    (have hc := xKey_cases s _ h;
     rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq)

/-- The key run keeps locks, provenance, phases, time, barriers, jumps and flows. -/
theorem xKey_controlFlow : LockDiscipline xKey ∧ AskProvenance xKey ∧ DevicePhase xKey ∧
    ConstTime xKey 0 ∧ BarrierComplete xKey ∧ JumpDeclared xKey ∧ NoDownFlow xKey := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro i c l rank hi
      have hc := xKey_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
    · intro i c l hi
      have hc := xKey_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c m hi
    have hc := xKey_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c dev phase hi
    have hc := xKey_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c a b dur hi
    have hc := xKey_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · refine ⟨fun i c g _ hi => ?_, fun i c g _ hi => ?_⟩
    all_goals
      have hc := xKey_cases i _ hi
      rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c s hi
    have hc := xKey_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c m ch r a hi
    have hc := xKey_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq

/-- The key run keeps secrets, take-back order and budgets. -/
theorem xKey_rest : Erasure xKey ∧ TakeBackOrder xKey ∧ CrashConsistent xKey ∧
    BudgetsMet xKey (fun _ => some 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i c d' hi d hdom n base size gen label kind purpose hcr hlabel hlt
    have hc := xKey_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i c h hi n size owner label kind purpose hcr hlabel
    have hc := xKey_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · intro i hi w l hw hb
    have hc := xKey_cases i _ hi
    rcases hc with ⟨_, heq⟩ | ⟨_, heq⟩ <;> cases heq
  · exact ofList_budgetsMet _ 0 0
      (by intro e he
          rcases xKey_mem_cases he with rfl | rfl <;> exact le_rfl)
      (by show (0:ℕ) ≤ 0; omega)

/-- The key run violates cryptographic hygiene: it reads a key cell. -/
theorem xKey_viol : ¬ CryptoHygiene xKey := by
  intro h
  exact h.1 1 hK eK none 0 rfl 0 1 0 0 0 ⟨0, 0, rfl⟩

/-- Cryptographic hygiene is independent: the key run satisfies every other guarantee. -/
theorem cryptoHygiene_independent : ∃ x d budget,
    (∀ j, j < guaranteeCount → j ≠ 18 → (GuaranteeList x d budget)[j]!) ∧
    ¬ (GuaranteeList x d budget)[18]! := by
  refine ⟨xKey, 0, fun _ => some 0, ?_, ?_⟩
  · intro j hj hne
    have hj' : j < 22 := hj
    interval_cases j
    · show xKey.WellFormed; exact xKey_wf
    · show Spatial xKey; exact xKey_spatial
    · show Temporal xKey; exact xKey_temporal
    · show Disjoint xKey; exact xKey_disjointRace.1
    · show RaceFree xKey; exact xKey_disjointRace.2
    · show Current xKey; exact xKey_noEffectLeak.1
    · show NoLeak xKey; exact xKey_noEffectLeak.2.1
    · show Confined xKey; exact xKey_noEffectLeak.2.2.1
    · show RightsShrink xKey; exact xKey_noEffectLeak.2.2.2
    · show LockDiscipline xKey; exact xKey_controlFlow.1
    · show AskProvenance xKey; exact xKey_controlFlow.2.1
    · show DevicePhase xKey; exact xKey_controlFlow.2.2.1
    · show ActiveOnly xKey; exact xKey_active
    · show CrashConsistent xKey; exact xKey_rest.2.2.1
    · show ConstTime xKey 0; exact xKey_controlFlow.2.2.2.1
    · show BarrierComplete xKey; exact xKey_controlFlow.2.2.2.2.1
    · show JumpDeclared xKey; exact xKey_controlFlow.2.2.2.2.2.1
    · show NoDownFlow xKey; exact xKey_controlFlow.2.2.2.2.2.2
    · exact (hne rfl).elim
    · show Erasure xKey; exact xKey_rest.1
    · show TakeBackOrder xKey; exact xKey_rest.2.1
    · show BudgetsMet xKey (fun _ => some 0); exact xKey_rest.2.2.2
  · show ¬ CryptoHygiene xKey; exact xKey_viol

end Gabbro.Core.Axiomatic
