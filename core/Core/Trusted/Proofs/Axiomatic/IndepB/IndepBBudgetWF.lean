module

public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBBase
import Init.Omega
import Mathlib.Tactic.IntervalCases

/-
  Independence of the guarantees 21 and 0 of machine B (`NonVacuous.GuaranteeList`):
  budgets and well-formedness itself. The budget witness charges one unit against the
  zero budget; with a single allocation every other guarantee holds vacuously. The
  well-formedness witness keeps an empty event graph but a cyclic program order, so
  every event-based guarantee holds vacuously while `poIrrefl` fails.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The event list for budget independence: one allocation charged one unit. -/
def evsBg : List Ev := [.alloc 0 0 1 0 0 0 .data 0 1]

/-- The run for budget independence. -/
def xBudget : Execution := Execution.ofList evsBg (fun _ => 0) (fun _ => [])

/-- The only event of the budget run is its allocation. -/
theorem xBudget_cases : ∀ i (e : Ev), xBudget.event i = some e →
    i = 0 ∧ e = .alloc 0 0 1 0 0 0 .data 0 1 := by
  intro i e h
  have h' : ([.alloc 0 0 1 0 0 0 .data 0 1] : List Ev)[i]? = some e := h
  have hlt : i < 1 := (List.getElem?_eq_some_iff.mp h').1
  interval_cases i
  simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
  exact ⟨rfl, h'.symm⟩

/-- Membership in the budget list is the allocation. -/
theorem xBudget_mem_cases : ∀ {e : Ev}, e ∈ evsBg → e = .alloc 0 0 1 0 0 0 .data 0 1 := by
  intro e he
  simp only [evsBg, List.mem_cons, List.not_mem_nil, or_false] at he
  exact he

/-- An event of the budget run lies in its list. -/
theorem xBudget_mem_of {l : Nat} {e : Ev} (h : xBudget.event l = some e) : e ∈ evsBg :=
  List.mem_of_getElem? h

/-- The budget run has no synchronisation. -/
theorem xBudget_noSw : ∀ i j, ¬ Sw xBudget i j := by
  intro i j h
  rcases h with ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, hw1, hw2⟩ | h | ⟨c, c', d, e, hi, hj⟩ |
    ⟨c, c', hi, hj⟩ | ⟨c, c', m, q, hi, hj⟩
  · have hc := xBudget_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · obtain ⟨_, _, _, _, _, hi, _, _⟩ := h
    have hc := xBudget_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · have hc := xBudget_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · have hc := xBudget_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · have hc := xBudget_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq

/-- Happens-before of the budget run goes forward. -/
theorem xBudget_hb : ∀ a b, Hb xBudget a b → a < b := ofList_hb_lt xBudget_noSw

/-- The budget run is well formed. -/
theorem xBudget_wf : xBudget.WellFormed := ofList_wellFormed _ _ _ xBudget_noSw

/-- The budget run is temporally safe. -/
theorem xBudget_temporal : Temporal xBudget := by
  refine ⟨?_, ?_, ?_⟩
  · intro i ev c h hi hu
    have hc := xBudget_cases i _ hi
    rcases hc with ⟨rfl, rfl⟩
    exact (hu : False).elim
  · intro f g base gen hf hg
    simp only [Execution.Ends] at hf
    rcases hf with ⟨c, h, d, heq, _, _⟩ | ⟨c, h, heq, _, _⟩ | ⟨c, h, heq, _, _⟩ | ⟨c, h, heq, _, _⟩ <;>
      rcases xBudget_mem_cases (xBudget_mem_of heq) with h <;> cases h
  · intro a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2 hca hcb
    obtain ⟨c, dur, heq⟩ := hca
    obtain ⟨c', dur', heq'⟩ := hcb
    have ha0 : a = 0 := by
      have hc := xBudget_cases a _ heq
      rcases hc with ⟨h, _⟩
      exact h
    have hb0 : b = 0 := by
      have hc := xBudget_cases b _ heq'
      rcases hc with ⟨h, _⟩
      exact h
    exact ha0.trans hb0.symm

/-- The budget run satisfies every guarantee but budgets. -/
theorem xBudget_rest : Spatial xBudget ∧ Disjoint xBudget ∧ RaceFree xBudget ∧
    Current xBudget ∧ NoLeak xBudget ∧ Confined xBudget ∧ RightsShrink xBudget ∧
    LockDiscipline xBudget ∧ AskProvenance xBudget ∧ DevicePhase xBudget ∧ ActiveOnly xBudget ∧
    CrashConsistent xBudget ∧ ConstTime xBudget 0 ∧ BarrierComplete xBudget ∧ JumpDeclared xBudget ∧
    NoDownFlow xBudget ∧ CryptoHygiene xBudget ∧ Erasure xBudget ∧ TakeBackOrder xBudget := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i h e a d hi
    have hc := xBudget_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne h1 h2
    obtain ⟨c, dur, heq⟩ := ha
    obtain ⟨c', dur', heq'⟩ := hb
    have ha0 : a = 0 := by
      have hc := xBudget_cases a _ heq
      rcases hc with ⟨h, _⟩
      exact h
    have hb0 : b = 0 := by
      have hc := xBudget_cases b _ heq'
      rcases hc with ⟨h, _⟩
      exact h
    exact absurd (ha0.trans hb0.symm) hne
  · intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj hctx hlo hwr hat
    have hc := xBudget_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · refine ⟨?_, ?_, ?_⟩
    · intro i h e a d hi
      have hc := xBudget_cases i _ hi
      rcases hc with ⟨_, heq⟩
      cases heq
    · intro i c m ch r a hi
      have hc := xBudget_cases i _ hi
      rcases hc with ⟨_, heq⟩
      cases heq
    · intro i c d h a hi
      have hc := xBudget_cases i _ hi
      rcases hc with ⟨_, heq⟩
      cases heq
  · intro i c h hi hh
    have hc := xBudget_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · intro i c d h a hi
    have hc := xBudget_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · intro i c h r hi
    have hc := xBudget_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · constructor
    · intro i c l rank hi
      have hc := xBudget_cases i _ hi
      rcases hc with ⟨_, heq⟩
      cases heq
    · intro i c l hi
      have hc := xBudget_cases i _ hi
      rcases hc with ⟨_, heq⟩
      cases heq
  · intro i c m hi
    have hc := xBudget_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · intro i c dev phase hi
    have hc := xBudget_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · intro i e hi hin
    obtain ⟨s, hs, hstat, _⟩ := hin
    rcases hstat with h | ⟨k, h⟩ <;>
      (have hc := xBudget_cases s _ h;
       rcases hc with ⟨_, heq⟩
       cases heq)
  · intro i hi w l hw hb
    have hc := xBudget_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · intro i c a b dur hi
    have hc := xBudget_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · refine ⟨fun i c g _ hi => ?_, fun i c g _ hi => ?_⟩
    all_goals
      have hc := xBudget_cases i _ hi
      rcases hc with ⟨_, heq⟩
      cases heq
  · intro i c s hi
    have hc := xBudget_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · intro i c m ch r a hi
    have hc := xBudget_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · refine ⟨?_, ?_, ?_⟩
    · intro i h e a d hi n size owner label purpose hc
      obtain ⟨c, dur, heq⟩ := hc
      have hcases := xBudget_cases n _ heq
      rcases hcases with ⟨_, heq2⟩
      simp only [Ev.alloc.injEq, reduceCtorEq, false_and, and_false] at heq2
    · intro i c key nonce purpose algo d hi
      have hc := xBudget_cases i _ hi
      rcases hc with ⟨_, heq⟩
      cases heq
    · intro i c key dest hi
      have hc := xBudget_cases i _ hi
      rcases hc with ⟨_, heq⟩
      cases heq
  · intro i c d' hi d hdom n base size gen label kind purpose hcr hlabel hlt
    have hc := xBudget_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · intro i c h hi n size owner label kind purpose hcr hlabel
    have hc := xBudget_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq

/-- The budget run violates budgets: one charged unit exceeds the zero budget. -/
theorem xBudget_viol : ¬ BudgetsMet xBudget (fun _ => some 0) := by
  intro h
  have hall : ∀ i ∈ ([0] : List Nat),
      ∃ e, xBudget.event i = some e ∧ xBudget.DomainAt e.ctx i 0 := by
    intro i hi
    simp only [List.mem_singleton] at hi
    subst hi
    exact ⟨_, rfl, Or.inr ⟨fun s d' hs =>
      absurd (ofList_hb_lt xBudget_noSw s 0 (Hb.po hs)) (Nat.not_lt_zero s), rfl⟩⟩
  have hsum := h 0 0 rfl [0] (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩) hall
  have heq : (([0].filterMap fun i => (xBudget.event i).map Ev.duration)).sum = 1 := rfl
  rw [heq] at hsum
  omega

/-- Budgets are independent: the budget run satisfies every other guarantee. -/
theorem budgetsMet_independent : ∃ x d budget,
    (∀ j, j < guaranteeCount → j ≠ 21 → (GuaranteeList x d budget)[j]!) ∧
    ¬ (GuaranteeList x d budget)[21]! := by
  refine ⟨xBudget, 0, fun _ => some 0, ?_, ?_⟩
  · intro j hj hne
    have hj' : j < 22 := hj
    interval_cases j
    · show xBudget.WellFormed; exact xBudget_wf
    · show Spatial xBudget; exact xBudget_rest.1
    · show Temporal xBudget; exact xBudget_temporal
    · show Disjoint xBudget; exact xBudget_rest.2.1
    · show RaceFree xBudget; exact xBudget_rest.2.2.1
    · show Current xBudget; exact xBudget_rest.2.2.2.1
    · show NoLeak xBudget; exact xBudget_rest.2.2.2.2.1
    · show Confined xBudget; exact xBudget_rest.2.2.2.2.2.1
    · show RightsShrink xBudget; exact xBudget_rest.2.2.2.2.2.2.1
    · show LockDiscipline xBudget; exact xBudget_rest.2.2.2.2.2.2.2.1
    · show AskProvenance xBudget; exact xBudget_rest.2.2.2.2.2.2.2.2.1
    · show DevicePhase xBudget; exact xBudget_rest.2.2.2.2.2.2.2.2.2.1
    · show ActiveOnly xBudget; exact xBudget_rest.2.2.2.2.2.2.2.2.2.2.1
    · show CrashConsistent xBudget; exact xBudget_rest.2.2.2.2.2.2.2.2.2.2.2.1
    · show ConstTime xBudget 0; exact xBudget_rest.2.2.2.2.2.2.2.2.2.2.2.2.1
    · show BarrierComplete xBudget; exact xBudget_rest.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · show JumpDeclared xBudget; exact xBudget_rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · show NoDownFlow xBudget; exact xBudget_rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · show CryptoHygiene xBudget; exact xBudget_rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · show Erasure xBudget; exact xBudget_rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · show TakeBackOrder xBudget; exact xBudget_rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    · exact (hne rfl).elim
  · show ¬ BudgetsMet xBudget (fun _ => some 0); exact xBudget_viol

/-- The ill-formed run: no events, but program order relates everything to everything. -/
def xWfBad : Execution :=
  { size := 0, event := fun _ => none, po := fun _ _ => True, handoff := fun _ _ => False,
    domain0 := fun _ => 0, members := fun _ => [] }

/-- The ill-formed run has no events. -/
theorem xWfBad_event (i : Nat) : xWfBad.event i = none := rfl

/-- Every event-based guarantee holds vacuously over the ill-formed run. -/
theorem xWfBad_rest : Spatial xWfBad ∧ Temporal xWfBad ∧ Disjoint xWfBad ∧ RaceFree xWfBad ∧
    Current xWfBad ∧ NoLeak xWfBad ∧ Confined xWfBad ∧ RightsShrink xWfBad ∧
    LockDiscipline xWfBad ∧ AskProvenance xWfBad ∧ DevicePhase xWfBad ∧ ActiveOnly xWfBad ∧
    CrashConsistent xWfBad ∧ ConstTime xWfBad 0 ∧ BarrierComplete xWfBad ∧ JumpDeclared xWfBad ∧
    NoDownFlow xWfBad ∧ CryptoHygiene xWfBad ∧ Erasure xWfBad ∧ TakeBackOrder xWfBad ∧
    BudgetsMet xWfBad (fun _ => some 0) := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i h e a d hi
    rw [xWfBad_event] at hi
    cases hi
  · intro i ev c h hi hu
    rw [xWfBad_event] at hi
    cases hi
  · intro f g base gen hf hg
    simp only [Execution.Ends] at hf
    rcases hf with ⟨c, h, d, heq, _, _⟩ | ⟨c, h, heq, _, _⟩ | ⟨c, h, heq, _, _⟩ | ⟨c, h, heq, _, _⟩ <;>
      rw [xWfBad_event] at heq <;> cases heq
  · intro a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2 hca hcb
    obtain ⟨c, dur, heq⟩ := hca
    rw [xWfBad_event] at heq
    cases heq
  · intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne h1 h2
    obtain ⟨c, dur, heq⟩ := ha
    rw [xWfBad_event] at heq
    cases heq
  · intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj hctx hlo hwr hat
    rw [xWfBad_event] at hi
    cases hi
  · refine ⟨?_, ?_, ?_⟩
    · intro i h e a d hi
      rw [xWfBad_event] at hi
      cases hi
    · intro i c m ch r a hi
      rw [xWfBad_event] at hi
      cases hi
    · intro i c d h a hi
      rw [xWfBad_event] at hi
      cases hi
  · intro i c h hi hh
    rw [xWfBad_event] at hi
    cases hi
  · intro i c d h a hi
    rw [xWfBad_event] at hi
    cases hi
  · intro i c h r hi
    rw [xWfBad_event] at hi
    cases hi
  · constructor
    · intro i c l rank hi
      rw [xWfBad_event] at hi
      cases hi
    · intro i c l hi
      rw [xWfBad_event] at hi
      cases hi
  · intro i c m hi
    rw [xWfBad_event] at hi
    cases hi
  · intro i c dev phase hi
    rw [xWfBad_event] at hi
    cases hi
  · intro i e hi hin
    rw [xWfBad_event] at hi
    cases hi
  · intro i hi w l hw hb
    rw [xWfBad_event] at hi
    cases hi
  · intro i c a b dur hi
    rw [xWfBad_event] at hi
    cases hi
  · refine ⟨fun i c g _ hi => ?_, fun i c g _ hi => ?_⟩
    all_goals
      rw [xWfBad_event] at hi
      cases hi
  · intro i c s hi
    rw [xWfBad_event] at hi
    cases hi
  · intro i c m ch r a hi
    rw [xWfBad_event] at hi
    cases hi
  · refine ⟨?_, ?_, ?_⟩
    · intro i h e a d hi n size owner label purpose hc
      obtain ⟨c, dur, heq⟩ := hc
      rw [xWfBad_event] at heq
      cases heq
    · intro i c key nonce purpose algo d hi
      rw [xWfBad_event] at hi
      cases hi
    · intro i c key dest hi
      rw [xWfBad_event] at hi
      cases hi
  · intro i c d' hi d hdom n base size gen label kind purpose hcr hlabel hlt
    rw [xWfBad_event] at hi
    cases hi
  · intro i c h hi n size owner label kind purpose hcr hlabel
    rw [xWfBad_event] at hi
    cases hi
  · intro d b hb is hnodup hall
    have hzero : (is.filterMap fun i => (xWfBad.event i).map Ev.duration).sum = 0 := by
      rw [List.sum_eq_zero_iff_forall_eq_nat]
      intro x hx
      obtain ⟨i, hi, hxi⟩ := List.mem_filterMap.mp hx
      rw [xWfBad_event] at hxi
      simp only [Option.map_none] at hxi
      cases hxi
    rw [hzero]
    exact Nat.zero_le b

/-- The ill-formed run violates well-formedness: its program order is reflexive. -/
theorem xWfBad_viol : ¬ xWfBad.WellFormed := by
  intro h
  exact h.poIrrefl 0 True.intro

/-- Well-formedness is independent: the ill-formed run satisfies every other guarantee. -/
theorem wellFormed_independent : ∃ x d budget,
    (∀ j, j < guaranteeCount → j ≠ 0 → (GuaranteeList x d budget)[j]!) ∧
    ¬ (GuaranteeList x d budget)[0]! := by
  refine ⟨xWfBad, 0, fun _ => some 0, ?_, ?_⟩
  · intro j hj hne
    have hj' : j < 22 := hj
    interval_cases j
    · exact (hne rfl).elim
    · show Spatial xWfBad; exact xWfBad_rest.1
    · show Temporal xWfBad; exact xWfBad_rest.2.1
    · show Disjoint xWfBad; exact xWfBad_rest.2.2.1
    · show RaceFree xWfBad; exact xWfBad_rest.2.2.2.1
    · show Current xWfBad; exact xWfBad_rest.2.2.2.2.1
    · show NoLeak xWfBad; exact xWfBad_rest.2.2.2.2.2.1
    · show Confined xWfBad; exact xWfBad_rest.2.2.2.2.2.2.1
    · show RightsShrink xWfBad; exact xWfBad_rest.2.2.2.2.2.2.2.1
    · show LockDiscipline xWfBad; exact xWfBad_rest.2.2.2.2.2.2.2.2.1
    · show AskProvenance xWfBad; exact xWfBad_rest.2.2.2.2.2.2.2.2.2.1
    · show DevicePhase xWfBad; exact xWfBad_rest.2.2.2.2.2.2.2.2.2.2.1
    · show ActiveOnly xWfBad; exact xWfBad_rest.2.2.2.2.2.2.2.2.2.2.2.1
    · show CrashConsistent xWfBad; exact xWfBad_rest.2.2.2.2.2.2.2.2.2.2.2.2.1
    · show ConstTime xWfBad 0; exact xWfBad_rest.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · show BarrierComplete xWfBad; exact xWfBad_rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · show JumpDeclared xWfBad; exact xWfBad_rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · show NoDownFlow xWfBad; exact xWfBad_rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · show CryptoHygiene xWfBad; exact xWfBad_rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · show Erasure xWfBad; exact xWfBad_rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · show TakeBackOrder xWfBad; exact xWfBad_rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · show BudgetsMet xWfBad (fun _ => some 0); exact xWfBad_rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  · show ¬ xWfBad.WellFormed; exact xWfBad_viol

end Gabbro.Core.Axiomatic
