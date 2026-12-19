module

public import Core.Trusted.Proofs.Axiomatic.NoRf
public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBBase
public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBWF
import Init.Omega
import Mathlib.Tactic.IntervalCases

/-
  Independence of guarantee 21 of machine B (`NonVacuous.GuaranteeList`): budgets.
  The budget witness charges one unit against the zero budget; with a single tick every
  other guarantee holds vacuously. (The well-formedness witness is in `IndepBWF`.)
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The event list for budget independence: one instruction whose tick charges one unit. -/
def evsBg : List Ev := [.tick 0 1 false]

/-- The run for budget independence. -/
def xBudget : Execution := Execution.ofList evsBg (fun _ => 0)

/-- The only event of the budget run is its tick. -/
theorem xBudget_cases : ∀ i (e : Ev), xBudget.event i = some e →
    i = 0 ∧ e = .tick 0 1 false := by
  intro i e h
  have h' : ([.tick 0 1 false] : List Ev)[i]? = some e := h
  have hlt : i < 1 := (List.getElem?_eq_some_iff.mp h').1
  interval_cases i
  simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
  exact ⟨rfl, h'.symm⟩

/-- Membership in the budget list is the tick. -/
theorem xBudget_mem_cases : ∀ {e : Ev}, e ∈ evsBg → e = .tick 0 1 false := by
  intro e he
  simp only [evsBg, List.mem_cons, List.not_mem_nil, or_false] at he
  exact he

/-- An event of the budget run lies in its list. -/
theorem xBudget_mem_of {l : Nat} {e : Ev} (h : xBudget.event l = some e) : e ∈ evsBg :=
  List.mem_of_getElem? h

/-- The budget run has no synchronisation. -/
theorem xBudget_noSw : ∀ i j, ¬ Sw xBudget i j := by
  intro i j h
  rcases h with ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, hw1, hw2⟩ | h | ⟨c, c', d, e, _, hi, hj⟩ |
    ⟨c, c', hi, hj⟩ |
    ⟨_, ⟨_, _, _, _, hi, _⟩ | ⟨_, _, _, _, hi, _⟩⟩ | ⟨_, _, _, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _, hi, _, _, _, _, _⟩
  · have hc := xBudget_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · rcases h with ⟨_, ⟨_, _, _, _, hi, _, _⟩ | ⟨_, _, _, hi, _⟩ | ⟨_, _, _, _, _, _, hi, _, _⟩ | ⟨_, hi⟩ |
      ⟨_, _, _, _, _, hi, _, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, hi, _⟩ | ⟨hi, _⟩ | ⟨_, _, _, hi, _⟩⟩
    all_goals
      have hc := xBudget_cases _ _ hi
      rcases hc with ⟨_, heq⟩
      cases heq
  · have hc := xBudget_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · have hc := xBudget_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · have hc := xBudget_cases _ _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · have hc := xBudget_cases _ _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · have hc := xBudget_cases _ _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · have hc := xBudget_cases _ _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · have hc := xBudget_cases _ _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · have hc := xBudget_cases _ _ hi
    rcases hc with ⟨_, heq⟩
    cases heq

/-- Happens-before of the budget run goes forward. -/
theorem xBudget_hb : ∀ a b, Hb xBudget a b → a < b := ofList_hb_lt xBudget_noSw

/-- The budget run is well formed. -/
theorem xBudget_wf : xBudget.WellFormed := ofList_wellFormed _ _ xBudget_noSw

/-- The budget run is temporally safe. -/
theorem xBudget_temporal : Temporal xBudget := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i ev c h hi hu
    have hc := xBudget_cases i _ hi
    rcases hc with ⟨rfl, rfl⟩
    exact (hu : False).elim
  · intro i c key dest hev
    rcases xBudget_cases i _ hev with ⟨rfl, heq⟩ <;> cases heq
  · intro i c key nl v purpose algo dur nf hev
    rcases xBudget_cases i _ hev with ⟨rfl, heq⟩ <;> cases heq
  · intro f g base gen hf hg
    simp only [Execution.Ends] at hf
    rcases hf with ⟨c, h, d, _, heq, _, _⟩ | ⟨c, h, heq, _, _⟩ | ⟨c, h, heq, _, _⟩ <;>
      rcases xBudget_mem_cases (xBudget_mem_of heq) with h <;> cases h
  · intro a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2 hca hcb
    obtain ⟨c, dur, _, _, heq⟩ := hca
    obtain ⟨c', dur', _, _, heq'⟩ := hcb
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
theorem xBudget_rest :
    Spatial xBudget ∧ Disjoint xBudget ∧ RaceFree xBudget ∧ Current xBudget ∧ NoLeak xBudget ∧ Confined xBudget ∧ LockDiscipline xBudget ∧ AskProvenance xBudget ∧ ConstTime xBudget (some 0) ∧ NoDownFlow xBudget ∧ CryptoHygiene xBudget ∧ Erasure xBudget (fun _ => false) := by
  have hsize : ∀ a b s g o l k p, xBudget.Created a b s g o l k p →
      0 < s ∧ b + s ≤ 2 ^ 64 := by
    intro a b s g o l k p ha
    obtain ⟨c, dur, _, _, heq⟩ := ha
    have hc := xBudget_cases a _ heq
    rcases hc with ⟨_, heq2⟩
    cases heq2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, spatialCompare_ofList _ _ rfl⟩
    intro i h e a d hi
    have hc := xBudget_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · refine ⟨hsize, ?_⟩
    intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne h1 h2
    obtain ⟨c, dur, _, _, heq⟩ := ha
    obtain ⟨c', dur', _, _, heq'⟩ := hb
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
    · intro i c d h a shp hi
      have hc := xBudget_cases i _ hi
      rcases hc with ⟨_, heq⟩
      cases heq
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i c h hi hh
      have hc := xBudget_cases i _ hi
      rcases hc with ⟨_, heq⟩
      cases heq
    · intro i c l r hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        have hc := xBudget_cases i _ hi
        rcases hc with ⟨_, heq⟩
        cases heq
      · intro w hw hwi
        have hc := xBudget_cases i _ hi
        rcases hc with ⟨_, heq⟩
        cases heq
    · intro i c d h hi hh
      have hc := xBudget_cases i _ hi
      rcases hc with ⟨_, heq⟩
      cases heq
    · intro i c d l r hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        have hc := xBudget_cases i _ hi
        rcases hc with ⟨_, heq⟩
        cases heq
      · intro w hw hwi
        have hc := xBudget_cases i _ hi
        rcases hc with ⟨_, heq⟩
        cases heq
    · intro i c₀ c hsx l r hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        have hc := xBudget_cases i _ hi
        rcases hc with ⟨_, heq⟩
        cases heq
      · intro w hw hwi
        have hc := xBudget_cases i _ hi
        rcases hc with ⟨_, heq⟩
        cases heq
  · intro i c d h a shp hi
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
  · intro _ _ i c m _ _ hi
    have hc := xBudget_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · intro i c a b dur _ _ _ hi
    have hc := xBudget_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · intro i c m ch r a hi
    have hc := xBudget_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  have hnw : ∀ i c key dest, xBudget.event i ≠ some (.wrap c key dest) := by
      intro i c key dest hi
      have hc := xBudget_cases i _ hi
      rcases hc with ⟨_, heq⟩
      cases heq
    · intro i c a b dur fa fb hct
      constructor <;> intro n size owner label purpose hc
      · have hc := xBudget_cases i _ hct
        rcases hc with ⟨_, heq⟩
        cases heq
      · have hc := xBudget_cases i _ hct
        rcases hc with ⟨_, heq⟩
        cases heq
    · intro i c key dest hi
      have hc := xBudget_cases i _ hi
      rcases hc with ⟨_, heq⟩
      cases heq
  · refine ⟨fun i c d' hi => ?_, fun i c d' hi => ?_⟩
    all_goals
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
      absurd (ofList_hb_lt xBudget_noSw s 0 (Hb.po hs)) (Nat.not_lt_zero s),
      Or.inr ⟨fun s _ _ _ hb => absurd (ofList_hb_lt xBudget_noSw s 0 hb) (Nat.not_lt_zero s), rfl⟩⟩⟩
  have hsum := h 0 0 rfl [0] (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩)
    (fun i j k hi hj h1 h2 => by
      simp only [List.mem_singleton] at hi hj
      omega) hall
  have heq : (([0].filterMap fun i => (xBudget.event i).map Ev.archDuration)).sum = 1 := rfl
  rw [heq] at hsum
  omega

/-- Budgets are independent: the budget run satisfies every other guarantee. -/
theorem budgetsMet_independent_core :
    (∀ j, j < guaranteeCount → j ≠ 14 → (GuaranteeList xBudget (some 0) (fun _ => some 0) (fun _ => true) (fun _ => false))[j]!) ∧
    ¬ (GuaranteeList xBudget (some 0) (fun _ => some 0) (fun _ => true) (fun _ => false))[14]! := by
  refine ⟨?_, ?_⟩
  · intro j hj hne
    have hj' : j < 19 := hj
    interval_cases j
    · show xBudget.WellFormed; exact xBudget_wf
    · show Spatial xBudget; exact xBudget_rest.1
    · show Temporal xBudget; exact xBudget_temporal
    · show Disjoint xBudget; exact xBudget_rest.2.1
    · show RaceFree xBudget; exact xBudget_rest.2.2.1
    · show Current xBudget; exact xBudget_rest.2.2.2.1
    · show NoLeak xBudget; exact xBudget_rest.2.2.2.2.1
    · show Confined xBudget; exact xBudget_rest.2.2.2.2.2.1
    · show LockDiscipline xBudget; exact xBudget_rest.2.2.2.2.2.2.1
    · show AskProvenance xBudget; exact xBudget_rest.2.2.2.2.2.2.2.1
    · show ConstTime xBudget (some 0); exact xBudget_rest.2.2.2.2.2.2.2.2.1
    · show NoDownFlow xBudget; exact xBudget_rest.2.2.2.2.2.2.2.2.2.1
    · show CryptoHygiene xBudget; exact xBudget_rest.2.2.2.2.2.2.2.2.2.2.1
    · show Erasure xBudget (fun _ => false); exact xBudget_rest.2.2.2.2.2.2.2.2.2.2.2
    · exact (hne rfl).elim
    · show Required xBudget; exact required_ofList _ _ rfl
    · show CrashConsistent xBudget (fun _ => true); exact crash_ofList _ _ rfl
    · show LockExclusive xBudget; exact exclusive_ofList _ _ rfl
    · show ReadsFromReal xBudget; exact readsFromReal_ofList _ _ rfl
  · show ¬ BudgetsMet xBudget (fun _ => some 0); exact xBudget_viol
  · refine ⟨?_, ?_, ?_, ?_, (CryptoHygiene.wrapClauses_of_noWrap hnw).1, (CryptoHygiene.wrapClauses_of_noWrap hnw).2.1, ⟨(CryptoHygiene.wrapClauses_of_noWrap hnw).2.2, ?_⟩⟩
    · intro i h e a d hi n size owner label purpose hc
      obtain ⟨c, dur, _, _, heq⟩ := hc
      have hcases := xBudget_cases n _ heq
      rcases hcases with ⟨_, heq2⟩
      simp only [Ev.alloc.injEq, reduceCtorEq, false_and, and_false] at heq2
    · intro i c key nonce purpose algo d nf hi
      have hc := xBudget_cases i _ hi
      rcases hc with ⟨_, heq⟩
      cases heq
    · intro i hi
      have hc := xBudget_cases i _ hi
      rcases hc with ⟨_, heq⟩
      cases heq
    · intro i c a b dur fa fb hct
      constructor <;> intro n size owner label purpose hc
      · have hc := xBudget_cases i _ hct
        rcases hc with ⟨_, heq⟩
        cases heq
      · have hc := xBudget_cases i _ hct
        rcases hc with ⟨_, heq⟩
        cases heq
    · intro i c key dest hi
      have hc := xBudget_cases i _ hi
      rcases hc with ⟨_, heq⟩
      cases heq
  · refine ⟨fun i c d' hi => ?_, fun i c d' hi => ?_⟩
    all_goals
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
      absurd (ofList_hb_lt xBudget_noSw s 0 (Hb.po hs)) (Nat.not_lt_zero s),
      Or.inr ⟨fun s _ _ _ hb => absurd (ofList_hb_lt xBudget_noSw s 0 hb) (Nat.not_lt_zero s), rfl⟩⟩⟩
  have hsum := h 0 0 rfl [0] (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩)
    (fun i j k hi hj h1 h2 => by
      simp only [List.mem_singleton] at hi hj
      omega) hall
  have heq : (([0].filterMap fun i => (xBudget.event i).map Ev.archDuration)).sum = 1 := rfl
  rw [heq] at hsum
  omega

/-- Budgets are independent: the budget run satisfies every other guarantee. -/
theorem budgetsMet_independent_core :
    (∀ j, j < guaranteeCount → j ≠ 14 → (GuaranteeList xBudget (some 0) (fun _ => some 0) (fun _ => true) (fun _ => false))[j]!) ∧
    ¬ (GuaranteeList xBudget (some 0) (fun _ => some 0) (fun _ => true) (fun _ => false))[14]! := by
  refine ⟨?_, ?_⟩
  · intro j hj hne
    have hj' : j < 19 := hj
    interval_cases j
    · show xBudget.WellFormed; exact xBudget_wf
    · show Spatial xBudget; exact xBudget_rest.1
    · show Temporal xBudget; exact xBudget_temporal
    · show Disjoint xBudget; exact xBudget_rest.2.1
    · show RaceFree xBudget; exact xBudget_rest.2.2.1
    · show Current xBudget; exact xBudget_rest.2.2.2.1
    · show NoLeak xBudget; exact xBudget_rest.2.2.2.2.1
    · show Confined xBudget; exact xBudget_rest.2.2.2.2.2.1
    · show LockDiscipline xBudget; exact xBudget_rest.2.2.2.2.2.2.1
    · show AskProvenance xBudget; exact xBudget_rest.2.2.2.2.2.2.2.1
    · show ConstTime xBudget (some 0); exact xBudget_rest.2.2.2.2.2.2.2.2.1
    · show NoDownFlow xBudget; exact xBudget_rest.2.2.2.2.2.2.2.2.2.1
    · show CryptoHygiene xBudget; exact xBudget_rest.2.2.2.2.2.2.2.2.2.2.1
    · show Erasure xBudget (fun _ => false); exact xBudget_rest.2.2.2.2.2.2.2.2.2.2.2
    · exact (hne rfl).elim
    · show Required xBudget; exact required_ofList _ _ rfl
    · show CrashConsistent xBudget (fun _ => true); exact crash_ofList _ _ rfl
    · show LockExclusive xBudget; exact exclusive_ofList _ _ rfl
    · show ReadsFromReal xBudget; exact readsFromReal_ofList _ _ rfl
  · show ¬ BudgetsMet xBudget (fun _ => some 0); exact xBudget_viol

theorem budgetsMet_independent : ∃ x d budget recover outside,
    (∀ j, j < guaranteeCount → j ≠ 14 → (GuaranteeList x d budget recover outside)[j]!) ∧
    ¬ (GuaranteeList x d budget recover outside)[14]! :=
  ⟨xBudget, some 0, fun _ => some 0, fun _ => true, fun _ => false, budgetsMet_independent_core⟩

end Gabbro.Core.Axiomatic
