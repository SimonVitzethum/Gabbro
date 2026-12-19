module

public import Core.Trusted.Proofs.Axiomatic.NoRf
public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBBase
import Init.Omega
import Mathlib.Tactic.IntervalCases

/-
  Independence of guarantee 17 of machine B (`NonVacuous.GuaranteeList`): no downward
  flow. The witness sends a labelled message down a lower channel without a release;
  its only effect carries no authorisation.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The event list for flow independence: one unreleased downward send. -/
def evsN : List Ev := [.send 0 ⟨0, 5, 42⟩ 3 false none]

/-- The run for flow independence. -/
def xFlow : Execution := Execution.ofList evsN (fun _ => 0)

/-- The only event of the flow run is its send. -/
theorem xFlow_cases : ∀ i (e : Ev), xFlow.event i = some e →
    i = 0 ∧ e = .send 0 ⟨0, 5, 42⟩ 3 false none := by
  intro i e h
  have h' : ([.send 0 ⟨0, 5, 42⟩ 3 false none] : List Ev)[i]? = some e := h
  have hlt : i < 1 := (List.getElem?_eq_some_iff.mp h').1
  interval_cases i
  simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
  exact ⟨rfl, h'.symm⟩

/-- Membership in the flow list is the send. -/
theorem xFlow_mem_cases : ∀ {e : Ev}, e ∈ evsN → e = .send 0 ⟨0, 5, 42⟩ 3 false none := by
  intro e he
  simp only [evsN, List.mem_cons, List.not_mem_nil, or_false] at he
  exact he

/-- An event of the flow run lies in its list. -/
theorem xFlow_mem_of {l : Nat} {e : Ev} (h : xFlow.event l = some e) : e ∈ evsN :=
  List.mem_of_getElem? h

/-- The flow run has no synchronisation. -/
theorem xFlow_noSw : ∀ i j, ¬ Sw xFlow i j := by
  intro i j h
  rcases h with ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, hw1, hw2⟩ | h | ⟨c, c', d, e, _, hi, hj⟩ |
    ⟨c, c', hi, hj⟩ |
    ⟨_, ⟨_, _, _, _, hi, _⟩ | ⟨_, _, _, _, hi, _⟩⟩ | ⟨_, _, _, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _, _, hi, _, _, _, _, _⟩ |
    ⟨_, _, _, _, _, _, hi, _, _, _, _, _⟩
  · have hc := xFlow_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · rcases h with ⟨_, ⟨_, _, _, _, hi, _, _⟩ | ⟨_, _, _, hi, _⟩ | ⟨_, _, _, _, _, _, hi, _, _⟩ | ⟨_, hi⟩ |
      ⟨_, _, _, _, _, hi, _, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hi, _⟩ | ⟨_, _, _, _, hi, _⟩ | ⟨hi, _⟩ | ⟨_, _, _, hi, _⟩⟩
    all_goals
      have hc := xFlow_cases _ _ hi
      rcases hc with ⟨_, heq⟩
      cases heq
  · have hc := xFlow_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · have hc := xFlow_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · have hc := xFlow_cases _ _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · have hc := xFlow_cases _ _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · have hc := xFlow_cases _ _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · have hc := xFlow_cases _ _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · have hc := xFlow_cases _ _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · have hc := xFlow_cases _ _ hi
    rcases hc with ⟨_, heq⟩
    cases heq

/-- The flow run is well formed. -/
theorem xFlow_wf : xFlow.WellFormed := ofList_wellFormed _ _ xFlow_noSw

/-- The flow run gives away no handle. -/
theorem xFlow_noGives : ∀ c h s, ¬ xFlow.Gives c h s := by
  intro c h s hg
  simp only [Execution.Gives] at hg
  rcases hg with ⟨size, owner, label, kind, purpose, dur, _, _, heq, _⟩ | ⟨d, a, _, heq⟩ | ⟨d, _, heq⟩ | ⟨h0, heq, _, _, _⟩ | ⟨_, _, heq, _⟩ <;>
    rcases xFlow_mem_cases (xFlow_mem_of heq) with h <;> cases h

/-- The flow run ends no cell. -/
theorem xFlow_noEnds : ∀ f base gen, ¬ xFlow.Ends f base gen := by
  intro f base gen hE
  simp only [Execution.Ends] at hE
  rcases hE with ⟨c, h, d, _, heq, _, _⟩ | ⟨c, h, heq, _, _⟩ | ⟨c, h, heq, _, _⟩ <;>
    rcases xFlow_mem_cases (xFlow_mem_of heq) with h <;> cases h

/-- The flow run is temporally safe. -/
theorem xFlow_temporal : Temporal xFlow := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i ev c h hi hu
    have hc := xFlow_cases i _ hi
    rcases hc with ⟨rfl, rfl⟩
    exact (hu : False).elim
  · intro i c key dest hev
    rcases xFlow_cases i _ hev with ⟨rfl, heq⟩ <;> cases heq
  · intro i c key nl v purpose algo dur nf hev
    rcases xFlow_cases i _ hev with ⟨rfl, heq⟩ <;> cases heq
  · intro f g base gen hf hg
    exact (xFlow_noEnds f base gen hf).elim
  · intro a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2 hca hcb
    obtain ⟨c, dur, _, _, heq⟩ := hca
    have hc := xFlow_cases a _ heq
    rcases hc with ⟨_, heq2⟩
    cases heq2

/-- The flow run satisfies every memory, effect and lock guarantee. -/
theorem xFlow_memory :
    Spatial xFlow ∧ Disjoint xFlow ∧ RaceFree xFlow ∧ NoLeak xFlow ∧ Confined xFlow ∧ LockDiscipline xFlow ∧ AskProvenance xFlow ∧ ConstTime xFlow (some 0) := by
  have hsize : ∀ a b s g o l k p, xFlow.Created a b s g o l k p →
      0 < s ∧ b + s ≤ 2 ^ 64 := by
    intro a b s g o l k p ha
    obtain ⟨c, dur, _, _, heq⟩ := ha
    have hc := xFlow_cases a _ heq
    rcases hc with ⟨_, heq2⟩
    cases heq2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, spatialCompare_ofList _ _ rfl⟩
    intro i h e a d hi
    have hc := xFlow_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · refine ⟨hsize, ?_⟩
    intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne h1 h2
    obtain ⟨c, dur, _, _, heq⟩ := ha
    have hc := xFlow_cases a _ heq
    rcases hc with ⟨_, heq2⟩
    cases heq2
  · intro i j h1 e1 a1 d1 h2 e2 a2 d2 hi hj hctx hlo hwr hat
    have hc := xFlow_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i c h hi hh
      have hc := xFlow_cases i _ hi
      rcases hc with ⟨_, heq⟩
      cases heq
    · intro i c l r hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        have hc := xFlow_cases i _ hi
        rcases hc with ⟨_, heq⟩
        cases heq
      · intro w hw hwi
        have hc := xFlow_cases i _ hi
        rcases hc with ⟨_, heq⟩
        cases heq
    · intro i c d h hi hh
      have hc := xFlow_cases i _ hi
      rcases hc with ⟨_, heq⟩
      cases heq
    · intro i c d l r hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        have hc := xFlow_cases i _ hi
        rcases hc with ⟨_, heq⟩
        cases heq
      · intro w hw hwi
        have hc := xFlow_cases i _ hi
        rcases hc with ⟨_, heq⟩
        cases heq
    · intro i c₀ c hsx l r hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        have hc := xFlow_cases i _ hi
        rcases hc with ⟨_, heq⟩
        cases heq
      · intro w hw hwi
        have hc := xFlow_cases i _ hi
        rcases hc with ⟨_, heq⟩
        cases heq
  · intro i c d h a shp hi
    have hc := xFlow_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · constructor
    · intro i c l rank hi
      have hc := xFlow_cases i _ hi
      rcases hc with ⟨_, heq⟩
      cases heq
    · intro i c l hi
      have hc := xFlow_cases i _ hi
      rcases hc with ⟨_, heq⟩
      cases heq
  · intro _ _ i c m _ _ hi
    have hc := xFlow_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · intro i c a b dur _ _ _ hi
    have hc := xFlow_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq

/-- The flow run is current, keeps hygiene and secrets, and meets its budgets. -/
theorem xFlow_rest : Current xFlow ∧ CryptoHygiene xFlow ∧ Erasure xFlow (fun _ => false) ∧
    BudgetsMet xFlow (fun _ => some 0) := by
  have hnw : ∀ i c key dest, xFlow.event i ≠ some (.wrap c key dest) := by
    intro i c key dest hi
    have hc := xFlow_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · intro i c a b dur fa fb hct
    constructor <;> intro n size owner label purpose hc
    · have hc := xFlow_cases i _ hct
      rcases hc with ⟨_, heq⟩
      cases heq
    · have hc := xFlow_cases i _ hct
      rcases hc with ⟨_, heq⟩
      cases heq
  · intro i c key dest hi
    have hc := xFlow_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · refine ⟨fun i c d' hi => ?_, fun i c d' hi => ?_⟩
    all_goals
      have hc := xFlow_cases i _ hi
      rcases hc with ⟨_, heq⟩
      cases heq
  · exact ofList_budgetsMet _ 0 0
      (by intro e he
          rcases xFlow_mem_cases he with rfl
          exact le_rfl)
      (by show (0:ℕ) ≤ 0; omega)

/-- The flow run violates no downward flow: its label exceeds the channel without release. -/
theorem xFlow_viol : ¬ NoDownFlow xFlow := by
  intro h
  have h5 : Flows 5 3 := h 0 0 ⟨0, 5, 42⟩ 3 false none rfl
  exact absurd h5 (by decide)

/-- No downward flow is independent: the flow run satisfies every other guarantee. -/
theorem noDownFlow_independent_core :
    (∀ j, j < guaranteeCount → j ≠ 11 → (GuaranteeList xFlow (some 0) (fun _ => some 0) (fun _ => true) (fun _ => false))[j]!) ∧
    ¬ (GuaranteeList xFlow (some 0) (fun _ => some 0) (fun _ => true) (fun _ => false))[11]! := by
  refine ⟨?_, ?_⟩
  · intro j hj hne
    have hj' : j < 19 := hj
    interval_cases j
    · show xFlow.WellFormed; exact xFlow_wf
    · show Spatial xFlow; exact xFlow_memory.1
    · show Temporal xFlow; exact xFlow_temporal
    · show Disjoint xFlow; exact xFlow_memory.2.1
    · show RaceFree xFlow; exact xFlow_memory.2.2.1
    · show Current xFlow; exact xFlow_rest.1
    · show NoLeak xFlow; exact xFlow_memory.2.2.2.1
    · show Confined xFlow; exact xFlow_memory.2.2.2.2.1
    · show LockDiscipline xFlow; exact xFlow_memory.2.2.2.2.2.1
    · show AskProvenance xFlow; exact xFlow_memory.2.2.2.2.2.2.1
    · show ConstTime xFlow (some 0); exact xFlow_memory.2.2.2.2.2.2.2
    · exact (hne rfl).elim
    · show CryptoHygiene xFlow; exact xFlow_rest.2.1
    · show Erasure xFlow (fun _ => false); exact xFlow_rest.2.2.1
    · show BudgetsMet xFlow (fun _ => some 0); exact xFlow_rest.2.2.2
    · show Required xFlow; exact required_ofList _ _ rfl
    · show CrashConsistent xFlow (fun _ => true); exact crash_ofList _ _ rfl
    · show LockExclusive xFlow; exact exclusive_ofList _ _ rfl
    · show ReadsFromReal xFlow; exact readsFromReal_ofList _ _ rfl
  · show ¬ NoDownFlow xFlow; exact xFlow_viol
  refine ⟨?_, ⟨?_, ?_, ?_, ?_, (CryptoHygiene.wrapClauses_of_noWrap hnw).1, (CryptoHygiene.wrapClauses_of_noWrap hnw).2.1, ⟨(CryptoHygiene.wrapClauses_of_noWrap hnw).2.2, ?_⟩⟩, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro i h e a d hi
      have hc := xFlow_cases i _ hi
      rcases hc with ⟨_, heq⟩
      cases heq
    · intro i c m ch r a hi
      have hc := xFlow_cases i _ hi
      rcases hc with ⟨rfl, heq⟩
      rw [Ev.send.injEq] at heq
      cases heq.2.2.2.2
    · intro i c d h a shp hi
      have hc := xFlow_cases i _ hi
      rcases hc with ⟨_, heq⟩
      cases heq
  · intro i h e a d hi n size owner label purpose hc
    obtain ⟨c, dur, _, _, heq⟩ := hc
    have hcases := xFlow_cases n _ heq
    rcases hcases with ⟨_, heq2⟩
    cases heq2
  · intro i c key nonce purpose algo d nf hi
    have hc := xFlow_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · intro i hi
    have hc := xFlow_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · intro i c a b dur fa fb hct
    constructor <;> intro n size owner label purpose hc
    · have hc := xFlow_cases i _ hct
      rcases hc with ⟨_, heq⟩
      cases heq
    · have hc := xFlow_cases i _ hct
      rcases hc with ⟨_, heq⟩
      cases heq
  · intro i c key dest hi
    have hc := xFlow_cases i _ hi
    rcases hc with ⟨_, heq⟩
    cases heq
  · refine ⟨fun i c d' hi => ?_, fun i c d' hi => ?_⟩
    all_goals
      have hc := xFlow_cases i _ hi
      rcases hc with ⟨_, heq⟩
      cases heq
  · exact ofList_budgetsMet _ 0 0
      (by intro e he
          rcases xFlow_mem_cases he with rfl
          exact le_rfl)
      (by show (0:ℕ) ≤ 0; omega)

/-- The flow run violates no downward flow: its label exceeds the channel without release. -/
theorem xFlow_viol : ¬ NoDownFlow xFlow := by
  intro h
  have h5 : Flows 5 3 := h 0 0 ⟨0, 5, 42⟩ 3 false none rfl
  exact absurd h5 (by decide)

/-- No downward flow is independent: the flow run satisfies every other guarantee. -/
theorem noDownFlow_independent_core :
    (∀ j, j < guaranteeCount → j ≠ 11 → (GuaranteeList xFlow (some 0) (fun _ => some 0) (fun _ => true) (fun _ => false))[j]!) ∧
    ¬ (GuaranteeList xFlow (some 0) (fun _ => some 0) (fun _ => true) (fun _ => false))[11]! := by
  refine ⟨?_, ?_⟩
  · intro j hj hne
    have hj' : j < 19 := hj
    interval_cases j
    · show xFlow.WellFormed; exact xFlow_wf
    · show Spatial xFlow; exact xFlow_memory.1
    · show Temporal xFlow; exact xFlow_temporal
    · show Disjoint xFlow; exact xFlow_memory.2.1
    · show RaceFree xFlow; exact xFlow_memory.2.2.1
    · show Current xFlow; exact xFlow_rest.1
    · show NoLeak xFlow; exact xFlow_memory.2.2.2.1
    · show Confined xFlow; exact xFlow_memory.2.2.2.2.1
    · show LockDiscipline xFlow; exact xFlow_memory.2.2.2.2.2.1
    · show AskProvenance xFlow; exact xFlow_memory.2.2.2.2.2.2.1
    · show ConstTime xFlow (some 0); exact xFlow_memory.2.2.2.2.2.2.2
    · exact (hne rfl).elim
    · show CryptoHygiene xFlow; exact xFlow_rest.2.1
    · show Erasure xFlow (fun _ => false); exact xFlow_rest.2.2.1
    · show BudgetsMet xFlow (fun _ => some 0); exact xFlow_rest.2.2.2
    · show Required xFlow; exact required_ofList _ _ rfl
    · show CrashConsistent xFlow (fun _ => true); exact crash_ofList _ _ rfl
    · show LockExclusive xFlow; exact exclusive_ofList _ _ rfl
    · show ReadsFromReal xFlow; exact readsFromReal_ofList _ _ rfl
  · show ¬ NoDownFlow xFlow; exact xFlow_viol

theorem noDownFlow_independent : ∃ x d budget recover outside,
    (∀ j, j < guaranteeCount → j ≠ 11 → (GuaranteeList x d budget recover outside)[j]!) ∧
    ¬ (GuaranteeList x d budget recover outside)[11]! :=
  ⟨xFlow, some 0, fun _ => some 0, fun _ => true, fun _ => false, noDownFlow_independent_core⟩

end Gabbro.Core.Axiomatic
