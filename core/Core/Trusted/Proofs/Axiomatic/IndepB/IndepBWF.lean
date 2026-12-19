module

public import Core.Trusted.Proofs.Axiomatic.NoRf
public import Core.Trusted.Proofs.Axiomatic.IndepB.IndepBBase
import Init.Omega
import Mathlib.Tactic.IntervalCases

/-
  Independence of guarantee 0 of machine B (NonVacuous.GuaranteeList): well-formedness
  itself. The well-formedness witness keeps an empty event graph but a cyclic program
  order, so every event-based guarantee holds vacuously while poIrrefl fails.
  Split from IndepBBudgetWF (the budget witness) by a pure move.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The ill-formed run: no events, but program order relates everything to everything. -/
def xWfBad : Execution :=
  { size := 0, event := fun _ => none, po := fun _ _ => True, handoff := fun _ _ => False,
    domain0 := fun _ => 0 }

/-- The ill-formed run has no events. -/
theorem xWfBad_event (i : Nat) : xWfBad.event i = none := rfl

/-- Every event-based guarantee holds vacuously over the ill-formed run. -/
theorem xWfBad_rest : Spatial xWfBad ∧ Temporal xWfBad ∧ Disjoint xWfBad ∧ RaceFree xWfBad ∧
    Current xWfBad ∧ NoLeak xWfBad ∧ Confined xWfBad ∧
    LockDiscipline xWfBad ∧ AskProvenance xWfBad ∧ ConstTime xWfBad (some 0) ∧
    NoDownFlow xWfBad ∧ CryptoHygiene xWfBad ∧ Erasure xWfBad (fun _ => false) ∧
    BudgetsMet xWfBad (fun _ => some 0) := by
  have hsize : ∀ a b s g o l k p, xWfBad.Created a b s g o l k p →
      0 < s ∧ b + s ≤ 2 ^ 64 := by
    intro a b s g o l k p ha
    obtain ⟨c, dur, _, _, heq⟩ := ha
    rw [xWfBad_event] at heq
    cases heq
  refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, fun i _ _ _ _ _ _ hi => by rw [xWfBad_event] at hi; cases hi⟩
    intro i h e a d hi
    rw [xWfBad_event] at hi
    cases hi
  · intro i ev c h hi hu
    rw [xWfBad_event] at hi
    cases hi
  · intro i c key dest hi
    rw [xWfBad_event] at hi
    cases hi
  · intro i c key nl v purpose algo dur nf hi
    rw [xWfBad_event] at hi
    cases hi
  · intro f g base gen hf hg
    simp only [Execution.Ends] at hf
    rcases hf with ⟨c, h, d, _, heq, _, _⟩ | ⟨c, h, heq, _, _⟩ | ⟨c, h, heq, _, _⟩ <;>
      rw [xWfBad_event] at heq <;> cases heq
  · intro a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2 hca hcb
    obtain ⟨c, dur, _, _, heq⟩ := hca
    rw [xWfBad_event] at heq
    cases heq
  · refine ⟨hsize, ?_⟩
    intro a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2 ha hb hne h1 h2
    obtain ⟨c, dur, _, _, heq⟩ := ha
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
    · intro i c d h a shp hi
      rw [xWfBad_event] at hi
      cases hi
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i c h hi hh
      rw [xWfBad_event] at hi
      cases hi
    · intro i c l r hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        rw [xWfBad_event] at hi
        cases hi
      · intro w hw hwi
        rw [xWfBad_event] at hi
        cases hi
    · intro i c d h hi hh
      rw [xWfBad_event] at hi
      cases hi
    · intro i c d l r hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        rw [xWfBad_event] at hi
        cases hi
      · intro w hw hwi
        rw [xWfBad_event] at hi
        cases hi
    · intro i c₀ c hsx l r hi
      refine ⟨?_, ?_⟩
      · intro a ha hai
        rw [xWfBad_event] at hi
        cases hi
      · intro w hw hwi
        rw [xWfBad_event] at hi
        cases hi
  · intro i c d h a shp hi
    rw [xWfBad_event] at hi
    cases hi
  · constructor
    · intro i c l rank hi
      rw [xWfBad_event] at hi
      cases hi
    · intro i c l hi
      rw [xWfBad_event] at hi
      cases hi
  · intro _ _ i c m _ _ hi
    rw [xWfBad_event] at hi
    cases hi
  · intro i c a b dur _ _ _ hi
    rw [xWfBad_event] at hi
    cases hi
  · intro i c m ch r a hi
    rw [xWfBad_event] at hi
    cases hi
  have hnw : ∀ i c key dest, xWfBad.event i ≠ some (.wrap c key dest) := by
      intro i c key dest hi
      rw [xWfBad_event] at hi
      cases hi
    · intro i c a b dur fa fb hct
      constructor <;> intro n size owner label purpose hc
      · rw [xWfBad_event] at hct
        cases hct
      · rw [xWfBad_event] at hct
        cases hct
    · intro i c key dest hi
      rw [xWfBad_event] at hi
      cases hi
  · refine ⟨fun i c d' hi => ?_, fun i c d' hi => ?_⟩
    all_goals
      rw [xWfBad_event] at hi
      cases hi
  · intro d b hb is hnodup _ hall
    have hzero : (is.filterMap fun i => (xWfBad.event i).map Ev.archDuration).sum = 0 := by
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
theorem wellFormed_independent_core :
    (∀ j, j < guaranteeCount → j ≠ 0 → (GuaranteeList xWfBad (some 0) (fun _ => some 0) (fun _ => true) (fun _ => false))[j]!) ∧
    ¬ (GuaranteeList xWfBad (some 0) (fun _ => some 0) (fun _ => true) (fun _ => false))[0]! := by
  refine ⟨?_, ?_⟩
  · intro j hj hne
    have hj' : j < 19 := hj
    interval_cases j
    · exact (hne rfl).elim
    · show Spatial xWfBad; exact xWfBad_rest.1
    · show Temporal xWfBad; exact xWfBad_rest.2.1
    · show Disjoint xWfBad; exact xWfBad_rest.2.2.1
    · show RaceFree xWfBad; exact xWfBad_rest.2.2.2.1
    · show Current xWfBad; exact xWfBad_rest.2.2.2.2.1
    · show NoLeak xWfBad; exact xWfBad_rest.2.2.2.2.2.1
    · show Confined xWfBad; exact xWfBad_rest.2.2.2.2.2.2.1
    · show LockDiscipline xWfBad; exact xWfBad_rest.2.2.2.2.2.2.2.1
    · show AskProvenance xWfBad; exact xWfBad_rest.2.2.2.2.2.2.2.2.1
    · show ConstTime xWfBad (some 0); exact xWfBad_rest.2.2.2.2.2.2.2.2.2.1
    · show NoDownFlow xWfBad; exact xWfBad_rest.2.2.2.2.2.2.2.2.2.2.1
    · show CryptoHygiene xWfBad; exact xWfBad_rest.2.2.2.2.2.2.2.2.2.2.2.1
    · show Erasure xWfBad (fun _ => false); exact xWfBad_rest.2.2.2.2.2.2.2.2.2.2.2.2.1
    · show BudgetsMet xWfBad (fun _ => some 0); exact xWfBad_rest.2.2.2.2.2.2.2.2.2.2.2.2.2
    · show Required xWfBad
      intro i c p hi
      rw [xWfBad_event] at hi
      cases hi
    · show CrashConsistent xWfBad (fun _ => true)
      intro i hi
      rw [xWfBad_event] at hi
      cases hi
    · show LockExclusive xWfBad
      intro i j c c' l r r' hi
      rw [xWfBad_event] at hi
      cases hi
    · show ReadsFromReal xWfBad
      exact readsFromReal_of_noRf fun _ _ hi => by rw [xWfBad_event] at hi; cases hi
  · show ¬ xWfBad.WellFormed; exact xWfBad_viol
  · refine ⟨?_, ?_, ?_, ?_, (CryptoHygiene.wrapClauses_of_noWrap hnw).1, (CryptoHygiene.wrapClauses_of_noWrap hnw).2.1, ⟨(CryptoHygiene.wrapClauses_of_noWrap hnw).2.2, ?_⟩⟩
    · intro i h e a d hi n size owner label purpose hc
      obtain ⟨c, dur, _, _, heq⟩ := hc
      rw [xWfBad_event] at heq
      cases heq
    · intro i c key nonce purpose algo d nf hi
      rw [xWfBad_event] at hi
      cases hi
    · intro i hi
      rw [xWfBad_event] at hi
      cases hi
    · intro i c a b dur fa fb hct
      constructor <;> intro n size owner label purpose hc
      · rw [xWfBad_event] at hct
        cases hct
      · rw [xWfBad_event] at hct
        cases hct
    · intro i c key dest hi
      rw [xWfBad_event] at hi
      cases hi
  · refine ⟨fun i c d' hi => ?_, fun i c d' hi => ?_⟩
    all_goals
      rw [xWfBad_event] at hi
      cases hi
  · intro d b hb is hnodup _ hall
    have hzero : (is.filterMap fun i => (xWfBad.event i).map Ev.archDuration).sum = 0 := by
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
theorem wellFormed_independent_core :
    (∀ j, j < guaranteeCount → j ≠ 0 → (GuaranteeList xWfBad (some 0) (fun _ => some 0) (fun _ => true) (fun _ => false))[j]!) ∧
    ¬ (GuaranteeList xWfBad (some 0) (fun _ => some 0) (fun _ => true) (fun _ => false))[0]! := by
  refine ⟨?_, ?_⟩
  · intro j hj hne
    have hj' : j < 19 := hj
    interval_cases j
    · exact (hne rfl).elim
    · show Spatial xWfBad; exact xWfBad_rest.1
    · show Temporal xWfBad; exact xWfBad_rest.2.1
    · show Disjoint xWfBad; exact xWfBad_rest.2.2.1
    · show RaceFree xWfBad; exact xWfBad_rest.2.2.2.1
    · show Current xWfBad; exact xWfBad_rest.2.2.2.2.1
    · show NoLeak xWfBad; exact xWfBad_rest.2.2.2.2.2.1
    · show Confined xWfBad; exact xWfBad_rest.2.2.2.2.2.2.1
    · show LockDiscipline xWfBad; exact xWfBad_rest.2.2.2.2.2.2.2.1
    · show AskProvenance xWfBad; exact xWfBad_rest.2.2.2.2.2.2.2.2.1
    · show ConstTime xWfBad (some 0); exact xWfBad_rest.2.2.2.2.2.2.2.2.2.1
    · show NoDownFlow xWfBad; exact xWfBad_rest.2.2.2.2.2.2.2.2.2.2.1
    · show CryptoHygiene xWfBad; exact xWfBad_rest.2.2.2.2.2.2.2.2.2.2.2.1
    · show Erasure xWfBad (fun _ => false); exact xWfBad_rest.2.2.2.2.2.2.2.2.2.2.2.2.1
    · show BudgetsMet xWfBad (fun _ => some 0); exact xWfBad_rest.2.2.2.2.2.2.2.2.2.2.2.2.2
    · show Required xWfBad
      intro i c p hi
      rw [xWfBad_event] at hi
      cases hi
    · show CrashConsistent xWfBad (fun _ => true)
      intro i hi
      rw [xWfBad_event] at hi
      cases hi
    · show LockExclusive xWfBad
      intro i j c c' l r r' hi
      rw [xWfBad_event] at hi
      cases hi
    · show ReadsFromReal xWfBad
      exact readsFromReal_of_noRf fun _ _ hi => by rw [xWfBad_event] at hi; cases hi
  · show ¬ xWfBad.WellFormed; exact xWfBad_viol

theorem wellFormed_independent : ∃ x d budget recover outside,
    (∀ j, j < guaranteeCount → j ≠ 0 → (GuaranteeList x d budget recover outside)[j]!) ∧
    ¬ (GuaranteeList x d budget recover outside)[0]! :=
  ⟨xWfBad, some 0, fun _ => some 0, fun _ => true, fun _ => false, wellFormed_independent_core⟩


end Gabbro.Core.Axiomatic
