/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/GuardedAgreement.lean
  Subject:   The numeric-fact certificate agrees with the checker's Boolean verdict
             for all three guarded instructions, including unknown operand hulls.
             The interval split keeps the correlated index endpoints; the span
             carries the shared slice endpoints. No definition or statement changes.
-/
module

public import Core.Ast.Aggregate.InternalState.StaticCheck

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog
open Ziel.Korrektheit.WaechterAnalyse

private theorem decideAndBool2 (p q : Prop) [Decidable p] [Decidable q] :
    (decide p && decide q) = decide (p ∧ q) := by
  by_cases hp : p <;> by_cases hq : q
  · rw [decide_eq_true_eq.mpr hp, decide_eq_true_eq.mpr hq, decide_eq_true_eq.mpr ⟨hp, hq⟩] <;> rfl
  · rw [decide_eq_true_eq.mpr hp, decide_eq_false_iff_not.mpr hq, decide_eq_false_iff_not.mpr (fun h => hq h.2)] <;> rfl
  · rw [decide_eq_false_iff_not.mpr hp, decide_eq_true_eq.mpr hq, decide_eq_false_iff_not.mpr (fun h => hp h.1)] <;> rfl
  · rw [decide_eq_false_iff_not.mpr hp, decide_eq_false_iff_not.mpr hq, decide_eq_false_iff_not.mpr (fun h => hp h.1)] <;> rfl

private theorem decideAndBool3 (p q r : Prop) [Decidable p] [Decidable q] [Decidable r] :
    (decide p && decide q && decide r) = decide (p ∧ q ∧ r) := by
  by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r
  · rw [decide_eq_true_eq.mpr hp, decide_eq_true_eq.mpr hq, decide_eq_true_eq.mpr hr, decide_eq_true_eq.mpr ⟨hp, hq, hr⟩] <;> rfl
  · rw [decide_eq_true_eq.mpr hp, decide_eq_true_eq.mpr hq, decide_eq_false_iff_not.mpr hr, decide_eq_false_iff_not.mpr (fun h => hr h.2.2)] <;> rfl
  · rw [decide_eq_true_eq.mpr hp, decide_eq_false_iff_not.mpr hq, decide_eq_true_eq.mpr hr, decide_eq_false_iff_not.mpr (fun h => hq h.2.1)] <;> rfl
  · rw [decide_eq_true_eq.mpr hp, decide_eq_false_iff_not.mpr hq, decide_eq_false_iff_not.mpr hr, decide_eq_false_iff_not.mpr (fun h => hq h.2.1)] <;> rfl
  · rw [decide_eq_false_iff_not.mpr hp, decide_eq_true_eq.mpr hq, decide_eq_true_eq.mpr hr, decide_eq_false_iff_not.mpr (fun h => hp h.1)] <;> rfl
  · rw [decide_eq_false_iff_not.mpr hp, decide_eq_true_eq.mpr hq, decide_eq_false_iff_not.mpr hr, decide_eq_false_iff_not.mpr (fun h => hp h.1)] <;> rfl
  · rw [decide_eq_false_iff_not.mpr hp, decide_eq_false_iff_not.mpr hq, decide_eq_true_eq.mpr hr, decide_eq_false_iff_not.mpr (fun h => hp h.1)] <;> rfl
  · rw [decide_eq_false_iff_not.mpr hp, decide_eq_false_iff_not.mpr hq, decide_eq_false_iff_not.mpr hr, decide_eq_false_iff_not.mpr (fun h => hp h.1)] <;> rfl

theorem guardedNumericFactAgreement : GuardedNumericFactAgreementAussage := by
  intro code b relevant
  cases b with
  | liesArray base element count =>
      unfold guardedNumericFact NumericFact.check pruefeBedarf
      cases h : umgebungInt code (base + 1) with
      | none => simp only [h, Option.bind_none, Option.any_none, pure, bind, Option.bind, id_eq]
      | some pair =>
          rcases pair with ⟨lo, hi⟩
          simp only [h, Option.bind_some, Option.any_some, pure, bind, Option.bind, id_eq, checkIndex, Interval.point]
          exact decideAndBool2 (0 ≤ lo) (hi < (count : Int))
  | textIndex base capacity =>
      unfold guardedNumericFact NumericFact.check pruefeBedarf
      cases hT : umgebungText code base with
      | none => simp only [hT, Option.bind_none, Option.any_none, pure, bind, Option.bind, id_eq]
      | some text =>
          rcases text with ⟨minLength, maxLength⟩
          cases hI : umgebungInt code (base + 1) with
          | none => simp only [hT, hI, Option.bind_none, Option.any_none, pure, bind, Option.bind, id_eq]
          | some pair =>
              rcases pair with ⟨lo, hi⟩
              simp only [hT, hI, Option.bind_some, Option.any_some, pure, bind, Option.bind, id_eq, checkIndex]
              exact decideAndBool2 (0 ≤ lo) (hi < (minLength : Int))
  | substring base capacity =>
      unfold guardedNumericFact NumericFact.check pruefeBedarf
      cases hT : umgebungText code base with
      | none => simp only [hT, Option.bind_none, Option.any_none, pure, bind, Option.bind, id_eq]
      | some text =>
          rcases text with ⟨minLength, maxLength⟩
          cases hFirst : umgebungInt code (base + 1) with
          | none => simp only [hT, hFirst, Option.bind_none, Option.any_none, pure, bind, Option.bind, id_eq]
          | some pair =>
              rcases pair with ⟨loFirst, hiFirst⟩
              cases hLast : umgebungInt code (base + 2) with
              | none => simp only [hT, hFirst, hLast, Option.bind_none, Option.any_none, pure, bind, Option.bind, id_eq]
              | some pair =>
                  rcases pair with ⟨loLast, hiLast⟩
                  simp only [hT, hFirst, hLast, Option.bind_some, Option.any_some, pure, bind, Option.bind, id_eq, Span.check]
                  exact decideAndBool3 (0 ≤ loFirst) (hiFirst ≤ loLast) (hiLast ≤ (minLength : Int))
  | _ => cases relevant

end Gabbro.Core.Ast.InternalState
