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

theorem guardedNumericFactAgreement : GuardedNumericFactAgreementAussage := by
  intro code b relevant
  cases b with
  | liesArray base element count =>
      unfold guardedNumericFact NumericFact.check pruefeBedarf
      cases h : umgebungInt code (base + 1) with
      | none => simp [h]
      | some pair =>
          rcases pair with ⟨lo, hi⟩
          simp only [h, Option.bind_some, Option.any_some, checkIndex, Interval.point]
          by_cases hp : 0 ≤ lo <;> by_cases hq : hi < (count : Int) <;> simp [hp, hq]
  | textIndex base capacity =>
      unfold guardedNumericFact NumericFact.check pruefeBedarf
      cases hT : umgebungText code base with
      | none => simp [hT]
      | some text =>
          rcases text with ⟨minLength, maxLength⟩
          cases hI : umgebungInt code (base + 1) with
          | none => simp [hT, hI]
          | some pair =>
              rcases pair with ⟨lo, hi⟩
              simp only [hT, hI, Option.bind_some, Option.any_some, checkIndex]
              by_cases hp : 0 ≤ lo <;> by_cases hq : hi < (minLength : Int) <;> simp [hp, hq]
  | substring base capacity =>
      unfold guardedNumericFact NumericFact.check pruefeBedarf
      cases hT : umgebungText code base with
      | none => simp [hT]
      | some text =>
          rcases text with ⟨minLength, maxLength⟩
          cases hFirst : umgebungInt code (base + 1) with
          | none => simp [hT, hFirst]
          | some pair =>
              rcases pair with ⟨loFirst, hiFirst⟩
              cases hLast : umgebungInt code (base + 2) with
              | none => simp [hT, hFirst, hLast]
              | some pair =>
                  rcases pair with ⟨loLast, hiLast⟩
                  simp only [hT, hFirst, hLast, Option.bind_some, Option.any_some, Span.check]
                  by_cases hp : 0 ≤ loFirst <;> by_cases hq : hiFirst ≤ loLast <;>
                    by_cases hr : hiLast ≤ (minLength : Int) <;> simp [hp, hq, hr]
  | _ => cases relevant

end Gabbro.Core.Ast.InternalState
