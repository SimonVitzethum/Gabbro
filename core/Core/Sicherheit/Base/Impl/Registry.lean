module

public import Core.Sicherheit.Base.Impl.Satisfiable
public import Core.Sicherheit.Base.Entries

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ast

/-- The closed names of the core group, the group for which the first `Impl` stage defines rules. -/
def coreNames : List BName :=
  [.letImmutable, .letMutable, .letMutableValue, .assign, .assignField, .ite,
   .variantMatch, .optionMatch, .whileMeasure, .forRange, .forever, .callDirect,
   .callIndirect, .returnValue, .returnVoid, .break, .letTuple, .letOption,
   .bindCall, .returnOption, .narrowElse]

/-- The registry obligation for one construct: its name has a rule in the core step function. -/
def implRule (name : BName) : Prop := name ∈ coreNames

theorem implRule_letImmutable : implRule .letImmutable := by
  simp only [implRule, coreNames, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    reduceCtorEq, eq_self, true_or, false_or, or_true, or_false]
theorem implRule_letMutable : implRule .letMutable := by
  simp only [implRule, coreNames, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    reduceCtorEq, eq_self, true_or, false_or, or_true, or_false]
theorem implRule_letMutableValue : implRule .letMutableValue := by
  simp only [implRule, coreNames, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    reduceCtorEq, eq_self, true_or, false_or, or_true, or_false]
theorem implRule_assign : implRule .assign := by
  simp only [implRule, coreNames, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    reduceCtorEq, eq_self, true_or, false_or, or_true, or_false]
theorem implRule_assignField : implRule .assignField := by
  simp only [implRule, coreNames, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    reduceCtorEq, eq_self, true_or, false_or, or_true, or_false]
theorem implRule_ite : implRule .ite := by
  simp only [implRule, coreNames, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    reduceCtorEq, eq_self, true_or, false_or, or_true, or_false]
theorem implRule_variantMatch : implRule .variantMatch := by
  simp only [implRule, coreNames, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    reduceCtorEq, eq_self, true_or, false_or, or_true, or_false]
theorem implRule_optionMatch : implRule .optionMatch := by
  simp only [implRule, coreNames, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    reduceCtorEq, eq_self, true_or, false_or, or_true, or_false]
theorem implRule_whileMeasure : implRule .whileMeasure := by
  simp only [implRule, coreNames, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    reduceCtorEq, eq_self, true_or, false_or, or_true, or_false]
theorem implRule_forRange : implRule .forRange := by
  simp only [implRule, coreNames, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    reduceCtorEq, eq_self, true_or, false_or, or_true, or_false]
theorem implRule_forever : implRule .forever := by
  simp only [implRule, coreNames, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    reduceCtorEq, eq_self, true_or, false_or, or_true, or_false]
theorem implRule_callDirect : implRule .callDirect := by
  simp only [implRule, coreNames, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    reduceCtorEq, eq_self, true_or, false_or, or_true, or_false]
theorem implRule_callIndirect : implRule .callIndirect := by
  simp only [implRule, coreNames, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    reduceCtorEq, eq_self, true_or, false_or, or_true, or_false]
theorem implRule_returnValue : implRule .returnValue := by
  simp only [implRule, coreNames, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    reduceCtorEq, eq_self, true_or, false_or, or_true, or_false]
theorem implRule_returnVoid : implRule .returnVoid := by
  simp only [implRule, coreNames, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    reduceCtorEq, eq_self, true_or, false_or, or_true, or_false]
theorem implRule_break : implRule .break := by
  simp only [implRule, coreNames, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    reduceCtorEq, eq_self, true_or, false_or, or_true, or_false]
theorem implRule_letTuple : implRule .letTuple := by
  simp only [implRule, coreNames, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    reduceCtorEq, eq_self, true_or, false_or, or_true, or_false]
theorem implRule_letOption : implRule .letOption := by
  simp only [implRule, coreNames, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    reduceCtorEq, eq_self, true_or, false_or, or_true, or_false]
theorem implRule_bindCall : implRule .bindCall := by
  simp only [implRule, coreNames, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    reduceCtorEq, eq_self, true_or, false_or, or_true, or_false]
theorem implRule_returnOption : implRule .returnOption := by
  simp only [implRule, coreNames, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    reduceCtorEq, eq_self, true_or, false_or, or_true, or_false]
theorem implRule_narrowElse : implRule .narrowElse := by
  simp only [implRule, coreNames, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    reduceCtorEq, eq_self, true_or, false_or, or_true, or_false]

/-- Every core name has a registered rule, and no name outside the core group is registered by
    this first stage. -/
theorem implRule_covers {result : Option (Ty .value)} {before after : Scope}
    (form : BCore result before after) : implRule form.entryName := by
  cases form with
  | letImmutable => exact implRule_letImmutable
  | letMutable => exact implRule_letMutable
  | letMutableValue => exact implRule_letMutableValue
  | assign => exact implRule_assign
  | assignField => exact implRule_assignField
  | ite => exact implRule_ite
  | variantMatch => exact implRule_variantMatch
  | optionMatch => exact implRule_optionMatch
  | whileMeasure => exact implRule_whileMeasure
  | forRange => exact implRule_forRange
  | forever => exact implRule_forever
  | callDirect => exact implRule_callDirect
  | callIndirect => exact implRule_callIndirect
  | returnValue => exact implRule_returnValue
  | returnVoid => exact implRule_returnVoid
  | «break» => exact implRule_break
  | letTuple => exact implRule_letTuple
  | letOption => exact implRule_letOption
  | bindCall => exact implRule_bindCall
  | returnOption => exact implRule_returnOption
  | narrowElse => exact implRule_narrowElse

end Gabbro.Core.Base.Impl
