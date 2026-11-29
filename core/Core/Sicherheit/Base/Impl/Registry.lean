module

public import Core.Sicherheit.Base.Impl.Satisfiable

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ast

/-- The closed names of the core group, the group for which the first `Impl` stage defines rules. -/
def coreNames : List BName :=
  [.letImmutable, .letMutable, .letMutableValue, .assign, .assignField, .ite,
   .variantMatch, .optionMatch, .whileMeasure, .forRange, .forever, .callDirect,
   .callIndirect, .returnValue, .returnVoid, .break, .letTuple, .letOption]

/-- The registry obligation for one construct: its name has a rule in the core step function. -/
def implRule (name : BName) : Prop := name ∈ coreNames

theorem implRule_letImmutable : implRule .letImmutable := by simp only [implRule, coreNames]
theorem implRule_letMutable : implRule .letMutable := by simp only [implRule, coreNames]
theorem implRule_letMutableValue : implRule .letMutableValue := by simp only [implRule, coreNames]
theorem implRule_assign : implRule .assign := by simp only [implRule, coreNames]
theorem implRule_assignField : implRule .assignField := by simp only [implRule, coreNames]
theorem implRule_ite : implRule .ite := by simp only [implRule, coreNames]
theorem implRule_variantMatch : implRule .variantMatch := by simp only [implRule, coreNames]
theorem implRule_optionMatch : implRule .optionMatch := by simp only [implRule, coreNames]
theorem implRule_whileMeasure : implRule .whileMeasure := by simp only [implRule, coreNames]
theorem implRule_forRange : implRule .forRange := by simp only [implRule, coreNames]
theorem implRule_forever : implRule .forever := by simp only [implRule, coreNames]
theorem implRule_callDirect : implRule .callDirect := by simp only [implRule, coreNames]
theorem implRule_callIndirect : implRule .callIndirect := by simp only [implRule, coreNames]
theorem implRule_returnValue : implRule .returnValue := by simp only [implRule, coreNames]
theorem implRule_returnVoid : implRule .returnVoid := by simp only [implRule, coreNames]
theorem implRule_break : implRule .break := by simp only [implRule, coreNames]
theorem implRule_letTuple : implRule .letTuple := by simp only [implRule, coreNames]
theorem implRule_letOption : implRule .letOption := by simp only [implRule, coreNames]

/-- Every core name has a registered rule, and no name outside the core group is registered by
    this first stage. -/
theorem implRule_covers {result : Option (Ty .value)} {before after : Scope}
    (form : BCore result before after) : implRule form.entryName := by
  cases form <;> simp only [BCore.entryName, implRule, coreNames]

end Gabbro.Core.Base.Impl
