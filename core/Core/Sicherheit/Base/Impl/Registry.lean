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

theorem implRule_letImmutable : implRule .letImmutable := by
  unfold implRule coreNames
  decide
theorem implRule_letMutable : implRule .letMutable := by
  unfold implRule coreNames
  decide
theorem implRule_letMutableValue : implRule .letMutableValue := by
  unfold implRule coreNames
  decide
theorem implRule_assign : implRule .assign := by
  unfold implRule coreNames
  decide
theorem implRule_assignField : implRule .assignField := by
  unfold implRule coreNames
  decide
theorem implRule_ite : implRule .ite := by
  unfold implRule coreNames
  decide
theorem implRule_variantMatch : implRule .variantMatch := by
  unfold implRule coreNames
  decide
theorem implRule_optionMatch : implRule .optionMatch := by
  unfold implRule coreNames
  decide
theorem implRule_whileMeasure : implRule .whileMeasure := by
  unfold implRule coreNames
  decide
theorem implRule_forRange : implRule .forRange := by
  unfold implRule coreNames
  decide
theorem implRule_forever : implRule .forever := by
  unfold implRule coreNames
  decide
theorem implRule_callDirect : implRule .callDirect := by
  unfold implRule coreNames
  decide
theorem implRule_callIndirect : implRule .callIndirect := by
  unfold implRule coreNames
  decide
theorem implRule_returnValue : implRule .returnValue := by
  unfold implRule coreNames
  decide
theorem implRule_returnVoid : implRule .returnVoid := by
  unfold implRule coreNames
  decide
theorem implRule_break : implRule .break := by
  unfold implRule coreNames
  decide
theorem implRule_letTuple : implRule .letTuple := by
  unfold implRule coreNames
  decide
theorem implRule_letOption : implRule .letOption := by
  unfold implRule coreNames
  decide

/-- Every core name has a registered rule, and no name outside the core group is registered by
    this first stage. -/
theorem implRule_covers {result : Option (Ty .value)} {before after : Scope}
    (form : BCore result before after) : implRule form.entryName := by
  cases form <;> unfold BCore.entryName implRule coreNames <;> decide

end Gabbro.Core.Base.Impl
