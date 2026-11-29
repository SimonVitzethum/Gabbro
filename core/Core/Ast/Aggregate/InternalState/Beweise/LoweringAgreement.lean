/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/LoweringAgreement.lean
  Subject:   The internal numeric lowering obligation is the conjunction of the
             already proved bounds and slot transfer with the three direct transfer
             equalities at the reference evaluator. The direct equalities come from
             the separately proved transfer module; nothing is assumed and no
             definition or statement changes.
-/
module

public import Core.Ast.Aggregate.InternalState.StaticCheck
public import Core.Ast.Aggregate.InternalState.Beweise.DirectTransfers

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

theorem internalNumericLowering : InternalNumericLoweringAussage := by
  exact ⟨internalNumericBounds, directArrayRead, directTextRead,
    directSlice, directSlotLowering⟩

end Gabbro.Core.Ast.InternalState
