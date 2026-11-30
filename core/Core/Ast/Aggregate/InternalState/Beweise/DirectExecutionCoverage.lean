/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/DirectExecutionCoverage.lean
  Subject:   COVERAGE OF THE DIRECT NUMERIC TRANSFERS (S9).
             Coverage follows from source-fact soundness plus the typed-operand
             presence obligation. The three transfers whose carrier is not decoded
             by the span facts obtain that carrier from the frame state through
             `numericTransferFromBounds`; the transfer is constructed, not assumed
             to exist. No definition, model or pinned statement is changed.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.DirectOperands
public import Core.Ast.Aggregate.InternalState.SourceFactsRegistry

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

/-- Coverage follows from sound source rows and the presence of the typed carrier
    values at every reached numeric head. `SourceNumericOperandPresenceAussage` is
    a real state condition (the array, text, record and source values are in the
    frame), so the three transfers whose span facts do not decode a value are
    constructed by `numericTransferFromBounds` rather than taken as an assumption. -/
theorem numericDirectExecution_of_sound
    (sound : SourceNumericFactsSoundAussage)
    (presence : SourceNumericOperandPresenceAussage) :
    NumericDirectExecutionAussage :=
  numericDirectExecution_of sound presence

end Gabbro.Core.Ast.InternalState
