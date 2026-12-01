module

public import Core.Trusted.Proofs.Bridge.BridgeB
public import Core.Trusted.Proofs.Model.NonVacuous

/-
  The goal over the trusted base. The model machine with its acceptance realises machine A
  (`Realization.Correct`: every run of an accepted program keeps every guarantee of A, never errs, never
  gets stuck, and the realisation is not vacuous), and every finite run of an accepted program, read as
  events, is a consistent execution of machine B. Relational guarantees (noninterference, time isolation)
  are not part of this statement.
-/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Model (coreRealization)

/-- The goal: bridge A for the model machine, and bridge B. -/
def GabbroGoal : Prop := Realization.Correct coreRealization ∧ Bridge.BridgeB

/-- The goal holds. -/
theorem gabbro_goal : GabbroGoal := ⟨Model.coreRealization_correct, Bridge.bridgeB⟩

end Gabbro.Core.Goal
