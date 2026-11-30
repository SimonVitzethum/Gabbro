module

public import Core.Ast.LowLevel.Exec.DeviceCoherence.Syntax

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Exec.DeviceCoherence

open Gabbro.Core.Text

/-- The neutral authority frame of a core declaring device coherence. Devices are
    held as authority; each declaration records the declared coherence mode and
    suspend retention, and generated maintenance is recorded separately. -/
structure CoherenceState where
  pc : Nat := 0
  devices : List Nat := []
  declarations : List (Nat × CoherenceMode × SuspendRetention) := []
  maintained : List Nat := []
  deriving DecidableEq

/-- The declaration of a held device, resolved from the frame's declarations. -/
def declaredCoherence (s : CoherenceState) (device : Nat) :
    Option (CoherenceMode × SuspendRetention) :=
  match s.declarations.find? (fun p => p.1 == device) with
  | some p => some (p.2.1, p.2.2)
  | none => none

/-- The checker's decision for a coherence declaration: the device is held and
    the declaration is not repeated. Both the mode and the retention come from
    closed enumerations, so no undeclared value can enter the frame. -/
def coherenceAdmissible (s : CoherenceState) (device : Nat) : Bool :=
  decide (s.devices.contains device = true ∧ declaredCoherence s device = none)

theorem coherenceAdmissible_iff (s : CoherenceState) (device : Nat) :
    coherenceAdmissible s device = true ↔
      s.devices.contains device = true ∧ declaredCoherence s device = none := by
  unfold coherenceAdmissible
  simp only [decide_eq_true_eq]

end Gabbro.Core.Ast.LowLevel.Exec.DeviceCoherence
