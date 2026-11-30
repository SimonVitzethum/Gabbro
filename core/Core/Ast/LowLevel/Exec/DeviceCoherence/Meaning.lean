module

public import Core.Ast.LowLevel.Exec.DeviceCoherence.State

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Exec.DeviceCoherence

open Gabbro.Core.Text

/-- Observable outcome of one coherence declaration. A declaration refused by
    the checker takes the else channel; there is no halt constructor. -/
inductive CoherenceResult where
  | declared (mode : CoherenceMode) (retention : SuspendRetention)
  | elseDecl (handler : Nat)
  deriving DecidableEq

/-- The else channel taken by a result, if any. -/
def CoherenceResult.channel : CoherenceResult → Option Nat
  | .declared _ _ => none
  | .elseDecl handler => some handler

/-- No declaration ends the program. -/
def CoherenceResult.halts : CoherenceResult → Bool
  | _ => false

/-- The core instruction of a declaration. The device and handler are resolved
    names from the arrival scope; the mode and retention are closed enumerations
    read from the declaration, never from a number or an outside answer. -/
inductive CoherenceInstruction where
  | declare (device : Nat) (mode : CoherenceMode) (retention : SuspendRetention)
      (handler : Nat)
  deriving DecidableEq

/-- A refused declaration leaves the frame unchanged. An admitted declaration
    records the mode and retention; for a coherent device it also records the
    generated maintenance and advances the program point. Held devices are never
    changed by the step. -/
def evaluateCoherence (s : CoherenceState) (device : Nat) (mode : CoherenceMode)
    (retention : SuspendRetention) (handler : Nat) : Option (CoherenceState × CoherenceResult) :=
  if coherenceAdmissible s device = false then
    some (s, .elseDecl handler)
  else
    let decl := (device, mode, retention)
    let advanced := { s with
      pc := s.pc + 1,
      declarations := decl :: s.declarations,
      maintained := match mode with
        | .coherent => device :: s.maintained
        | .nonCoherent => s.maintained }
    some (advanced, .declared mode retention)

def CoherenceInstruction.evaluate (op : CoherenceInstruction) (s : CoherenceState) :
    Option (CoherenceState × CoherenceResult) :=
  match op with
  | .declare device mode retention handler =>
      evaluateCoherence s device mode retention handler

/-- The arrival scope binds device names and refusal handlers. -/
structure CoherenceScope where
  devices : List Identifier := []
  handlers : List Identifier := []

def CoherenceScope.device (scope : CoherenceScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.devices.map Subtype.val)

def CoherenceScope.handler (scope : CoherenceScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.handlers.map Subtype.val)

/-- Elaboration resolves every name; an unbound name is refused rather than
    replaced by a guessed number. -/
def elaborateCoherence (scope : CoherenceScope) :
    DeviceCoherenceTree form → Option CoherenceInstruction
  | .coherenceDecl device mode retention elseHandler => do
      let d ← scope.device device
      let h ← scope.handler elseHandler
      some (.declare d mode retention h)

/-- What a successful elaboration must have resolved. -/
def CoherenceElaborationResult (tree : DeviceCoherenceTree form) (scope : CoherenceScope)
    (op : CoherenceInstruction) : Prop :=
  match tree with
  | .coherenceDecl device mode retention elseHandler =>
      ∃ d h, scope.device device = some d ∧ scope.handler elseHandler = some h ∧
        op = .declare d mode retention h

end Gabbro.Core.Ast.LowLevel.Exec.DeviceCoherence
