module

public import Core.Ast.LowLevel.Exec.CoreLocal.CoreId.State

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.CoreId

open Gabbro.Core.Text

/-- Observable outcome of one identity read. An out-of-range core takes the
    else channel; no read ends the program. -/
inductive CoreIdResult where
  | read (value : Nat)
  | elseId (handler : Nat)
  deriving DecidableEq

def CoreIdResult.channel : CoreIdResult → Option Nat
  | .read _ => none
  | .elseId handler => some handler

def CoreIdResult.halts : CoreIdResult → Bool
  | _ => false

/-- The machine instruction of a read. The destination and handler are resolved
    names; the core number comes from the frame, never from a written value. -/
inductive CoreIdInstruction where
  | read (destination handler : Nat)
  deriving DecidableEq

/-- An admitted read binds the acting core number and advances the program
    point; a read outside the core range leaves the frame unchanged. -/
def evaluateCoreId (s : CoreIdState) (destination handler : Nat) :
    Option (CoreIdState × CoreIdResult) :=
  if coreIdAdmissible s = false then
    some (s, .elseId handler)
  else
    some (bindCoreId s destination, .read s.core)

def CoreIdInstruction.evaluate (op : CoreIdInstruction) (s : CoreIdState) :
    Option (CoreIdState × CoreIdResult) :=
  match op with
  | .read destination handler => evaluateCoreId s destination handler

/-- The arrival scope binds destination slots and refusal handlers. -/
structure CoreIdScope where
  destinations : List Identifier := []
  handlers : List Identifier := []

def CoreIdScope.destination (scope : CoreIdScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.destinations.map Subtype.val)

def CoreIdScope.handler (scope : CoreIdScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.handlers.map Subtype.val)

def elaborateCoreId (scope : CoreIdScope) :
    CoreIdTree form → Option CoreIdInstruction
  | .read destination elseHandler => do
      let d ← scope.destination destination
      let h ← scope.handler elseHandler
      some (.read d h)

def CoreIdElaborationResult (tree : CoreIdTree form) (scope : CoreIdScope)
    (op : CoreIdInstruction) : Prop :=
  match tree with
  | .read destination elseHandler =>
      ∃ d h, scope.destination destination = some d ∧
        scope.handler elseHandler = some h ∧ op = .read d h

end Gabbro.Core.Ast.LowLevel.CoreId
