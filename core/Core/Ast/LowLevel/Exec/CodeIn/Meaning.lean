module

public import Core.Ast.LowLevel.Exec.CodeIn.State

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.CodeIn

open Gabbro.Core.Text

/-- Observable outcome of a placement. A refusal takes the else channel; there is
    no halt constructor. -/
inductive CodeInResult where
  | placed
  | elseCode (handler : Nat)
  deriving DecidableEq

/-- The else channel taken by a result, if any. -/
def CodeInResult.channel : CodeInResult → Option Nat
  | .placed => none
  | .elseCode handler => some handler

/-- No placement ends the program. -/
def CodeInResult.halts : CodeInResult → Bool
  | _ => false

/-- The core instruction of a placement. Both names are resolved by the arrival
    scope; no number or outside answer selects a state. -/
inductive CodeInInstruction where
  | place (code state handler : Nat)
  deriving DecidableEq

/-- A refused placement leaves the frame unchanged. An admitted placement records
    the state for the code item and advances the program point; held code items
    and states are never changed. -/
def evaluateCodeIn (s : CodeInState) (code state handler : Nat) :
    Option (CodeInState × CodeInResult) :=
  if codeInAdmissible s code state = false then
    some (s, .elseCode handler)
  else
    let advanced := { s with pc := s.pc + 1, placed := (code, state) :: s.placed }
    some (advanced, .placed)

def CodeInInstruction.evaluate (op : CodeInInstruction) (s : CodeInState) :
    Option (CodeInState × CodeInResult) :=
  match op with
  | .place code state handler => evaluateCodeIn s code state handler

/-- The arrival scope binds code item names, state names and refusal handlers. -/
structure CodeInScope where
  codeItems : List Identifier := []
  states : List Identifier := []
  handlers : List Identifier := []

def CodeInScope.codeItem (scope : CodeInScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.codeItems.map Subtype.val)

def CodeInScope.state (scope : CodeInScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.states.map Subtype.val)

def CodeInScope.handler (scope : CodeInScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.handlers.map Subtype.val)

/-- Elaboration resolves every name; an unbound name is refused rather than
    replaced by a guessed number. -/
def elaborateCodeIn (scope : CodeInScope) :
    CodeInTree form → Option CodeInInstruction
  | .codeIn code state elseHandler => do
      let c ← scope.codeItem code
      let s ← scope.state state
      let h ← scope.handler elseHandler
      some (.place c s h)

/-- What a successful elaboration must have resolved. -/
def CodeInElaborationResult (tree : CodeInTree form) (scope : CodeInScope)
    (op : CodeInInstruction) : Prop :=
  match tree with
  | .codeIn code state elseHandler =>
      ∃ c s h, scope.codeItem code = some c ∧ scope.state state = some s ∧
        scope.handler elseHandler = some h ∧ op = .place c s h

end Gabbro.Core.Ast.LowLevel.CodeIn
