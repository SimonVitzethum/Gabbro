module

public import Core.Ast.LowLevel.Exec.CoreLocal.PerCore.State

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.PerCore

open Gabbro.Core.Text

/-- Observable outcome of one per-core declaration. A refusal takes the else
    channel; no declaration ends the program. -/
inductive PerCoreResult where
  | declared
  | elseDecl (handler : Nat)
  deriving DecidableEq

def PerCoreResult.channel : PerCoreResult → Option Nat
  | .declared => none
  | .elseDecl handler => some handler

def PerCoreResult.halts : PerCoreResult → Bool
  | _ => false

/-- The machine instruction of a declaration. The slot and handler are resolved
    names; the byte count is read from the declaration, never from an address. -/
inductive PerCoreInstruction where
  | declare (slot bytes handler : Nat)
  deriving DecidableEq

/-- A refused declaration leaves the frame unchanged. An admitted declaration
    registers the slot and installs one fresh cell per core: this changes the
    machine state by giving every core its own cell for the slot. -/
def evaluatePerCore (s : PerCoreState) (slot bytes handler : Nat) :
    Option (PerCoreState × PerCoreResult) :=
  if perCoreAdmissible s slot bytes = false then
    some (s, .elseDecl handler)
  else
    let advanced := { s with
      pc := s.pc + 1
      slots := slot :: s.slots
      sizes := (slot, bytes) :: s.sizes
      cells := installCells s.coreCount slot }
    some (advanced, .declared)

def PerCoreInstruction.evaluate (op : PerCoreInstruction) (s : PerCoreState) :
    Option (PerCoreState × PerCoreResult) :=
  match op with
  | .declare slot bytes handler => evaluatePerCore s slot bytes handler

/-- The arrival scope binds slot names and refusal handlers. -/
structure PerCoreScope where
  slots : List Identifier := []
  handlers : List Identifier := []

def PerCoreScope.slot (scope : PerCoreScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.slots.map Subtype.val)

def PerCoreScope.handler (scope : PerCoreScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.handlers.map Subtype.val)

/-- Elaboration resolves every name; an unbound name is refused rather than
    replaced by a guessed number. -/
def elaboratePerCore (scope : PerCoreScope) :
    PerCoreTree form → Option PerCoreInstruction
  | .declare name bytes elseHandler => do
      let slot ← scope.slot name
      let handler ← scope.handler elseHandler
      some (.declare slot bytes handler)

def PerCoreElaborationResult (tree : PerCoreTree form) (scope : PerCoreScope)
    (op : PerCoreInstruction) : Prop :=
  match tree with
  | .declare name bytes elseHandler =>
      ∃ slot handler, scope.slot name = some slot ∧
        scope.handler elseHandler = some handler ∧ op = .declare slot bytes handler

end Gabbro.Core.Ast.LowLevel.PerCore
