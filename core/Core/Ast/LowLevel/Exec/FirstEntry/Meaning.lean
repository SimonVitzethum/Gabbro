module

public import Core.Ast.LowLevel.Exec.FirstEntry.State

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.FirstEntry

open Gabbro.Core.Text

/-- Observable outcome of a first entry. A refusal takes the else channel; there
    is no halt constructor. -/
inductive FirstEntryResult where
  | frameInstalled
  | elseEntry (handler : Nat)
  deriving DecidableEq

/-- The else channel taken by a result, if any. -/
def FirstEntryResult.channel : FirstEntryResult → Option Nat
  | .frameInstalled => none
  | .elseEntry handler => some handler

/-- No first entry ends the program. -/
def FirstEntryResult.halts : FirstEntryResult → Bool
  | _ => false

/-- The core instruction of a first entry. The declaration and target are
    resolved names from the arrival scope. -/
inductive FirstEntryInstruction where
  | install (entry target handler : Nat)
  deriving DecidableEq

/-- A refused first entry leaves the frame unchanged. An admitted entry installs
    its generated frame once and advances the program point; held entries and
    targets are never changed. -/
def evaluateFirstEntry (s : FirstEntryState) (entry target handler : Nat) :
    Option (FirstEntryState × FirstEntryResult) :=
  if firstEntryAdmissible s entry target = false then
    some (s, .elseEntry handler)
  else
    let advanced := { s with pc := s.pc + 1, installed := entry :: s.installed }
    some (advanced, .frameInstalled)

def FirstEntryInstruction.evaluate (op : FirstEntryInstruction) (s : FirstEntryState) :
    Option (FirstEntryState × FirstEntryResult) :=
  match op with
  | .install entry target handler => evaluateFirstEntry s entry target handler

/-- The arrival scope binds entry declarations, targets and refusal handlers. -/
structure FirstEntryScope where
  entries : List Identifier := []
  targets : List Identifier := []
  handlers : List Identifier := []

def FirstEntryScope.entry (scope : FirstEntryScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.entries.map Subtype.val)

def FirstEntryScope.target (scope : FirstEntryScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.targets.map Subtype.val)

def FirstEntryScope.handler (scope : FirstEntryScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.handlers.map Subtype.val)

/-- Elaboration resolves every name; an unbound name is refused rather than
    replaced by a guessed number. -/
def elaborateFirstEntry (scope : FirstEntryScope) :
    FirstEntryTree form → Option FirstEntryInstruction
  | .firstEntry entry target elseHandler => do
      let e ← scope.entry entry
      let t ← scope.target target
      let h ← scope.handler elseHandler
      some (.install e t h)

/-- What a successful elaboration must have resolved. -/
def FirstEntryElaborationResult (tree : FirstEntryTree form) (scope : FirstEntryScope)
    (op : FirstEntryInstruction) : Prop :=
  match tree with
  | .firstEntry entry target elseHandler =>
      ∃ e t h, scope.entry entry = some e ∧ scope.target target = some t ∧
        scope.handler elseHandler = some h ∧ op = .install e t h

end Gabbro.Core.Ast.LowLevel.FirstEntry
