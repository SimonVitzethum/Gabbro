module

public import Core.Ast.LowLevel.Exec.SharedSlot.State

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.SharedSlot

open Gabbro.Core.Text

/-- Observable outcome of one shared-slot copy. Every device answer has an
    explicit else case; there is no halt constructor. -/
inductive SharedSlotResult where
  | copied (count : Nat) (direction : SharedSlotDirection)
  | elseCopy (handler : Nat)
  deriving DecidableEq

/-- The else channel taken by a result, if any. -/
def SharedSlotResult.channel : SharedSlotResult → Option Nat
  | .copied _ _ => none
  | .elseCopy handler => some handler

/-- No shared-slot copy ends the program. -/
def SharedSlotResult.halts : SharedSlotResult → Bool
  | _ => false

/-- The core instruction of a copy. The direction and all slots are resolved
    names and numbers from the arrival scope, not source text at run time. -/
inductive SharedSlotInstruction where
  | copy (direction : SharedSlotDirection) (ring slot count buffer handler : Nat)
  deriving DecidableEq

/-- A copy whose range or rights decision fails takes the else channel with an
    unchanged frame; an admitted copy records the slot together with its direction as
    handled and advances the program point. Both the frame and the result carry the
    direction, so a device-to-private copy and a private-to-device copy are distinct
    outcomes. The held rings and buffers are unchanged in both cases. -/
def evaluateSharedSlot (direction : SharedSlotDirection) (s : SharedSlotState)
    (ring slot count buffer handler : Nat) : Option (SharedSlotState × SharedSlotResult) :=
  if sharedSlotAdmissible s ring slot count buffer = false then
    some (s, .elseCopy handler)
  else
    let advanced := { s with pc := s.pc + 1, consumed := (ring, slot, direction) :: s.consumed }
    some (advanced, .copied count direction)

def SharedSlotInstruction.evaluate (op : SharedSlotInstruction) (s : SharedSlotState) :
    Option (SharedSlotState × SharedSlotResult) :=
  match op with
  | .copy direction ring slot count buffer handler =>
      evaluateSharedSlot direction s ring slot count buffer handler

/-- The arrival scope binds rings, private buffers and else handlers to names. -/
structure SharedSlotScope where
  rings : List Identifier := []
  buffers : List Identifier := []
  handlers : List Identifier := []

def SharedSlotScope.ring (scope : SharedSlotScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.rings.map Subtype.val)

def SharedSlotScope.buffer (scope : SharedSlotScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.buffers.map Subtype.val)

def SharedSlotScope.handler (scope : SharedSlotScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.handlers.map Subtype.val)

/-- Elaboration resolves every name; an unbound name is refused rather than
    replaced by a guessed number. -/
def elaborateSharedSlot (scope : SharedSlotScope) :
    SharedSlotTree form → Option SharedSlotInstruction
  | .copyFromShared ring slot count into elseHandler => do
      let r ← scope.ring ring
      let b ← scope.buffer into
      let h ← scope.handler elseHandler
      some (.copy .fromShared r slot count b h)
  | .copyToShared source ring slot count elseHandler => do
      let src ← scope.buffer source
      let r ← scope.ring ring
      let h ← scope.handler elseHandler
      some (.copy .toShared r slot count src h)

/-- What a successful elaboration must have resolved. -/
def SharedSlotElaborationResult (tree : SharedSlotTree form) (scope : SharedSlotScope)
    (op : SharedSlotInstruction) : Prop :=
  match tree with
  | .copyFromShared ring slot count into elseHandler =>
      ∃ r b h, scope.ring ring = some r ∧ scope.buffer into = some b ∧
        scope.handler elseHandler = some h ∧ op = .copy .fromShared r slot count b h
  | .copyToShared source ring slot count elseHandler =>
      ∃ src r h, scope.buffer source = some src ∧ scope.ring ring = some r ∧
        scope.handler elseHandler = some h ∧ op = .copy .toShared r slot count src h

end Gabbro.Core.Ast.LowLevel.SharedSlot
