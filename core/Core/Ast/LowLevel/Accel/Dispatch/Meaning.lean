module

public import Core.Ast.LowLevel.Accel.Dispatch.State

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.AccelDispatch

open Gabbro.Core.Text

/-- Observable outcome of a queue interaction. A missing completion in the
    declared budget takes an explicit else channel; no interaction halts. -/
inductive AccelDispatchResult where
  | submitted (entry : DispatchEntry)
  | completed (entry : DispatchEntry)
  | pending
  | elseLaunch (handler : Nat)
  | elseCompletion (handler : Nat)
  deriving DecidableEq

def AccelDispatchResult.channel : AccelDispatchResult → Option Nat
  | .elseLaunch handler => some handler
  | .elseCompletion handler => some handler
  | _ => none

def AccelDispatchResult.halts : AccelDispatchResult → Bool
  | _ => false

/-- The two machine instructions: submitting one typed packet, and observing
    the device's completion answer on that device's queue. -/
inductive AccelDispatchInstruction where
  | launch (device code args fence handler : Nat)
  | completion (device handler : Nat)
  deriving DecidableEq

/-- A refused submission leaves the frame unchanged. An admitted submission
    records the typed packet on the queue and advances the program point. -/
def evaluateLaunch (s : AccelDispatchState) (device code args fence handler : Nat) :
    Option (AccelDispatchState × AccelDispatchResult) :=
  if dispatchAdmissible s device code args = false then
    some (s, .elseLaunch handler)
  else
    let codeValue := s.codes[code]?.getD ⟨0, 0⟩
    let argsValue := s.argumentRecords[args]?.getD ⟨0, 0⟩
    let entry : DispatchEntry := ⟨device, codeValue, argsValue, fence⟩
    some ({ s with pc := s.pc + 1, submitted := entry :: s.submitted }, .submitted entry)

/-- Completion is a device answer: the fence must have reached the packet's
    target. A reached fence moves the packet from submitted to completed; an
    exhausted budget takes the else channel; otherwise the queue stays pending. -/
def evaluateCompletion (s : AccelDispatchState) (device handler : Nat) :
    Option (AccelDispatchState × AccelDispatchResult) :=
  match s.submitted.find? (fun entry => entry.device == device) with
  | none => some (s, .elseCompletion handler)
  | some entry =>
      if s.completionAnswer = true ∧ s.fenceValue ≥ entry.fence then
        some ({ s with
          pc := s.pc + 1
          submitted := s.submitted.filter (fun other => other.device != device)
          completed := entry :: s.completed }, .completed entry)
      else if s.budget = 0 then
        some ({ s with pc := s.pc + 1 }, .elseCompletion handler)
      else
        some (s, .pending)

def AccelDispatchInstruction.evaluate (op : AccelDispatchInstruction)
    (s : AccelDispatchState) : Option (AccelDispatchState × AccelDispatchResult) :=
  match op with
  | .launch device code args fence handler =>
      evaluateLaunch s device code args fence handler
  | .completion device handler => evaluateCompletion s device handler

/-- The arrival scope binds devices, code values, argument records, fence slots
    and refusal handlers. -/
structure AccelDispatchScope where
  devices : List Identifier := []
  codes : List Identifier := []
  arguments : List Identifier := []
  fences : List Identifier := []
  handlers : List Identifier := []

def AccelDispatchScope.device (scope : AccelDispatchScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.devices.map Subtype.val)

def AccelDispatchScope.code (scope : AccelDispatchScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.codes.map Subtype.val)

def AccelDispatchScope.argument (scope : AccelDispatchScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.arguments.map Subtype.val)

def AccelDispatchScope.fence (scope : AccelDispatchScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.fences.map Subtype.val)

def AccelDispatchScope.handler (scope : AccelDispatchScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.handlers.map Subtype.val)

def elaborateAccelDispatch (scope : AccelDispatchScope) :
    AccelDispatchTree form → Option AccelDispatchInstruction
  | .launch device code args fence target elseHandler => do
      let d ← scope.device device
      let c ← scope.code code
      let a ← scope.argument args
      let f ← scope.fence fence
      let h ← scope.handler elseHandler
      some (.launch d c a f h)

def AccelDispatchElaborationResult (tree : AccelDispatchTree form)
    (scope : AccelDispatchScope) (op : AccelDispatchInstruction) : Prop :=
  match tree with
  | .launch device code args fence target elseHandler =>
      ∃ d c a f h, scope.device device = some d ∧ scope.code code = some c ∧
        scope.argument args = some a ∧ scope.fence fence = some f ∧
        scope.handler elseHandler = some h ∧ op = .launch d c a f h

end Gabbro.Core.Ast.LowLevel.AccelDispatch
