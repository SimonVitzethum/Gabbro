module

public import Core.Ast.LowLevel.Exec.Backtrace.State

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Backtrace

/-- Observable outcome of a backtrace. An undescribed frame takes the explicit
    else channel; there is no halt outcome. -/
inductive BacktraceResult where
  | frames (values : List FrameValue)
  | elseFrame (handler : Nat)

def BacktraceResult.channel : BacktraceResult → Option Nat
  | .frames _ => none
  | .elseFrame handler => some handler

def BacktraceResult.halts : BacktraceResult → Bool
  | _ => false

/-- The core instruction: the destination buffer, the written depth and the else
    handler, all resolved to slots by the arrival scope. -/
inductive BacktraceInstruction where
  | backtrace (buffer depth handler : Nat)
  deriving DecidableEq

/-- The walk reads the current stack region up to `min depth stackBound`. A
    successful walk fills the named destination slot with its frames and leaves
    every other cell of the state unchanged; a failed frame sends it to the else
    channel with the same state. -/
def evaluateBacktrace (s : BacktraceState) (buffer depth handler : Nat) :
    Option (BacktraceState × BacktraceResult) :=
  match walkBacktrace s s.stack (backtraceLimit s depth) with
  | none => some (s, .elseFrame handler)
  | some values => some (s.writeBuffer buffer values, .frames values)

def BacktraceInstruction.evaluate (op : BacktraceInstruction) (s : BacktraceState) :
    Option (BacktraceState × BacktraceResult) :=
  match op with
  | .backtrace buffer depth handler => evaluateBacktrace s buffer depth handler

structure BacktraceScope where
  buffers : List Identifier := []
  handlers : List Identifier := []

def BacktraceScope.buffer (scope : BacktraceScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.buffers.map Subtype.val)

def BacktraceScope.handler (scope : BacktraceScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.handlers.map Subtype.val)

def elaborateBacktrace (scope : BacktraceScope) : BacktraceTree form → Option BacktraceInstruction
  | .backtrace into elseHandler depth => do
      let buffer ← scope.buffer into
      let handler ← scope.handler elseHandler
      some (.backtrace buffer depth handler)

def BacktraceElaborationResult (tree : BacktraceTree form) (scope : BacktraceScope)
    (op : BacktraceInstruction) : Prop :=
  match tree with
  | .backtrace into elseHandler depth =>
      ∃ buffer handler, scope.buffer into = some buffer ∧
        scope.handler elseHandler = some handler ∧ op = .backtrace buffer depth handler

end Gabbro.Core.Ast.LowLevel.Backtrace
