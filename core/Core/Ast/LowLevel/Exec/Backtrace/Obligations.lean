module

public import Core.Ast.LowLevel.Exec.Backtrace.Meaning

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Backtrace

open Gabbro.Core.Text

/-- Every backtrace form prints to exactly its canonical token production. -/
def BacktracePrintAussage : Prop :=
  ∀ (form : BacktraceForm) (tree : BacktraceTree form),
    tree.production (tree.printPieces.map PrintedToken.value)

/-- Scope resolution never invents a destination buffer or a handler. -/
def BacktraceElaborateAussage : Prop :=
  ∀ (form : BacktraceForm) (tree : BacktraceTree form) (scope : BacktraceScope)
    (op : BacktraceInstruction),
    elaborateBacktrace scope tree = some op → BacktraceElaborationResult tree scope op

/-- The walk is bounded both by the written depth and by the stack bound. -/
def BacktraceDepthAussage : Prop :=
  ∀ s depth values,
    walkBacktrace s s.stack (backtraceLimit s depth) = some values →
      values.length ≤ depth ∧ values.length ≤ s.stackBound

/-- Every returned entry is a named code item with an offset inside it, never an
    integer used as a code address. -/
def BacktraceNoAddressAussage : Prop :=
  ∀ s depth values,
    walkBacktrace s s.stack (backtraceLimit s depth) = some values →
      ∀ v ∈ values, ∃ descriptor, codeName s descriptor = some v.code

/-- An undescribed or invalid frame takes the else channel with an unchanged
    state. It is neither a warning nor a halt. -/
def BacktraceElseAussage : Prop :=
  ∀ s buffer depth handler,
    walkBacktrace s s.stack (backtraceLimit s depth) = none →
      evaluateBacktrace s buffer depth handler = some (s, .elseFrame handler)

/-- A successful walk returns exactly the named frames of the current stack. -/
def BacktraceFramesAussage : Prop :=
  ∀ s buffer depth handler values,
    walkBacktrace s s.stack (backtraceLimit s depth) = some values →
      evaluateBacktrace s buffer depth handler = some (s, .frames values)

def BacktraceFrameAussage : Prop :=
  ∀ op s outcome, BacktraceInstruction.evaluate op s = some outcome → outcome.1 = s

def BacktraceNeverHaltAussage : Prop :=
  ∀ op s outcome, BacktraceInstruction.evaluate op s = some outcome → outcome.2.halts = false

/-- Non-degeneracy: a described frame on a bounded stack is returned as a named
    code item. No compiler run is involved. -/
def BacktraceSatisfiableAussage : Prop :=
  ∃ s depth buffer handler values,
    values.length = 1 ∧
    (∀ v ∈ values, ∃ descriptor, codeName s descriptor = some v.code) ∧
    evaluateBacktrace s buffer depth handler = some (s, .frames values)

def BacktraceAussage : Prop :=
  BacktracePrintAussage ∧ BacktraceElaborateAussage ∧ BacktraceDepthAussage ∧
    BacktraceNoAddressAussage ∧ BacktraceElseAussage ∧ BacktraceFramesAussage ∧
    BacktraceFrameAussage ∧ BacktraceNeverHaltAussage ∧ BacktraceSatisfiableAussage

end Gabbro.Core.Ast.LowLevel.Backtrace
