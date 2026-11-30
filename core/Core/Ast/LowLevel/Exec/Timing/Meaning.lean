module

public import Core.Ast.LowLevel.Exec.Timing.State

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Timing

open Gabbro.Core.Text

/-- Observable outcome of one timing occurrence. Every outcome has an explicit
    else case for a clock that does not answer and for a missed deadline; there is
    no halt constructor. -/
inductive TimingResult where
  | waitAtLeast (duration : Nat)
  | waitUntil (point : Nat)
  | waitAtLeastElse (handler : Nat)
  | waitUntilElse (handler : Nat)
  | timedOnTime (deadline : Nat)
  | timedLate (deadline : Nat) (handler : Nat)
  deriving DecidableEq

/-- The else channel taken by a result, if any. -/
def TimingResult.channel : TimingResult → Option Nat
  | .waitAtLeastElse handler => some handler
  | .waitUntilElse handler => some handler
  | .timedLate _ handler => some handler
  | .waitAtLeast _ | .waitUntil _ | .timedOnTime _ => none

/-- No timing result ends the program. -/
def TimingResult.halts : TimingResult → Bool
  | _ => false

/-- Machine-level timing operations. The body of a timed block is the decided
    body from the arrival scope, not source text interpreted at run time. -/
inductive TimingInstruction where
  | waitAtLeast (duration : Nat) (handler : Nat)
  | waitUntil (point : Nat) (handler : Nat)
  | timedCore (deadline : Nat) (body : List TimedOp) (handler : Nat)
  deriving DecidableEq

/-- A clock read reports the cycle counter only when the platform row answers. -/
def readClock (s : TimingState) : Option Nat :=
  if s.clockOk then some s.cycle else none

/-- `wait at least d` reads the clock and returns no earlier than `start + d`.
    The model takes the smallest admissible point; a slower real clock only
    strengthens the lower bound. A missing answer takes `else`, never a halt. -/
def waitAtLeastFrame (s : TimingState) (duration handler : Nat) :
    Option (TimingState × TimingResult) :=
  match readClock s with
  | none => some (s, .waitAtLeastElse handler)
  | some start => some ({ s with cycle := start + duration }, .waitAtLeast duration)

/-- `wait until p` returns no earlier than the absolute point `p`. -/
def waitUntilFrame (s : TimingState) (point handler : Nat) :
    Option (TimingState × TimingResult) :=
  match readClock s with
  | none => some (s, .waitUntilElse handler)
  | some start => some ({ s with cycle := max start point }, .waitUntil point)

/-- A timed block is refused when its body is not admissible. Otherwise the
    declared body cost advances the clock; the end-of-block check takes the
    `else late` channel exactly when the deadline was missed. -/
def timedCoreFrame (s : TimingState) (deadline : Nat) (body : List TimedOp) (handler : Nat) :
    Option (TimingState × TimingResult) :=
  if timedBodyAdmissible deadline body = false then none
  else
    match readClock s with
    | none => some (s, .timedLate deadline handler)
    | some start =>
        let spent := timedCost body
        let now := start + spent
        if now ≤ start + deadline then
          some ({ s with cycle := now }, .timedOnTime deadline)
        else
          some ({ s with cycle := now }, .timedLate deadline handler)

def TimingInstruction.evaluate (op : TimingInstruction) (s : TimingState) :
    Option (TimingState × TimingResult) :=
  match op with
  | .waitAtLeast duration handler => waitAtLeastFrame s duration handler
  | .waitUntil point handler => waitUntilFrame s point handler
  | .timedCore deadline body handler => timedCoreFrame s deadline body handler

/-- The arrival scope binds absolute clock points, bounded bodies and else
    handlers to names. An unknown name is refused rather than guessed. -/
structure TimingScope where
  points : List (Identifier × Nat) := []
  bodies : List (Identifier × List TimedOp) := []
  handlers : List Identifier := []

def TimingScope.point (scope : TimingScope) (name : Identifier) : Option Nat :=
  (scope.points.find? (fun p => p.1.val == name.val)).map (fun p => p.2)

def TimingScope.body (scope : TimingScope) (name : Identifier) : Option (List TimedOp) :=
  (scope.bodies.find? (fun p => p.1.val == name.val)).map (fun p => p.2)

def TimingScope.slotHandler (scope : TimingScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.handlers.map Subtype.val)

def elaborateTiming (scope : TimingScope) : TimingTree form → Option TimingInstruction
  | .waitAtLeast duration late =>
      (scope.slotHandler late).map (fun handler => .waitAtLeast duration handler)
  | .waitUntil point late => do
      let value ← scope.point point
      let handler ← scope.slotHandler late
      pure (.waitUntil value handler)
  | .timedCore deadline body late => do
      let ops ← scope.body body
      let handler ← scope.slotHandler late
      pure (.timedCore deadline ops handler)

/-- What a successful elaboration must have resolved: exactly the names in the scope. -/
def TimingElaborationResult (tree : TimingTree form) (scope : TimingScope)
    (op : TimingInstruction) : Prop :=
  match tree with
  | .waitAtLeast duration late =>
      ∃ handler, scope.slotHandler late = some handler ∧ op = .waitAtLeast duration handler
  | .waitUntil point late =>
      ∃ value handler, scope.point point = some value ∧ scope.slotHandler late = some handler ∧
        op = .waitUntil value handler
  | .timedCore deadline body late =>
      ∃ ops handler, scope.body body = some ops ∧ scope.slotHandler late = some handler ∧
        op = .timedCore deadline ops handler

end Gabbro.Core.Ast.LowLevel.Timing
