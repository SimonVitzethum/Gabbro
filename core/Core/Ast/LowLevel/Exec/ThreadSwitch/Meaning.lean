module

public import Core.Ast.LowLevel.Exec.ThreadSwitch.State

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.ThreadSwitch

/-- Observable outcome of a switch. A cross-domain or missing thread takes the
    explicit else channel; there is no halt outcome. -/
inductive ThreadSwitchResult where
  | switched (source target : Nat)
  | elseSwitch (handler : Nat)
  deriving DecidableEq

def ThreadSwitchResult.channel : ThreadSwitchResult → Option Nat
  | .switched _ _ => none
  | .elseSwitch handler => some handler

def ThreadSwitchResult.halts : ThreadSwitchResult → Bool
  | _ => false

/-- The core instruction of a switch: both names resolved to slots in the core's
    thread table. -/
inductive ThreadInstruction where
  | switchTo (target handler : Nat)
  deriving DecidableEq

/-- A switch saves the live context into the source thread's frame, restores the
    target thread's saved context into the live registers and moves the core to
    that thread. The authority ledger is not touched: held authority stays with
    its thread across the switch. -/
def evaluateSwitch (s : ThreadState) (target handler : Nat) :
    Option (ThreadState × ThreadSwitchResult) :=
  if switchAdmissible s s.current target = false then
    some (s, .elseSwitch handler)
  else
    let saved := s.contexts.map fun p => if p.1 == s.current then (p.1, s.live) else p
    let next := { s with current := target, contexts := saved, live := contextAt s target }
    some (next, .switched s.current target)

def ThreadInstruction.evaluate (op : ThreadInstruction) (s : ThreadState) :
    Option (ThreadState × ThreadSwitchResult) :=
  match op with
  | .switchTo target handler => evaluateSwitch s target handler

/-- The arrival scope binds target threads and else handlers by name. -/
structure ThreadScope where
  threads : List Identifier := []
  handlers : List Identifier := []

def ThreadScope.thread (scope : ThreadScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.threads.map Subtype.val)

def ThreadScope.handler (scope : ThreadScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.handlers.map Subtype.val)

def elaborateThread (scope : ThreadScope) : ThreadTree form → Option ThreadInstruction
  | .switchToThread target elseHandler => do
      let t ← scope.thread target
      let h ← scope.handler elseHandler
      some (.switchTo t h)

def ThreadElaborationResult (tree : ThreadTree form) (scope : ThreadScope)
    (op : ThreadInstruction) : Prop :=
  match tree with
  | .switchToThread target elseHandler =>
      ∃ t h, scope.thread target = some t ∧ scope.handler elseHandler = some h ∧
        op = .switchTo t h

end Gabbro.Core.Ast.LowLevel.ThreadSwitch
