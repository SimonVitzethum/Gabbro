module

public import Core.Ast.LowLevel.Exec.Irq.Syntax
public import Core.Maschine.Start

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine

/-- Kind of a declared trap entry. Watchpoint and breakpoint entries are
    delivered as interrupts; a performance overflow is delivered as an
    `IrqDelivery` state (§4.14). -/
inductive TrapKind where
  | watchpoint
  | breakpoint
  | perfOverflow
  deriving DecidableEq

def DebugEntryKind.trap : DebugEntryKind → TrapKind
  | .watchpoint => .watchpoint
  | .breakpoint => .breakpoint

/-- The arrival scope of an interrupt occurrence. Names are arrival slots,
    never addresses: no source form names a controller register. -/
structure IrqScope where
  orte : List Identifier := []
  werte : List Identifier := []
  eintraege : List Identifier := []

def IrqScope.slotOrt (scope : IrqScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.orte.map Subtype.val)

def IrqScope.slotWert (scope : IrqScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.werte.map Subtype.val)

def IrqScope.slotEintrag (scope : IrqScope) (name : Identifier) : Option Nat :=
  List.idxOf? name.val (scope.eintraege.map Subtype.val)

/-- Observable outcome of one interrupt/debug occurrence. -/
inductive IrqResult where
  | masked
  | prioritySet (floor : Nat)
  | interruptSent (vector core : Nat)
  | lineRouted (line core priority : Nat)
  | timerSet (kind : TimerKind) (value : Nat)
  | watchArmed (slot length : Nat) (mode : WatchMode)
  | watchElse (handler : Nat)
  | trapDeclared (name : Identifier) (kind : TrapKind)
  | stepped (target : StepTarget) (slot : Nat)
  | counterStarted (dest : Nat) (event : CounterEvent)
  | counterElse (handler : Nat)

/-- The per-core interrupt/debug frame. It is a machine frame of the low-level
    Exec layer: all state changes are abstract slot updates, never register
    writes from source. A withheld outside answer always resumes at the named
    else handler, so no occurrence can halt. -/
structure IrqFrame where
  pc : Nat := 0
  masked : Bool := false
  floor : Nat := 0
  sends : List (Nat × Nat) := []
  routes : List (Nat × Nat × Nat) := []
  timers : List (TimerKind × Nat) := []
  watches : List (Nat × Nat × WatchMode) := []
  steps : List (StepTarget × Nat) := []
  counters : List (CounterEvent × Nat) := []
  entries : List (Identifier × TrapKind) := []
  werte : Nat → Option Nat := fun _ => none
  result : Option IrqResult := none
  halted : Bool := false

abbrev IrqState := Maschine.Zustand PUnit Nat UInt8 PUnit IrqFrame PUnit

end Gabbro.Core.Ast.LowLevel
