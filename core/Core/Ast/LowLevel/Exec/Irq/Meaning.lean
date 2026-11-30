module

public import Core.Ast.LowLevel.Exec.Irq.State
public import Core.Ast.LowLevel.Exec.Irq.Syntax

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine

/-- Machine operations of the interrupt/debug layer. Each source form resolves
    to exactly one operation; the four interrupt-control operations are the
    low-level counterpart of the `Befehl` classes of the runtime model and
    never enter source-level class predicates. -/
inductive IrqInstruction where
  | maskInterrupts
  | setPriority (floor : Nat)
  | sendInterrupt (vector core : Nat)
  | routeLine (line core priority : Nat)
  | setTimer (kind : TimerKind) (value : Nat)
  | armWatch (slot length : Nat) (mode : WatchMode) (failure : Nat)
  | declareTrap (name : Identifier) (kind : TrapKind)
  | setStep (target : StepTarget) (slot : Nat)
  | startCounter (dest : Nat) (event : CounterEvent) (failure : Nat)

/-- Name resolution through the arrival scope. An unresolved name refuses the
    occurrence; no default slot is guessed. -/
def elaborateIrq (scope : IrqScope) : IrqTree form → Option IrqInstruction
  | .interruptsOff => some .maskInterrupts
  | .priorityAtLeast floor => some (.setPriority floor)
  | .sendInterrupt vector core => some (.sendInterrupt vector core)
  | .routeLine line core priority => some (.routeLine line core priority)
  | .timerSet kind value => some (.setTimer kind value)
  | .watch address length mode failure => do
      let slot ← scope.slotOrt address
      let handler ← scope.slotWert failure
      pure (.armWatch slot length mode handler)
  | .debugEntry name kind => do
      let _ ← scope.slotEintrag name
      pure (.declareTrap name kind.trap)
  | .step target name => do
      let slot ← scope.slotOrt name
      pure (.setStep target slot)
  | .counterStart destination event failure => do
      let dest ← scope.slotWert destination
      let handler ← scope.slotWert failure
      pure (.startCounter dest event handler)
  | .perfOverflowEntry name => do
      let _ ← scope.slotEintrag name
      pure (.declareTrap name .perfOverflow)

/-- Arming a watch slot uses the outside answer when the hardware row supplies
    one and otherwise resumes at the explicit else handler. There is no halt
    and no third outcome. -/
def IrqFrame.armWatchFrame (frame : IrqFrame) (slot length : Nat) (mode : WatchMode)
    (failure : Nat) : IrqFrame :=
  match frame.werte slot with
  | some value =>
      { frame with
        watches := frame.watches ++ [(value, length, mode)]
        result := some (.watchArmed value length mode) }
  | none => { frame with result := some (.watchElse failure) }

/-- Starting a counter binds the reported handle in the destination slot when
    the selected row supplies one and otherwise takes the else handler. -/
def IrqFrame.startCounterFrame (frame : IrqFrame) (dest : Nat) (event : CounterEvent)
    (failure : Nat) : IrqFrame :=
  match frame.werte dest with
  | some value =>
      { frame with
        counters := frame.counters ++ [(event, value)]
        werte := Function.update frame.werte dest (some value)
        result := some (.counterStarted dest event) }
  | none => { frame with result := some (.counterElse failure) }

def IrqInstruction.evaluate (op : IrqInstruction) (s : IrqState) (c : Kontext) :
    Option IrqFrame :=
  let frame := s.lokal c
  if frame.halted then none else
  match op with
  | .maskInterrupts =>
      some { frame with masked := true, result := some .masked }
  | .setPriority floor =>
      some { frame with floor := floor, result := some (.prioritySet floor) }
  | .sendInterrupt vector core =>
      some { frame with
        sends := frame.sends ++ [(vector, core)]
        result := some (.interruptSent vector core) }
  | .routeLine line core priority =>
      some { frame with
        routes := frame.routes ++ [(line, core, priority)]
        result := some (.lineRouted line core priority) }
  | .setTimer kind value =>
      some { frame with
        timers := frame.timers ++ [(kind, value)]
        result := some (.timerSet kind value) }
  | .armWatch slot length mode failure =>
      some (frame.armWatchFrame slot length mode failure)
  | .declareTrap name kind =>
      if frame.entries.all (fun p => p.1.val != name.val) then
        some { frame with
          entries := frame.entries ++ [(name, kind)]
          result := some (.trapDeclared name kind) }
      else none
  | .setStep target slot =>
      some { frame with
        steps := frame.steps ++ [(target, slot)]
        result := some (.stepped target slot) }
  | .startCounter dest event failure =>
      some (frame.startCounterFrame dest event failure)

/-- Evaluation reads only the acting frame. -/
theorem IrqInstruction.evaluate_congr (op : IrqInstruction) (c : Kontext)
    {s₁ s₂ : IrqState} (locals : s₁.lokal = s₂.lokal) :
    op.evaluate s₁ c = op.evaluate s₂ c := by
  cases s₁
  cases s₂
  cases locals
  cases op <;> rfl

end Gabbro.Core.Ast.LowLevel
