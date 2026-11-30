module

public import Core.Ast.LowLevel.Exec.Irq.Proofs.Common
public import Core.Ast.LowLevel.Exec.Irq.Proofs.IrqKern

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text Katalog Maschine Waechter
open Gabbro.Core.Annahme
open Gabbro.Core.Aussen

/-- Scoped mask: the acting frame records the mask, never halts and never
    publishes an outside answer. -/
def InterruptsOffMeaningAussage : Prop :=
  ∀ s c frame, IrqInstruction.maskInterrupts.evaluate s c = some frame →
    frame.masked = true ∧ frame.result = some .masked ∧ frame.halted = false

theorem interruptsOffMeaning : InterruptsOffMeaningAussage := by
  intro s c frame heval
  change (if (s.lokal c).halted then none else
    some { (s.lokal c) with masked := true, result := some .masked }) = some frame at heval
  split at heval
  · cases heval
  · rename_i hnot
    have hhalt : (s.lokal c).halted = false := Bool.eq_false_of_not_eq_true hnot
    cases heval
    exact ⟨rfl, rfl, hhalt⟩

/-- The priority threshold is written into the acting frame only. -/
def PriorityMeaningAussage : Prop :=
  ∀ floor s c frame, (IrqInstruction.setPriority floor).evaluate s c = some frame →
    frame.floor = floor ∧ frame.result = some (.prioritySet floor) ∧ frame.halted = false

theorem priorityMeaning : PriorityMeaningAussage := by
  intro floor s c frame heval
  change (if (s.lokal c).halted then none else
    some { (s.lokal c) with floor := floor, result := some (.prioritySet floor) }) = some frame at heval
  split at heval
  · cases heval
  · rename_i hnot
    have hhalt : (s.lokal c).halted = false := Bool.eq_false_of_not_eq_true hnot
    cases heval
    exact ⟨rfl, rfl, hhalt⟩

/-- A send appends exactly one origin to the acting frame; it does not by
    itself deliver an interrupt. Delivery is the machine duty of §4.4. -/
def SendMeaningAussage : Prop :=
  ∀ vector core s c frame, (IrqInstruction.sendInterrupt vector core).evaluate s c = some frame →
    frame.sends = (s.lokal c).sends ++ [(vector, core)] ∧
      frame.result = some (.interruptSent vector core) ∧ frame.halted = false

theorem sendMeaning : SendMeaningAussage := by
  intro vector core s c frame heval
  change (if (s.lokal c).halted then none else
    some { (s.lokal c) with
      sends := (s.lokal c).sends ++ [(vector, core)]
      result := some (.interruptSent vector core) }) = some frame at heval
  split at heval
  · cases heval
  · rename_i hnot
    have hhalt : (s.lokal c).halted = false := Bool.eq_false_of_not_eq_true hnot
    cases heval
    exact ⟨rfl, rfl, hhalt⟩

/-- A routed line is recorded with its core and priority in the acting frame. -/
def RouteMeaningAussage : Prop :=
  ∀ line core priority s c frame,
    (IrqInstruction.routeLine line core priority).evaluate s c = some frame →
    frame.routes = (s.lokal c).routes ++ [(line, core, priority)] ∧
      frame.result = some (.lineRouted line core priority) ∧ frame.halted = false

theorem routeMeaning : RouteMeaningAussage := by
  intro line core priority s c frame heval
  change (if (s.lokal c).halted then none else
    some { (s.lokal c) with
      routes := (s.lokal c).routes ++ [(line, core, priority)]
      result := some (.lineRouted line core priority) }) = some frame at heval
  split at heval
  · cases heval
  · rename_i hnot
    have hhalt : (s.lokal c).halted = false := Bool.eq_false_of_not_eq_true hnot
    cases heval
    exact ⟨rfl, rfl, hhalt⟩

/-- A timer programming appends one neutral deadline: absolute for `at`, a
    relative delay for `after`. -/
def TimerMeaningAussage : Prop :=
  ∀ kind value s c frame, (IrqInstruction.setTimer kind value).evaluate s c = some frame →
    frame.timers = (s.lokal c).timers ++ [(kind, value)] ∧
      frame.result = some (.timerSet kind value) ∧ frame.halted = false

theorem timerMeaning : TimerMeaningAussage := by
  intro kind value s c frame heval
  change (if (s.lokal c).halted then none else
    some { (s.lokal c) with
      timers := (s.lokal c).timers ++ [(kind, value)]
      result := some (.timerSet kind value) }) = some frame at heval
  split at heval
  · cases heval
  · rename_i hnot
    have hhalt : (s.lokal c).halted = false := Bool.eq_false_of_not_eq_true hnot
    cases heval
    exact ⟨rfl, rfl, hhalt⟩

theorem interruptsOffErfuellbar : IrqErfuellbarAussage .interruptsOff := by
  let scope : IrqScope := {}
  let tree : IrqTree .interruptsOff := .interruptsOff
  let op : IrqInstruction := .maskInterrupts
  let state := irqRefState op
  let next : IrqFrame := { (state.lokal entryContext) with
    masked := true, result := some .masked }
  have heval : op.evaluate state entryContext = some next := by
    simp only [op, state, next, IrqInstruction.evaluate, irqRefFrame, Bool.false_eq_true, reduceIte]
  exact irqErfuellbarVon .interruptsOff
    scope tree op next ((irqDruck .interruptsOff tree).2) rfl heval
    (by exact List.nodup_nil) (by exact List.nodup_nil) (by exact List.nodup_nil)

theorem priorityErfuellbar : IrqErfuellbarAussage .priorityAtLeast := by
  let scope : IrqScope := {}
  let floor : Nat := 3
  let tree : IrqTree .priorityAtLeast := .priorityAtLeast floor
  let op : IrqInstruction := .setPriority floor
  let state := irqRefState op
  let next : IrqFrame := { (state.lokal entryContext) with
    floor := floor, result := some (.prioritySet floor) }
  have heval : op.evaluate state entryContext = some next := by
    simp only [op, state, next, IrqInstruction.evaluate, irqRefFrame, Bool.false_eq_true, reduceIte]
  exact irqErfuellbarVon .priorityAtLeast
    scope tree op next ((irqDruck .priorityAtLeast tree).2) rfl heval
    (by exact List.nodup_nil) (by exact List.nodup_nil) (by exact List.nodup_nil)

theorem sendErfuellbar : IrqErfuellbarAussage .sendInterrupt := by
  let scope : IrqScope := {}
  let tree : IrqTree .sendInterrupt := .sendInterrupt 2 1
  let op : IrqInstruction := .sendInterrupt 2 1
  let state := irqRefState op
  let next : IrqFrame := { (state.lokal entryContext) with
    sends := (state.lokal entryContext).sends ++ [(2, 1)]
    result := some (.interruptSent 2 1) }
  have heval : op.evaluate state entryContext = some next := by
    simp only [op, state, next, IrqInstruction.evaluate, irqRefFrame, Bool.false_eq_true, reduceIte]
  exact irqErfuellbarVon .sendInterrupt
    scope tree op next ((irqDruck .sendInterrupt tree).2) rfl heval
    (by exact List.nodup_nil) (by exact List.nodup_nil) (by exact List.nodup_nil)

theorem routeErfuellbar : IrqErfuellbarAussage .routeLine := by
  let scope : IrqScope := {}
  let tree : IrqTree .routeLine := .routeLine 4 1 5
  let op : IrqInstruction := .routeLine 4 1 5
  let state := irqRefState op
  let next : IrqFrame := { (state.lokal entryContext) with
    routes := (state.lokal entryContext).routes ++ [(4, 1, 5)]
    result := some (.lineRouted 4 1 5) }
  have heval : op.evaluate state entryContext = some next := by
    simp only [op, state, next, IrqInstruction.evaluate, irqRefFrame, Bool.false_eq_true, reduceIte]
  exact irqErfuellbarVon .routeLine
    scope tree op next ((irqDruck .routeLine tree).2) rfl heval
    (by exact List.nodup_nil) (by exact List.nodup_nil) (by exact List.nodup_nil)

theorem timerErfuellbar : IrqErfuellbarAussage .timerSet := by
  let scope : IrqScope := {}
  let tree : IrqTree .timerSet := .timerSet .after 100
  let op : IrqInstruction := .setTimer .after 100
  let state := irqRefState op
  let next : IrqFrame := { (state.lokal entryContext) with
    timers := (state.lokal entryContext).timers ++ [(.after, 100)]
    result := some (.timerSet .after 100) }
  have heval : op.evaluate state entryContext = some next := by
    simp only [op, state, next, IrqInstruction.evaluate, irqRefFrame, Bool.false_eq_true, reduceIte]
  exact irqErfuellbarVon .timerSet
    scope tree op next ((irqDruck .timerSet tree).2) rfl heval
    (by exact List.nodup_nil) (by exact List.nodup_nil) (by exact List.nodup_nil)

end Gabbro.Core.Ast.LowLevel
