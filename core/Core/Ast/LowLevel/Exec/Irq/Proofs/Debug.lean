module

public import Core.Ast.LowLevel.Exec.Irq.Proofs.Common
public import Core.Ast.LowLevel.Exec.Irq.Proofs.IrqKern

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Gabbro.Core.Text Katalog Maschine Waechter
open Gabbro.Core.Annahme
open Gabbro.Core.Aussen

private def irqNameA : Identifier := keywordName 'a' [] (by decide) (by intro c h; cases h)
private def irqNameC : Identifier := keywordName 'c' [] (by decide) (by intro c h; cases h)
private def irqNameE : Identifier := keywordName 'e' [] (by decide) (by intro c h; cases h)

private def irqDebugScope : IrqScope where
  orte := [irqNameA]
  werte := [irqNameC]
  eintraege := [irqNameE]

private theorem irqScopeNodupO : (irqDebugScope.orte.map Subtype.val).Nodup := by
  simp only [irqDebugScope, List.map_cons, List.map_nil]
  exact List.nodup_singleton _

private theorem irqScopeNodupW : (irqDebugScope.werte.map Subtype.val).Nodup := by
  simp only [irqDebugScope, List.map_cons, List.map_nil]
  exact List.nodup_singleton _

private theorem irqScopeNodupE : (irqDebugScope.eintraege.map Subtype.val).Nodup := by
  simp only [irqDebugScope, List.map_cons, List.map_nil]
  exact List.nodup_singleton _

/-- Arming a watch slot has exactly two outcomes: an armed slot carrying the
    outside answer, or the explicit else handler when no row answers. Neither
    outcome halts and neither publishes an outside event. -/
def WatchMeaningAussage : Prop :=
  ∀ slot length mode failure s c frame,
    (IrqInstruction.armWatch slot length mode failure).evaluate s c = some frame →
    ((∃ v, (s.lokal c).werte slot = some v ∧
        frame.watches = (s.lokal c).watches ++ [(v, length, mode)] ∧
        frame.result = some (.watchArmed v length mode) ∧ frame.halted = false) ∨
      ((s.lokal c).werte slot = none ∧
        frame.watches = (s.lokal c).watches ∧
        frame.result = some (.watchElse failure) ∧ frame.halted = false))

theorem watchMeaning : WatchMeaningAussage := by
  intro slot length mode failure s c frame heval
  change (if (s.lokal c).halted then none else
    some ((s.lokal c).armWatchFrame slot length mode failure)) = some frame at heval
  split at heval
  · cases heval
  · rename_i hnot
    have hhalt : (s.lokal c).halted = false := Bool.eq_false_of_not_eq_true hnot
    cases heval
    unfold IrqFrame.armWatchFrame
    split
    · rename_i hsome
      left
      exact ⟨_, hsome, rfl, rfl, hhalt⟩
    · rename_i hnone
      right
      exact ⟨hnone, rfl, rfl, hhalt⟩

/-- A debug trap entry is installed once, on a fresh name, and never replaces
    an earlier declaration. -/
def DebugEntryMeaningAussage : Prop :=
  ∀ name kind s c frame, (IrqInstruction.declareTrap name kind).evaluate s c = some frame →
    (s.lokal c).entries.all (fun p => p.1.val != name.val) ∧
    frame.entries = (s.lokal c).entries ++ [(name, kind)] ∧
    frame.result = some (.trapDeclared name kind) ∧ frame.halted = false

theorem debugEntryMeaning : DebugEntryMeaningAussage := by
  intro name kind s c frame heval
  change (if (s.lokal c).halted then none else
    if (s.lokal c).entries.all (fun p => p.1.val != name.val) then
      some { (s.lokal c) with
        entries := (s.lokal c).entries ++ [(name, kind)]
        result := some (.trapDeclared name kind) }
    else none) = some frame at heval
  split at heval
  · cases heval
  · rename_i hnot
    have hhalt : (s.lokal c).halted = false := Bool.eq_false_of_not_eq_true hnot
    split at heval
    · rename_i hall
      cases heval
      exact ⟨hall, rfl, rfl, hhalt⟩
    · cases heval

/-- A single step records one target and one bound slot in the acting frame. -/
def StepMeaningAussage : Prop :=
  ∀ target slot s c frame, (IrqInstruction.setStep target slot).evaluate s c = some frame →
    frame.steps = (s.lokal c).steps ++ [(target, slot)] ∧
    frame.result = some (.stepped target slot) ∧ frame.halted = false

theorem stepMeaning : StepMeaningAussage := by
  intro target slot s c frame heval
  change (if (s.lokal c).halted then none else
    some { (s.lokal c) with
      steps := (s.lokal c).steps ++ [(target, slot)]
      result := some (.stepped target slot) }) = some frame at heval
  split at heval
  · cases heval
  · rename_i hnot
    have hhalt : (s.lokal c).halted = false := Bool.eq_false_of_not_eq_true hnot
    cases heval
    exact ⟨rfl, rfl, hhalt⟩

/-- Starting a counter either binds the row's handle in the destination slot
    or resumes at the else handler; the two channels are exhaustive. -/
def CounterMeaningAussage : Prop :=
  ∀ dest event failure s c frame,
    (IrqInstruction.startCounter dest event failure).evaluate s c = some frame →
    ((∃ v, (s.lokal c).werte dest = some v ∧ frame.werte dest = some v ∧
        frame.counters = (s.lokal c).counters ++ [(event, v)] ∧
        frame.result = some (.counterStarted dest event) ∧ frame.halted = false) ∨
      ((s.lokal c).werte dest = none ∧ frame.counters = (s.lokal c).counters ∧
        frame.result = some (.counterElse failure) ∧ frame.halted = false))

theorem counterMeaning : CounterMeaningAussage := by
  intro dest event failure s c frame heval
  change (if (s.lokal c).halted then none else
    some ((s.lokal c).startCounterFrame dest event failure)) = some frame at heval
  split at heval
  · cases heval
  · rename_i hnot
    have hhalt : (s.lokal c).halted = false := Bool.eq_false_of_not_eq_true hnot
    cases heval
    unfold IrqFrame.startCounterFrame
    split
    · rename_i hsome
      left
      exact ⟨_, hsome, by simp only [Function.update_self], rfl, rfl, hhalt⟩
    · rename_i hnone
      right
      exact ⟨hnone, rfl, rfl, hhalt⟩

/-- A performance-overflow trap is installed as a fresh trap entry. Its
    delivery is a machine `IrqDelivery` state, never a source-level halt. -/
def PerfOverflowMeaningAussage : Prop :=
  ∀ name s c frame, (IrqInstruction.declareTrap name .perfOverflow).evaluate s c = some frame →
    (s.lokal c).entries.all (fun p => p.1.val != name.val) ∧
    frame.entries = (s.lokal c).entries ++ [(name, .perfOverflow)] ∧
    frame.result = some (.trapDeclared name .perfOverflow) ∧ frame.halted = false

theorem perfOverflowMeaning : PerfOverflowMeaningAussage := by
  intro name s c frame heval
  exact debugEntryMeaning name .perfOverflow s c frame heval

theorem watchErfuellbar : IrqErfuellbarAussage .watch := by
  let tree : IrqTree .watch := .watch irqNameA 8 .onWrite irqNameC
  let op : IrqInstruction := .armWatch 0 8 .onWrite 0
  let state := irqRefState op
  let next : IrqFrame := { (state.lokal entryContext) with result := some (.watchElse 0) }
  have heval : op.evaluate state entryContext = some next := by
    simp only [op, state, next, IrqInstruction.evaluate, IrqFrame.armWatchFrame,
      irqRefFrame, Bool.false_eq_true, reduceIte, List.all_nil]
  exact irqErfuellbarVon .watch
    irqDebugScope tree op next ((irqDruck .watch tree).2) (by rfl) heval
    irqScopeNodupO irqScopeNodupW irqScopeNodupE

theorem debugEntryErfuellbar : IrqErfuellbarAussage .debugEntry := by
  let tree : IrqTree .debugEntry := .debugEntry irqNameE .breakpoint
  let op : IrqInstruction := .declareTrap irqNameE .breakpoint
  let state := irqRefState op
  let next : IrqFrame := { (state.lokal entryContext) with
    entries := (state.lokal entryContext).entries ++ [(irqNameE, .breakpoint)]
    result := some (.trapDeclared irqNameE .breakpoint) }
  have heval : op.evaluate state entryContext = some next := by
    simp only [op, state, next, IrqInstruction.evaluate, irqRefFrame, Bool.false_eq_true, reduceIte, List.all_nil]
  exact irqErfuellbarVon .debugEntry
    irqDebugScope tree op next ((irqDruck .debugEntry tree).2) (by rfl) heval
    irqScopeNodupO irqScopeNodupW irqScopeNodupE

theorem stepErfuellbar : IrqErfuellbarAussage .step := by
  let tree : IrqTree .step := .step .thread irqNameA
  let op : IrqInstruction := .setStep .thread 0
  let state := irqRefState op
  let next : IrqFrame := { (state.lokal entryContext) with
    steps := (state.lokal entryContext).steps ++ [(.thread, 0)]
    result := some (.stepped .thread 0) }
  have heval : op.evaluate state entryContext = some next := by
    simp only [op, state, next, IrqInstruction.evaluate, irqRefFrame, Bool.false_eq_true, reduceIte, List.all_nil]
  exact irqErfuellbarVon .step
    irqDebugScope tree op next ((irqDruck .step tree).2) (by rfl) heval
    irqScopeNodupO irqScopeNodupW irqScopeNodupE

theorem counterStartErfuellbar : IrqErfuellbarAussage .counterStart := by
  let tree : IrqTree .counterStart := .counterStart irqNameC .cycles irqNameC
  let op : IrqInstruction := .startCounter 0 .cycles 0
  let state := irqRefState op
  let next : IrqFrame := { (state.lokal entryContext) with result := some (.counterElse 0) }
  have heval : op.evaluate state entryContext = some next := by
    simp only [op, state, next, IrqInstruction.evaluate, IrqFrame.startCounterFrame,
      irqRefFrame, Bool.false_eq_true, reduceIte, List.all_nil]
  exact irqErfuellbarVon .counterStart
    irqDebugScope tree op next ((irqDruck .counterStart tree).2) (by rfl) heval
    irqScopeNodupO irqScopeNodupW irqScopeNodupE

theorem perfOverflowErfuellbar : IrqErfuellbarAussage .perfOverflowEntry := by
  let tree : IrqTree .perfOverflowEntry := .perfOverflowEntry irqNameE
  let op : IrqInstruction := .declareTrap irqNameE .perfOverflow
  let state := irqRefState op
  let next : IrqFrame := { (state.lokal entryContext) with
    entries := (state.lokal entryContext).entries ++ [(irqNameE, .perfOverflow)]
    result := some (.trapDeclared irqNameE .perfOverflow) }
  have heval : op.evaluate state entryContext = some next := by
    simp only [op, state, next, IrqInstruction.evaluate, irqRefFrame, Bool.false_eq_true, reduceIte, List.all_nil]
  exact irqErfuellbarVon .perfOverflowEntry
    irqDebugScope tree op next ((irqDruck .perfOverflowEntry tree).2) (by rfl) heval
    irqScopeNodupO irqScopeNodupW irqScopeNodupE

end Gabbro.Core.Ast.LowLevel
