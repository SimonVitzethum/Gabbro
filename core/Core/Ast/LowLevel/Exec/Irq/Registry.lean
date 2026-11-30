module

public import Core.Ast.LowLevel.Exec.Irq.Proofs.Control
public import Core.Ast.LowLevel.Exec.Irq.Proofs.Debug
public import Core.Ast.LowLevel.Exec.Irq.Proofs.Real

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Waechter Katalog

/-- The ten interrupt/debug forms of L7. Each statement is the closed packet of
    its form: generic obligations, its own meaning and a proved non-empty
    instance. None is a premise of acceptance. -/
def InterruptsOffAussage : Prop :=
  irqObligationsKern .interruptsOff ∧ InterruptsOffMeaningAussage ∧ IrqErfuellbarAussage .interruptsOff

def PriorityAtLeastAussage : Prop :=
  irqObligationsKern .priorityAtLeast ∧ PriorityMeaningAussage ∧ IrqErfuellbarAussage .priorityAtLeast

def SendInterruptAussage : Prop :=
  irqObligationsKern .sendInterrupt ∧ SendMeaningAussage ∧ IrqErfuellbarAussage .sendInterrupt

def RouteLineAussage : Prop :=
  irqObligationsKern .routeLine ∧ RouteMeaningAussage ∧ IrqErfuellbarAussage .routeLine

def TimerSetAussage : Prop :=
  irqObligationsKern .timerSet ∧ TimerMeaningAussage ∧ IrqErfuellbarAussage .timerSet

def WatchAussage : Prop :=
  irqObligationsKern .watch ∧ WatchMeaningAussage ∧ IrqErfuellbarAussage .watch

def DebugEntryAussage : Prop :=
  irqObligationsKern .debugEntry ∧ DebugEntryMeaningAussage ∧ IrqErfuellbarAussage .debugEntry

def StepAussage : Prop :=
  irqObligationsKern .step ∧ StepMeaningAussage ∧ IrqErfuellbarAussage .step

def CounterStartAussage : Prop :=
  irqObligationsKern .counterStart ∧ CounterMeaningAussage ∧ IrqErfuellbarAussage .counterStart

def PerfOverflowAussage : Prop :=
  irqObligationsKern .perfOverflowEntry ∧ PerfOverflowMeaningAussage ∧
    IrqErfuellbarAussage .perfOverflowEntry

/-- One pinned root for the whole interrupt/debug packet. -/
def IrqAussagen : Prop :=
  InterruptsOffAussage ∧ PriorityAtLeastAussage ∧ SendInterruptAussage ∧ RouteLineAussage ∧
    TimerSetAussage ∧ WatchAussage ∧ DebugEntryAussage ∧ StepAussage ∧
    CounterStartAussage ∧ PerfOverflowAussage

theorem irqKernPacket (form : IrqForm) : irqObligationsKern form := by
  unfold irqObligationsKern
  exact ⟨irqParse form, irqInversion form, irqEindeutig form, irqDruck form,
    irqElaboriert form, irqRealisiert form, irqAnnahme form, irqIdeal form,
    irqEinheit form, irqImpl form, irqFortschritt form, irqErhaltung form,
    irqSicher form, irqRegelAntwortSicher form, irqAussen form, irqKosten form,
    irqSchranken, irqEtiketten, irqFluss⟩

theorem interruptsOff_aussage : InterruptsOffAussage :=
  ⟨irqKernPacket .interruptsOff, interruptsOffMeaning, interruptsOffErfuellbar⟩

theorem priorityAtLeast_aussage : PriorityAtLeastAussage :=
  ⟨irqKernPacket .priorityAtLeast, priorityMeaning, priorityErfuellbar⟩

theorem sendInterrupt_aussage : SendInterruptAussage :=
  ⟨irqKernPacket .sendInterrupt, sendMeaning, sendErfuellbar⟩

theorem routeLine_aussage : RouteLineAussage :=
  ⟨irqKernPacket .routeLine, routeMeaning, routeErfuellbar⟩

theorem timerSet_aussage : TimerSetAussage :=
  ⟨irqKernPacket .timerSet, timerMeaning, timerErfuellbar⟩

theorem watch_aussage : WatchAussage :=
  ⟨irqKernPacket .watch, watchMeaning, watchErfuellbar⟩

theorem debugEntry_aussage : DebugEntryAussage :=
  ⟨irqKernPacket .debugEntry, debugEntryMeaning, debugEntryErfuellbar⟩

theorem step_aussage : StepAussage :=
  ⟨irqKernPacket .step, stepMeaning, stepErfuellbar⟩

theorem counterStart_aussage : CounterStartAussage :=
  ⟨irqKernPacket .counterStart, counterMeaning, counterStartErfuellbar⟩

theorem perfOverflow_aussage : PerfOverflowAussage :=
  ⟨irqKernPacket .perfOverflowEntry, perfOverflowMeaning, perfOverflowErfuellbar⟩

theorem irq_aussagen : IrqAussagen :=
  ⟨interruptsOff_aussage, priorityAtLeast_aussage, sendInterrupt_aussage, routeLine_aussage,
    timerSet_aussage, watch_aussage, debugEntry_aussage, step_aussage,
    counterStart_aussage, perfOverflow_aussage⟩

def MeaningAussageIrq : IrqForm → Prop
  | .interruptsOff => InterruptsOffMeaningAussage
  | .priorityAtLeast => PriorityMeaningAussage
  | .sendInterrupt => SendMeaningAussage
  | .routeLine => RouteMeaningAussage
  | .timerSet => TimerMeaningAussage
  | .watch => WatchMeaningAussage
  | .debugEntry => DebugEntryMeaningAussage
  | .step => StepMeaningAussage
  | .counterStart => CounterMeaningAussage
  | .perfOverflowEntry => PerfOverflowMeaningAussage

def statementsIrq (constructor : Lean.Name) (form : IrqForm) : RegistryStatements constructor .surface where
  realization := .surface (IrqParseAussage form ∧ IrqInversionAussage form ∧
    IrqEindeutigAussage form ∧ IrqDruckAussage form)
    (IrqElaboriertAussage form) (IrqRealisiertAussage form)
  acceptanceRule := IrqAnnahmeAussage form ∧ IrqAussenLokalAussage form ∧ MeaningAussageIrq form
  idealRule := IrqIdealAussage form
  unitsAndCommutation := IrqEinheitAussage form
  implementationRule := IrqImplAussage form
  preservation := IrqErhaltungAussage form ∧ IrqFortschrittAussage form ∧
    IrqRegelSicherAussage form ∧ IrqRegelAntwortSicherAussage form ∧ IrqKostenAussage form ∧
    IrqSchrankenAussage ∧ IrqEtikettenAussage ∧ IrqFlussAussage
  jointlySatisfiable := IrqErfuellbarAussage form

def schemaIrq (constructor : Lean.Name) : RegistrySchema constructor :=
  let form := if constructor == ``IrqTree.interruptsOff then IrqForm.interruptsOff
    else if constructor == ``IrqTree.priorityAtLeast then .priorityAtLeast
    else if constructor == ``IrqTree.sendInterrupt then .sendInterrupt
    else if constructor == ``IrqTree.routeLine then .routeLine
    else if constructor == ``IrqTree.timerSet then .timerSet
    else if constructor == ``IrqTree.watch then .watch
    else if constructor == ``IrqTree.debugEntry then .debugEntry
    else if constructor == ``IrqTree.step then .step
    else if constructor == ``IrqTree.counterStart then .counterStart
    else IrqForm.perfOverflowEntry
  ⟨.surface, statementsIrq constructor form⟩

end Gabbro.Core.Ast.LowLevel
