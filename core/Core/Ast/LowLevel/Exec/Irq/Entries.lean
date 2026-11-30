module

public import Core.Ast.LowLevel.Exec.Irq.Registry

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Waechter

theorem irqKernConj {form : IrqForm} (kern : irqObligationsKern form) :
    IrqParseAussage form ∧ IrqInversionAussage form ∧ IrqEindeutigAussage form ∧
    IrqDruckAussage form ∧ IrqElaboriertAussage form ∧ IrqRealisiertAussage form ∧
    IrqAnnahmeAussage form ∧ IrqIdealAussage form ∧ IrqEinheitAussage form ∧
    IrqImplAussage form ∧ IrqFortschrittAussage form ∧ IrqErhaltungAussage form ∧
    IrqRegelSicherAussage form ∧ IrqRegelAntwortSicherAussage form ∧
    IrqAussenLokalAussage form ∧ IrqKostenAussage form ∧
    IrqSchrankenAussage ∧ IrqEtikettenAussage ∧ IrqFlussAussage := kern

public def interruptsOffEntry : RegistryEntry ``IrqTree.interruptsOff (schemaIrq ``IrqTree.interruptsOff) := by
  simp only [schemaIrq, beq_iff_eq, Lean.Name.str.injEq, String.reduceEq, and_false,
    ite_true, ite_false, statementsIrq, MeaningAussageIrq]
  rcases (show irqObligationsKern .interruptsOff ∧ InterruptsOffMeaningAussage ∧
    IrqErfuellbarAussage .interruptsOff from interruptsOff_aussage) with ⟨hkern, hMeaning, hJoint⟩
  rcases irqKernConj hkern with ⟨hParse, hInv, hEindeutig, hDruck, hElab, hReal, hAnnahme,
    hIdeal, hEinheit, hImpl, hFortschritt, hErhaltung, hSicher, hAntwortSicher,
    hAussen, hKosten, hSchranken, hEtiketten, hFluss⟩
  exact ⟨.surface ⟨hParse, hInv, hEindeutig, hDruck⟩ hElab hReal,
    ⟨hAnnahme, hAussen, hMeaning⟩, hIdeal, hEinheit, hImpl,
    ⟨hErhaltung, hFortschritt, hSicher, hAntwortSicher, hKosten, hSchranken,
      hEtiketten, hFluss⟩, hJoint⟩

public def priorityAtLeastEntry : RegistryEntry ``IrqTree.priorityAtLeast (schemaIrq ``IrqTree.priorityAtLeast) := by
  simp only [schemaIrq, beq_iff_eq, Lean.Name.str.injEq, String.reduceEq, and_false,
    ite_true, ite_false, statementsIrq, MeaningAussageIrq]
  rcases (show irqObligationsKern .priorityAtLeast ∧ PriorityMeaningAussage ∧
    IrqErfuellbarAussage .priorityAtLeast from priorityAtLeast_aussage) with ⟨hkern, hMeaning, hJoint⟩
  rcases irqKernConj hkern with ⟨hParse, hInv, hEindeutig, hDruck, hElab, hReal, hAnnahme,
    hIdeal, hEinheit, hImpl, hFortschritt, hErhaltung, hSicher, hAntwortSicher,
    hAussen, hKosten, hSchranken, hEtiketten, hFluss⟩
  exact ⟨.surface ⟨hParse, hInv, hEindeutig, hDruck⟩ hElab hReal,
    ⟨hAnnahme, hAussen, hMeaning⟩, hIdeal, hEinheit, hImpl,
    ⟨hErhaltung, hFortschritt, hSicher, hAntwortSicher, hKosten, hSchranken,
      hEtiketten, hFluss⟩, hJoint⟩

public def sendInterruptEntry : RegistryEntry ``IrqTree.sendInterrupt (schemaIrq ``IrqTree.sendInterrupt) := by
  simp only [schemaIrq, beq_iff_eq, Lean.Name.str.injEq, String.reduceEq, and_false,
    ite_true, ite_false, statementsIrq, MeaningAussageIrq]
  rcases (show irqObligationsKern .sendInterrupt ∧ SendMeaningAussage ∧
    IrqErfuellbarAussage .sendInterrupt from sendInterrupt_aussage) with ⟨hkern, hMeaning, hJoint⟩
  rcases irqKernConj hkern with ⟨hParse, hInv, hEindeutig, hDruck, hElab, hReal, hAnnahme,
    hIdeal, hEinheit, hImpl, hFortschritt, hErhaltung, hSicher, hAntwortSicher,
    hAussen, hKosten, hSchranken, hEtiketten, hFluss⟩
  exact ⟨.surface ⟨hParse, hInv, hEindeutig, hDruck⟩ hElab hReal,
    ⟨hAnnahme, hAussen, hMeaning⟩, hIdeal, hEinheit, hImpl,
    ⟨hErhaltung, hFortschritt, hSicher, hAntwortSicher, hKosten, hSchranken,
      hEtiketten, hFluss⟩, hJoint⟩

public def routeLineEntry : RegistryEntry ``IrqTree.routeLine (schemaIrq ``IrqTree.routeLine) := by
  simp only [schemaIrq, beq_iff_eq, Lean.Name.str.injEq, String.reduceEq, and_false,
    ite_true, ite_false, statementsIrq, MeaningAussageIrq]
  rcases (show irqObligationsKern .routeLine ∧ RouteMeaningAussage ∧
    IrqErfuellbarAussage .routeLine from routeLine_aussage) with ⟨hkern, hMeaning, hJoint⟩
  rcases irqKernConj hkern with ⟨hParse, hInv, hEindeutig, hDruck, hElab, hReal, hAnnahme,
    hIdeal, hEinheit, hImpl, hFortschritt, hErhaltung, hSicher, hAntwortSicher,
    hAussen, hKosten, hSchranken, hEtiketten, hFluss⟩
  exact ⟨.surface ⟨hParse, hInv, hEindeutig, hDruck⟩ hElab hReal,
    ⟨hAnnahme, hAussen, hMeaning⟩, hIdeal, hEinheit, hImpl,
    ⟨hErhaltung, hFortschritt, hSicher, hAntwortSicher, hKosten, hSchranken,
      hEtiketten, hFluss⟩, hJoint⟩

public def timerSetEntry : RegistryEntry ``IrqTree.timerSet (schemaIrq ``IrqTree.timerSet) := by
  simp only [schemaIrq, beq_iff_eq, Lean.Name.str.injEq, String.reduceEq, and_false,
    ite_true, ite_false, statementsIrq, MeaningAussageIrq]
  rcases (show irqObligationsKern .timerSet ∧ TimerMeaningAussage ∧
    IrqErfuellbarAussage .timerSet from timerSet_aussage) with ⟨hkern, hMeaning, hJoint⟩
  rcases irqKernConj hkern with ⟨hParse, hInv, hEindeutig, hDruck, hElab, hReal, hAnnahme,
    hIdeal, hEinheit, hImpl, hFortschritt, hErhaltung, hSicher, hAntwortSicher,
    hAussen, hKosten, hSchranken, hEtiketten, hFluss⟩
  exact ⟨.surface ⟨hParse, hInv, hEindeutig, hDruck⟩ hElab hReal,
    ⟨hAnnahme, hAussen, hMeaning⟩, hIdeal, hEinheit, hImpl,
    ⟨hErhaltung, hFortschritt, hSicher, hAntwortSicher, hKosten, hSchranken,
      hEtiketten, hFluss⟩, hJoint⟩

public def watchEntry : RegistryEntry ``IrqTree.watch (schemaIrq ``IrqTree.watch) := by
  simp only [schemaIrq, beq_iff_eq, Lean.Name.str.injEq, String.reduceEq, and_false,
    ite_true, ite_false, statementsIrq, MeaningAussageIrq]
  rcases (show irqObligationsKern .watch ∧ WatchMeaningAussage ∧
    IrqErfuellbarAussage .watch from watch_aussage) with ⟨hkern, hMeaning, hJoint⟩
  rcases irqKernConj hkern with ⟨hParse, hInv, hEindeutig, hDruck, hElab, hReal, hAnnahme,
    hIdeal, hEinheit, hImpl, hFortschritt, hErhaltung, hSicher, hAntwortSicher,
    hAussen, hKosten, hSchranken, hEtiketten, hFluss⟩
  exact ⟨.surface ⟨hParse, hInv, hEindeutig, hDruck⟩ hElab hReal,
    ⟨hAnnahme, hAussen, hMeaning⟩, hIdeal, hEinheit, hImpl,
    ⟨hErhaltung, hFortschritt, hSicher, hAntwortSicher, hKosten, hSchranken,
      hEtiketten, hFluss⟩, hJoint⟩

public def debugEntryEntry : RegistryEntry ``IrqTree.debugEntry (schemaIrq ``IrqTree.debugEntry) := by
  simp only [schemaIrq, beq_iff_eq, Lean.Name.str.injEq, String.reduceEq, and_false,
    ite_true, ite_false, statementsIrq, MeaningAussageIrq]
  rcases (show irqObligationsKern .debugEntry ∧ DebugEntryMeaningAussage ∧
    IrqErfuellbarAussage .debugEntry from debugEntry_aussage) with ⟨hkern, hMeaning, hJoint⟩
  rcases irqKernConj hkern with ⟨hParse, hInv, hEindeutig, hDruck, hElab, hReal, hAnnahme,
    hIdeal, hEinheit, hImpl, hFortschritt, hErhaltung, hSicher, hAntwortSicher,
    hAussen, hKosten, hSchranken, hEtiketten, hFluss⟩
  exact ⟨.surface ⟨hParse, hInv, hEindeutig, hDruck⟩ hElab hReal,
    ⟨hAnnahme, hAussen, hMeaning⟩, hIdeal, hEinheit, hImpl,
    ⟨hErhaltung, hFortschritt, hSicher, hAntwortSicher, hKosten, hSchranken,
      hEtiketten, hFluss⟩, hJoint⟩

public def stepEntry : RegistryEntry ``IrqTree.step (schemaIrq ``IrqTree.step) := by
  simp only [schemaIrq, beq_iff_eq, Lean.Name.str.injEq, String.reduceEq, and_false,
    ite_true, ite_false, statementsIrq, MeaningAussageIrq]
  rcases (show irqObligationsKern .step ∧ StepMeaningAussage ∧
    IrqErfuellbarAussage .step from step_aussage) with ⟨hkern, hMeaning, hJoint⟩
  rcases irqKernConj hkern with ⟨hParse, hInv, hEindeutig, hDruck, hElab, hReal, hAnnahme,
    hIdeal, hEinheit, hImpl, hFortschritt, hErhaltung, hSicher, hAntwortSicher,
    hAussen, hKosten, hSchranken, hEtiketten, hFluss⟩
  exact ⟨.surface ⟨hParse, hInv, hEindeutig, hDruck⟩ hElab hReal,
    ⟨hAnnahme, hAussen, hMeaning⟩, hIdeal, hEinheit, hImpl,
    ⟨hErhaltung, hFortschritt, hSicher, hAntwortSicher, hKosten, hSchranken,
      hEtiketten, hFluss⟩, hJoint⟩

public def counterStartEntry : RegistryEntry ``IrqTree.counterStart (schemaIrq ``IrqTree.counterStart) := by
  simp only [schemaIrq, beq_iff_eq, Lean.Name.str.injEq, String.reduceEq, and_false,
    ite_true, ite_false, statementsIrq, MeaningAussageIrq]
  rcases (show irqObligationsKern .counterStart ∧ CounterMeaningAussage ∧
    IrqErfuellbarAussage .counterStart from counterStart_aussage) with ⟨hkern, hMeaning, hJoint⟩
  rcases irqKernConj hkern with ⟨hParse, hInv, hEindeutig, hDruck, hElab, hReal, hAnnahme,
    hIdeal, hEinheit, hImpl, hFortschritt, hErhaltung, hSicher, hAntwortSicher,
    hAussen, hKosten, hSchranken, hEtiketten, hFluss⟩
  exact ⟨.surface ⟨hParse, hInv, hEindeutig, hDruck⟩ hElab hReal,
    ⟨hAnnahme, hAussen, hMeaning⟩, hIdeal, hEinheit, hImpl,
    ⟨hErhaltung, hFortschritt, hSicher, hAntwortSicher, hKosten, hSchranken,
      hEtiketten, hFluss⟩, hJoint⟩

public def perfOverflowEntry : RegistryEntry ``IrqTree.perfOverflowEntry (schemaIrq ``IrqTree.perfOverflowEntry) := by
  simp only [schemaIrq, beq_iff_eq, Lean.Name.str.injEq, String.reduceEq, and_false,
    ite_true, ite_false, statementsIrq, MeaningAussageIrq]
  rcases (show irqObligationsKern .perfOverflowEntry ∧ PerfOverflowMeaningAussage ∧
    IrqErfuellbarAussage .perfOverflowEntry from perfOverflow_aussage) with ⟨hkern, hMeaning, hJoint⟩
  rcases irqKernConj hkern with ⟨hParse, hInv, hEindeutig, hDruck, hElab, hReal, hAnnahme,
    hIdeal, hEinheit, hImpl, hFortschritt, hErhaltung, hSicher, hAntwortSicher,
    hAussen, hKosten, hSchranken, hEtiketten, hFluss⟩
  exact ⟨.surface ⟨hParse, hInv, hEindeutig, hDruck⟩ hElab hReal,
    ⟨hAnnahme, hAussen, hMeaning⟩, hIdeal, hEinheit, hImpl,
    ⟨hErhaltung, hFortschritt, hSicher, hAntwortSicher, hKosten, hSchranken,
      hEtiketten, hFluss⟩, hJoint⟩

end Gabbro.Core.Ast.LowLevel
