module

public import Core.Ast.LowLevel.Exec.Registry
public import Core.Ast.LowLevel.Exec.Proofs.ExecKern
public import Core.Ast.LowLevel.Exec.Proofs.ExecStateDecl
public import Core.Ast.LowLevel.Exec.Proofs.ExecJump
public import Core.Ast.LowLevel.Exec.Proofs.Handoff
public import Core.Ast.LowLevel.Exec.Proofs.ExecWait
public import Core.Ast.LowLevel.Exec.Proofs.ExecStop
public import Core.Ast.LowLevel.Exec.Proofs.ExecEntry
public import Core.Ast.LowLevel.Exec.Proofs.ExecCaps
public import Core.Ast.LowLevel.Exec.Proofs.ExecCycles
public import Core.Ast.LowLevel.Exec.Proofs.ExecAttestJointProofs
public import Core.Ast.LowLevel.Exec.Proofs.Platform.ExecSuspend
public import Core.Ast.LowLevel.Exec.Proofs.Platform.ExecMicrocode
public import Core.Ast.LowLevel.Exec.Proofs.Platform.ExecStartCore

namespace Gabbro.Core.Ast.LowLevel

open Waechter

private theorem kernConj {form : ExecForm} (kern : execObligationsKern form) :
    ExecParseAussage form ∧ ExecInversionAussage form ∧ ExecEindeutigAussage form ∧
    ExecDruckAussage form ∧ ExecElaboriertAussage form ∧ ExecRealisiertAussage form ∧
    ExecAnnahmeAussage form ∧ ExecIdealAussage form ∧ ExecEinheitAussage form ∧
    ExecImplAussage form ∧ ExecFortschrittAussage form ∧ ExecErhaltungAussage form ∧
    ExecRegelSicherAussage form ∧ ExecRegelAntwortSicherAussage form ∧
    ExecAussenLokalAussage form ∧ ExecKostenAussage form ∧
    ExecSchrankenAussage ∧ ExecEtikettenAussage ∧ ExecFlussAussage := kern

public def stateDeclEntry : RegistryEntry ``ExecTree.stateDecl (schemaExec ``ExecTree.stateDecl) := by
  simp only [schemaExec, beq_iff_eq, Lean.Name.str.injEq, String.reduceEq, and_false,
    ite_true, ite_false, statementsExec, MeaningAussageExec, JointAussageExec]
  rcases (show execObligationsKern .stateDecl ∧ StateDeclMeaningAussage ∧
    ExecErfuellbarAussage .stateDecl from stateDecl_aussage) with ⟨hkern, hMeaning, hJoint⟩
  rcases kernConj hkern with ⟨hParse, hInv, hEindeutig, hDruck, hElab, hReal, hAnnahme,
    hIdeal, hEinheit, hImpl, hFortschritt, hErhaltung, hSicher, hAntwortSicher,
    hAussen, hKosten, hSchranken, hEtiketten, hFluss⟩
  exact ⟨.surface ⟨hParse, hInv, hEindeutig, hDruck⟩ hElab hReal,
    ⟨hAnnahme, hAussen, hMeaning⟩, hIdeal, hEinheit, hImpl,
    ⟨hErhaltung, hFortschritt, hSicher, hAntwortSicher, hKosten, hSchranken,
      hEtiketten, hFluss⟩, hJoint⟩

public def jumpEntry : RegistryEntry ``ExecTree.jump (schemaExec ``ExecTree.jump) := by
  simp only [schemaExec, beq_iff_eq, Lean.Name.str.injEq, String.reduceEq, and_false,
    ite_true, ite_false, statementsExec, MeaningAussageExec, JointAussageExec]
  rcases (show execObligationsKern .jump ∧ JumpMeaningAussage ∧
    JumpJointAussage from jump_aussage) with ⟨hkern, hMeaning, hJoint⟩
  rcases kernConj hkern with ⟨hParse, hInv, hEindeutig, hDruck, hElab, hReal, hAnnahme,
    hIdeal, hEinheit, hImpl, hFortschritt, hErhaltung, hSicher, hAntwortSicher,
    hAussen, hKosten, hSchranken, hEtiketten, hFluss⟩
  exact ⟨.surface ⟨hParse, hInv, hEindeutig, hDruck⟩ hElab hReal,
    ⟨hAnnahme, hAussen, hMeaning⟩, hIdeal, hEinheit, hImpl,
    ⟨hErhaltung, hFortschritt, hSicher, hAntwortSicher, hKosten, hSchranken,
      hEtiketten, hFluss⟩, hJoint⟩

public def jumpLongEntry : RegistryEntry ``ExecTree.jumpLong (schemaExec ``ExecTree.jumpLong) := by
  simp only [schemaExec, beq_iff_eq, Lean.Name.str.injEq, String.reduceEq, and_false,
    ite_true, ite_false, statementsExec, MeaningAussageExec, JointAussageExec]
  rcases (show execObligationsKern .jumpLong ∧ JumpLongMeaningAussage ∧
    JumpLongJointAussage from jumpLong_aussage) with ⟨hkern, hMeaning, hJoint⟩
  rcases kernConj hkern with ⟨hParse, hInv, hEindeutig, hDruck, hElab, hReal, hAnnahme,
    hIdeal, hEinheit, hImpl, hFortschritt, hErhaltung, hSicher, hAntwortSicher,
    hAussen, hKosten, hSchranken, hEtiketten, hFluss⟩
  exact ⟨.surface ⟨hParse, hInv, hEindeutig, hDruck⟩ hElab hReal,
    ⟨hAnnahme, hAussen, hMeaning⟩, hIdeal, hEinheit, hImpl,
    ⟨hErhaltung, hFortschritt, hSicher, hAntwortSicher, hKosten, hSchranken,
      hEtiketten, hFluss⟩, hJoint⟩

public def waitInterruptEntry : RegistryEntry ``ExecTree.waitInterrupt (schemaExec ``ExecTree.waitInterrupt) := by
  simp only [schemaExec, beq_iff_eq, Lean.Name.str.injEq, String.reduceEq, and_false,
    ite_true, ite_false, statementsExec, MeaningAussageExec, JointAussageExec]
  rcases (show execObligationsKern .waitInterrupt ∧ WaitMeaningAussage ∧
    WaitJointAussage from wait_aussage) with ⟨hkern, hMeaning, hJoint⟩
  rcases kernConj hkern with ⟨hParse, hInv, hEindeutig, hDruck, hElab, hReal, hAnnahme,
    hIdeal, hEinheit, hImpl, hFortschritt, hErhaltung, hSicher, hAntwortSicher,
    hAussen, hKosten, hSchranken, hEtiketten, hFluss⟩
  exact ⟨.surface ⟨hParse, hInv, hEindeutig, hDruck⟩ hElab hReal,
    ⟨hAnnahme, hAussen, hMeaning⟩, hIdeal, hEinheit, hImpl,
    ⟨hErhaltung, hFortschritt, hSicher, hAntwortSicher, hKosten, hSchranken,
      hEtiketten, hFluss⟩, hJoint⟩

public def stopCoreEntry : RegistryEntry ``ExecTree.stopCore (schemaExec ``ExecTree.stopCore) := by
  simp only [schemaExec, beq_iff_eq, Lean.Name.str.injEq, String.reduceEq, and_false,
    ite_true, ite_false, statementsExec, MeaningAussageExec, JointAussageExec]
  rcases (show execObligationsKern .stopCore ∧ StopMeaningAussage ∧
    StopJointAussage from stop_aussage) with ⟨hkern, hMeaning, hJoint⟩
  rcases kernConj hkern with ⟨hParse, hInv, hEindeutig, hDruck, hElab, hReal, hAnnahme,
    hIdeal, hEinheit, hImpl, hFortschritt, hErhaltung, hSicher, hAntwortSicher,
    hAussen, hKosten, hSchranken, hEtiketten, hFluss⟩
  exact ⟨.surface ⟨hParse, hInv, hEindeutig, hDruck⟩ hElab hReal,
    ⟨hAnnahme, hAussen, hMeaning⟩, hIdeal, hEinheit, hImpl,
    ⟨hErhaltung, hFortschritt, hSicher, hAntwortSicher, hKosten, hSchranken,
      hEtiketten, hFluss⟩, hJoint⟩

public def entryDeclEntry : RegistryEntry ``ExecTree.entryDecl (schemaExec ``ExecTree.entryDecl) := by
  simp only [schemaExec, beq_iff_eq, Lean.Name.str.injEq, String.reduceEq, and_false,
    ite_true, ite_false, statementsExec, MeaningAussageExec, JointAussageExec]
  rcases (show execObligationsKern .entryDecl ∧ EntryMeaningAussage ∧
    ExecErfuellbarAussage .entryDecl from entry_aussage) with ⟨hkern, hMeaning, hJoint⟩
  rcases kernConj hkern with ⟨hParse, hInv, hEindeutig, hDruck, hElab, hReal, hAnnahme,
    hIdeal, hEinheit, hImpl, hFortschritt, hErhaltung, hSicher, hAntwortSicher,
    hAussen, hKosten, hSchranken, hEtiketten, hFluss⟩
  exact ⟨.surface ⟨hParse, hInv, hEindeutig, hDruck⟩ hElab hReal,
    ⟨hAnnahme, hAussen, hMeaning⟩, hIdeal, hEinheit, hImpl,
    ⟨hErhaltung, hFortschritt, hSicher, hAntwortSicher, hKosten, hSchranken,
      hEtiketten, hFluss⟩, hJoint⟩

public def cpuCapsEntry : RegistryEntry ``ExecTree.cpuCaps (schemaExec ``ExecTree.cpuCaps) := by
  simp only [schemaExec, beq_iff_eq, Lean.Name.str.injEq, String.reduceEq, and_false,
    ite_true, ite_false, statementsExec, MeaningAussageExec, JointAussageExec]
  rcases (show execObligationsKern .cpuCaps ∧ CapsMeaningAussage ∧
    CapsJointAussage from caps_aussage) with ⟨hkern, hMeaning, hJoint⟩
  rcases kernConj hkern with ⟨hParse, hInv, hEindeutig, hDruck, hElab, hReal, hAnnahme,
    hIdeal, hEinheit, hImpl, hFortschritt, hErhaltung, hSicher, hAntwortSicher,
    hAussen, hKosten, hSchranken, hEtiketten, hFluss⟩
  exact ⟨.surface ⟨hParse, hInv, hEindeutig, hDruck⟩ hElab hReal,
    ⟨hAnnahme, hAussen, hMeaning⟩, hIdeal, hEinheit, hImpl,
    ⟨hErhaltung, hFortschritt, hSicher, hAntwortSicher, hKosten, hSchranken,
      hEtiketten, hFluss⟩, hJoint⟩

public def cpuCyclesEntry : RegistryEntry ``ExecTree.cpuCycles (schemaExec ``ExecTree.cpuCycles) := by
  simp only [schemaExec, beq_iff_eq, Lean.Name.str.injEq, String.reduceEq, and_false,
    ite_true, ite_false, statementsExec, MeaningAussageExec, JointAussageExec]
  rcases (show execObligationsKern .cpuCycles ∧ CyclesMeaningAussage ∧
    CyclesJointAussage from cycles_aussage) with ⟨hkern, hMeaning, hJoint⟩
  rcases kernConj hkern with ⟨hParse, hInv, hEindeutig, hDruck, hElab, hReal, hAnnahme,
    hIdeal, hEinheit, hImpl, hFortschritt, hErhaltung, hSicher, hAntwortSicher,
    hAussen, hKosten, hSchranken, hEtiketten, hFluss⟩
  exact ⟨.surface ⟨hParse, hInv, hEindeutig, hDruck⟩ hElab hReal,
    ⟨hAnnahme, hAussen, hMeaning⟩, hIdeal, hEinheit, hImpl,
    ⟨hErhaltung, hFortschritt, hSicher, hAntwortSicher, hKosten, hSchranken,
      hEtiketten, hFluss⟩, hJoint⟩


public def measureEntry : RegistryEntry ``ExecTree.measure (schemaExec ``ExecTree.measure) := by
  simp only [schemaExec, beq_iff_eq, Lean.Name.str.injEq, String.reduceEq, and_false,
    ite_true, ite_false, statementsExec, MeaningAussageExec, JointAussageExec]
  rcases (show execObligationsKern .measure ∧ MeasureMeaningAussage ∧
    MeasureJointAussage from measure_aussage) with ⟨hkern, hMeaning, hJoint⟩
  rcases kernConj hkern with ⟨hParse, hInv, hEindeutig, hDruck, hElab, hReal, hAnnahme,
    hIdeal, hEinheit, hImpl, hFortschritt, hErhaltung, hSicher, hAntwortSicher,
    hAussen, hKosten, hSchranken, hEtiketten, hFluss⟩
  exact ⟨.surface ⟨hParse, hInv, hEindeutig, hDruck⟩ hElab hReal,
    ⟨hAnnahme, hAussen, hMeaning⟩, hIdeal, hEinheit, hImpl,
    ⟨hErhaltung, hFortschritt, hSicher, hAntwortSicher, hKosten, hSchranken,
      hEtiketten, hFluss⟩, hJoint⟩

public def attestEntry : RegistryEntry ``ExecTree.attest (schemaExec ``ExecTree.attest) := by
  simp only [schemaExec, beq_iff_eq, Lean.Name.str.injEq, String.reduceEq, and_false,
    ite_true, ite_false, statementsExec, MeaningAussageExec, JointAussageExec]
  rcases (show execObligationsKern .attest ∧ AttestReflectsAussage ∧ AttestElseAussage ∧
    AttestJointAussage ∧ MeasureAttestJointAussage from attest_aussage) with
    ⟨hkern, hMeaning, hElse, hJoint, hBoth⟩
  rcases kernConj hkern with ⟨hParse, hInv, hEindeutig, hDruck, hElab, hReal, hAnnahme,
    hIdeal, hEinheit, hImpl, hFortschritt, hErhaltung, hSicher, hAntwortSicher,
    hAussen, hKosten, hSchranken, hEtiketten, hFluss⟩
  exact ⟨.surface ⟨hParse, hInv, hEindeutig, hDruck⟩ hElab hReal,
    ⟨hAnnahme, hAussen, ⟨hMeaning, hElse⟩⟩, hIdeal, hEinheit, hImpl,
    ⟨hErhaltung, hFortschritt, hSicher, hAntwortSicher, hKosten, hSchranken,
      hEtiketten, hFluss⟩, ⟨hJoint, hBoth⟩⟩


public def suspendSystemEntry : RegistryEntry ``ExecTree.suspendSystem (schemaExec ``ExecTree.suspendSystem) := by
  simp only [schemaExec, beq_iff_eq, Lean.Name.str.injEq, String.reduceEq, and_false,
    ite_true, ite_false, statementsExec, MeaningAussageExec, JointAussageExec]
  rcases (show execObligationsKern .suspendSystem ∧ SuspendSystemMeaningAussage ∧
    SuspendSystemJointAussage from suspendSystem_aussage) with ⟨hkern, hMeaning, hJoint⟩
  rcases kernConj hkern with ⟨hParse, hInv, hEindeutig, hDruck, hElab, hReal, hAnnahme,
    hIdeal, hEinheit, hImpl, hFortschritt, hErhaltung, hSicher, hAntwortSicher,
    hAussen, hKosten, hSchranken, hEtiketten, hFluss⟩
  exact ⟨.surface ⟨hParse, hInv, hEindeutig, hDruck⟩ hElab hReal,
    ⟨hAnnahme, hAussen, hMeaning⟩, hIdeal, hEinheit, hImpl,
    ⟨hErhaltung, hFortschritt, hSicher, hAntwortSicher, hKosten, hSchranken,
      hEtiketten, hFluss⟩, hJoint⟩

public def suspendCoreEntry : RegistryEntry ``ExecTree.suspendCore (schemaExec ``ExecTree.suspendCore) := by
  simp only [schemaExec, beq_iff_eq, Lean.Name.str.injEq, String.reduceEq, and_false,
    ite_true, ite_false, statementsExec, MeaningAussageExec, JointAussageExec]
  rcases (show execObligationsKern .suspendCore ∧ SuspendCoreMeaningAussage ∧
    SuspendCoreJointAussage from suspendCore_aussage) with ⟨hkern, hMeaning, hJoint⟩
  rcases kernConj hkern with ⟨hParse, hInv, hEindeutig, hDruck, hElab, hReal, hAnnahme,
    hIdeal, hEinheit, hImpl, hFortschritt, hErhaltung, hSicher, hAntwortSicher,
    hAussen, hKosten, hSchranken, hEtiketten, hFluss⟩
  exact ⟨.surface ⟨hParse, hInv, hEindeutig, hDruck⟩ hElab hReal,
    ⟨hAnnahme, hAussen, hMeaning⟩, hIdeal, hEinheit, hImpl,
    ⟨hErhaltung, hFortschritt, hSicher, hAntwortSicher, hKosten, hSchranken,
      hEtiketten, hFluss⟩, hJoint⟩

public def resumeArrivalEntry : RegistryEntry ``ExecTree.resumeArrival (schemaExec ``ExecTree.resumeArrival) := by
  simp only [schemaExec, beq_iff_eq, Lean.Name.str.injEq, String.reduceEq, and_false,
    ite_true, ite_false, statementsExec, MeaningAussageExec, JointAussageExec]
  rcases (show execObligationsKern .resumeArrival ∧ ResumeMeaningAussage ∧
    ResumeWiederanlaufAussage ∧ ResumeJointAussage from resumeArrival_aussage) with
    ⟨hkern, hMeaning, hWieder, hJoint⟩
  rcases kernConj hkern with ⟨hParse, hInv, hEindeutig, hDruck, hElab, hReal, hAnnahme,
    hIdeal, hEinheit, hImpl, hFortschritt, hErhaltung, hSicher, hAntwortSicher,
    hAussen, hKosten, hSchranken, hEtiketten, hFluss⟩
  exact ⟨.surface ⟨hParse, hInv, hEindeutig, hDruck⟩ hElab hReal,
    ⟨hAnnahme, hAussen, ⟨hMeaning, hWieder⟩⟩, hIdeal, hEinheit, hImpl,
    ⟨hErhaltung, hFortschritt, hSicher, hAntwortSicher, hKosten, hSchranken,
      hEtiketten, hFluss⟩, hJoint⟩

public def cpuUpdateMicrocodeEntry : RegistryEntry ``ExecTree.cpuUpdateMicrocode
    (schemaExec ``ExecTree.cpuUpdateMicrocode) := by
  simp only [schemaExec, beq_iff_eq, Lean.Name.str.injEq, String.reduceEq, and_false,
    ite_true, ite_false, statementsExec, MeaningAussageExec, JointAussageExec]
  rcases (show execObligationsKern .cpuUpdateMicrocode ∧ MicrocodeMeaningAussage ∧
    MicrocodeHardwareAussage ∧ MicrocodeJointAussage from cpuUpdateMicrocode_aussage) with
    ⟨hkern, hMeaning, hHardware, hJoint⟩
  rcases kernConj hkern with ⟨hParse, hInv, hEindeutig, hDruck, hElab, hReal, hAnnahme,
    hIdeal, hEinheit, hImpl, hFortschritt, hErhaltung, hSicher, hAntwortSicher,
    hAussen, hKosten, hSchranken, hEtiketten, hFluss⟩
  exact ⟨.surface ⟨hParse, hInv, hEindeutig, hDruck⟩ hElab hReal,
    ⟨hAnnahme, hAussen, ⟨hMeaning, hHardware⟩⟩, hIdeal, hEinheit, hImpl,
    ⟨hErhaltung, hFortschritt, hSicher, hAntwortSicher, hKosten, hSchranken,
      hEtiketten, hFluss⟩, hJoint⟩

public def startCoreEntry : RegistryEntry ``ExecTree.startCore (schemaExec ``ExecTree.startCore) := by
  simp only [schemaExec, beq_iff_eq, Lean.Name.str.injEq, String.reduceEq, and_false,
    ite_true, ite_false, statementsExec, MeaningAussageExec, JointAussageExec]
  rcases (show execObligationsKern .startCore ∧ StartCoreMeaningAussage ∧
    CoreArrivalAussage ∧ StartCoreJointAussage from startCore_aussage) with
    ⟨hkern, hMeaning, hArrival, hJoint⟩
  rcases kernConj hkern with ⟨hParse, hInv, hEindeutig, hDruck, hElab, hReal, hAnnahme,
    hIdeal, hEinheit, hImpl, hFortschritt, hErhaltung, hSicher, hAntwortSicher,
    hAussen, hKosten, hSchranken, hEtiketten, hFluss⟩
  exact ⟨.surface ⟨hParse, hInv, hEindeutig, hDruck⟩ hElab hReal,
    ⟨hAnnahme, hAussen, ⟨hMeaning, hArrival⟩⟩, hIdeal, hEinheit, hImpl,
    ⟨hErhaltung, hFortschritt, hSicher, hAntwortSicher, hKosten, hSchranken,
      hEtiketten, hFluss⟩, hJoint⟩

end Gabbro.Core.Ast.LowLevel
