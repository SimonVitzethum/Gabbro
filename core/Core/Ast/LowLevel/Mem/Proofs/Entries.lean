module

public import Core.Ast.LowLevel.Mem.Registry
public import Core.Ast.LowLevel.Mem.Proofs.Kern
public import Core.Ast.LowLevel.Mem.Proofs.SplitAt
public import Core.Ast.LowLevel.Mem.Proofs.RegionAt
public import Core.Ast.LowLevel.Mem.Proofs.SplitPages.SplitPagesSatisfiability
public import Core.Ast.LowLevel.Mem.Proofs.Merge.Merge
public import Core.Ast.LowLevel.Mem.Proofs.NewSpace
public import Core.Ast.LowLevel.Mem.Proofs.Map.Map
public import Core.Ast.LowLevel.Mem.Proofs.Map.DeviceReachable
public import Core.Ast.LowLevel.Mem.Proofs.Protect.Protect
public import Core.Ast.LowLevel.Mem.Proofs.Unmap.UnmapSat
public import Core.Ast.LowLevel.Mem.Proofs.Unmap.UnmapIo
public import Core.Ast.LowLevel.Mem.Proofs.Flush.Flush
public import Core.Ast.LowLevel.Mem.Proofs.Flush.FlushIo
public import Core.Ast.LowLevel.Mem.Proofs.Flush.FlushNarrowJoint
public import Core.Ast.LowLevel.Mem.Proofs.Flush.FlushNarrowWide
public import Core.Ast.LowLevel.Mem.Proofs.Activate.Activate
public import Core.Ast.LowLevel.Mem.Proofs.VirtNewReach
public import Core.Ast.LowLevel.Mem.Proofs.VirtVcpu

namespace Gabbro.Core.Ast.LowLevel

open Waechter

private theorem kernConj {form : MemForm} (kern : memObligationsKern form) :
    MemParseAussage form ∧ MemInversionAussage form ∧ MemEindeutigAussage form ∧
    MemDruckAussage form ∧ MemElaboriertAussage form ∧ MemRealisiertAussage form ∧
    MemAnnahmeAussage form ∧ MemIdealAussage form ∧ MemEinheitAussage form ∧
    MemImplAussage form ∧ MemFortschrittAussage form ∧ MemErhaltungAussage form ∧
    MemRegelSicherAussage form ∧ MemRegelAntwortSicherAussage form ∧
    MemAussenLokalAussage form ∧ MemKostenAussage form ∧
    MemSchrankenAussage ∧ MemEtikettenAussage ∧ MemFlussAussage := kern

public def regionAtEntry : RegistryEntry ``MemTree.regionAt (schemaMem ``MemTree.regionAt) := by
  simp only [schemaMem, beq_iff_eq, Lean.Name.str.injEq, String.reduceEq, and_false,
    ite_true, ite_false, statementsMem, MeaningAussageMem, JointAussageMem]
  have hAll : memObligationsKern .regionAt ∧ RegionAtMeaningAussage ∧ SetValueMeaningAussage ∧
      RegionAtErfuellbarAussage ∧ RegionAtElseAussage ∧ RegionAtMissingValueElseAussage := regionAt_aussage
  obtain ⟨hkern, hMeaning, _, hJoint, _, _⟩ := hAll
  rcases kernConj hkern with ⟨hParse, hInv, hEindeutig, hDruck, hElab, hReal, hAnnahme,
    hIdeal, hEinheit, hImpl, hFortschritt, hErhaltung, hSicher, hAntwortSicher,
    hAussen, hKosten, hSchranken, hEtiketten, hFluss⟩
  exact ⟨.surface ⟨hParse, hInv, hEindeutig, hDruck⟩ hElab hReal,
    ⟨hAnnahme, hAussen, hMeaning⟩, hIdeal, hEinheit, hImpl,
    ⟨hErhaltung, hFortschritt, hSicher, hAntwortSicher, hKosten, hSchranken,
      hEtiketten, hFluss⟩, hJoint⟩

public def splitAtEntry : RegistryEntry ``MemTree.splitAt (schemaMem ``MemTree.splitAt) := by
  simp only [schemaMem, beq_iff_eq, Lean.Name.str.injEq, String.reduceEq, and_false,
    ite_true, ite_false, statementsMem, MeaningAussageMem, JointAussageMem]
  rcases (show memObligationsKern .splitAt ∧ SplitAtMeaningAussage ∧
    MemErfuellbarAussage .splitAt from splitAt_aussage) with ⟨hkern, hMeaning, hJoint⟩
  rcases kernConj hkern with ⟨hParse, hInv, hEindeutig, hDruck, hElab, hReal, hAnnahme,
    hIdeal, hEinheit, hImpl, hFortschritt, hErhaltung, hSicher, hAntwortSicher,
    hAussen, hKosten, hSchranken, hEtiketten, hFluss⟩
  exact ⟨.surface ⟨hParse, hInv, hEindeutig, hDruck⟩ hElab hReal,
    ⟨hAnnahme, hAussen, hMeaning⟩, hIdeal, hEinheit, hImpl,
    ⟨hErhaltung, hFortschritt, hSicher, hAntwortSicher, hKosten, hSchranken,
      hEtiketten, hFluss⟩, hJoint⟩

public def splitPagesEntry : RegistryEntry ``MemTree.splitPages (schemaMem ``MemTree.splitPages) := by
  simp only [schemaMem, beq_iff_eq, Lean.Name.str.injEq, String.reduceEq, and_false,
    ite_true, ite_false, statementsMem, MeaningAussageMem, JointAussageMem]
  rcases (show memObligationsKern .splitPages ∧ SplitPagesMeaningAussage ∧
    MemErfuellbarAussage .splitPages from splitPages_aussage) with ⟨hkern, hMeaning, hJoint⟩
  rcases kernConj hkern with ⟨hParse, hInv, hEindeutig, hDruck, hElab, hReal, hAnnahme,
    hIdeal, hEinheit, hImpl, hFortschritt, hErhaltung, hSicher, hAntwortSicher,
    hAussen, hKosten, hSchranken, hEtiketten, hFluss⟩
  exact ⟨.surface ⟨hParse, hInv, hEindeutig, hDruck⟩ hElab hReal,
    ⟨hAnnahme, hAussen, hMeaning⟩, hIdeal, hEinheit, hImpl,
    ⟨hErhaltung, hFortschritt, hSicher, hAntwortSicher, hKosten, hSchranken,
      hEtiketten, hFluss⟩, hJoint⟩

public def mergeEntry : RegistryEntry ``MemTree.merge (schemaMem ``MemTree.merge) := by
  simp only [schemaMem, beq_iff_eq, Lean.Name.str.injEq, String.reduceEq, and_false,
    ite_true, ite_false, statementsMem, MeaningAussageMem, JointAussageMem]
  rcases (show memObligationsKern .merge ∧ MergeMeaningAussage ∧
    MemErfuellbarAussage .merge from merge_aussage) with ⟨hkern, hMeaning, hJoint⟩
  rcases kernConj hkern with ⟨hParse, hInv, hEindeutig, hDruck, hElab, hReal, hAnnahme,
    hIdeal, hEinheit, hImpl, hFortschritt, hErhaltung, hSicher, hAntwortSicher,
    hAussen, hKosten, hSchranken, hEtiketten, hFluss⟩
  exact ⟨.surface ⟨hParse, hInv, hEindeutig, hDruck⟩ hElab hReal,
    ⟨hAnnahme, hAussen, hMeaning⟩, hIdeal, hEinheit, hImpl,
    ⟨hErhaltung, hFortschritt, hSicher, hAntwortSicher, hKosten, hSchranken,
      hEtiketten, hFluss⟩, hJoint⟩

public def newSpaceEntry : RegistryEntry ``MemTree.newSpace (schemaMem ``MemTree.newSpace) := by
  simp only [schemaMem, beq_iff_eq, Lean.Name.str.injEq, String.reduceEq, and_false,
    ite_true, ite_false, statementsMem, MeaningAussageMem, JointAussageMem]
  rcases (show memObligationsKern .newSpace ∧ NewSpaceMeaningAussage ∧
    MemErfuellbarAussage .newSpace from newSpace_aussage) with ⟨hkern, hMeaning, hJoint⟩
  rcases kernConj hkern with ⟨hParse, hInv, hEindeutig, hDruck, hElab, hReal, hAnnahme,
    hIdeal, hEinheit, hImpl, hFortschritt, hErhaltung, hSicher, hAntwortSicher,
    hAussen, hKosten, hSchranken, hEtiketten, hFluss⟩
  exact ⟨.surface ⟨hParse, hInv, hEindeutig, hDruck⟩ hElab hReal,
    ⟨hAnnahme, hAussen, hMeaning⟩, hIdeal, hEinheit, hImpl,
    ⟨hErhaltung, hFortschritt, hSicher, hAntwortSicher, hKosten, hSchranken,
      hEtiketten, hFluss⟩, hJoint⟩

private def newGuestSpaceSurfaceProof : RegistryEntry ``MemTree.newGuestSpace
    ⟨.surface, statementsMem ``MemTree.newGuestSpace .newGuestSpace⟩ := by
  obtain ⟨kern, meaning, isolation, joint, reachable⟩ := newGuestSpace_aussage
  obtain ⟨parse, inversion, unique, print, elaborated, realized, admitted, ideal, units,
    implementation, progress, preservation, safe, answers, outside, cost, bounds, labels, flow⟩ := kernConj kern
  exact ⟨.surface ⟨parse, inversion, unique, print⟩ elaborated realized,
    ⟨admitted, outside, meaning, isolation⟩, ideal, units, implementation,
    ⟨preservation, progress, safe, answers, cost, bounds, labels, flow⟩, ⟨joint, reachable⟩⟩

public def newGuestSpaceEntry : RegistryEntry ``MemTree.newGuestSpace (schemaMem ``MemTree.newGuestSpace) := by
  simp only [schemaMem, beq_iff_eq, Lean.Name.str.injEq, String.reduceEq, and_false, ite_true, ite_false]
  exact newGuestSpaceSurfaceProof

public def newGuestSpaceCoreEntry :
    RegistryEntry ``MemInstruction.newGuestSpace newGuestSpaceCoreSchema where
  realization := .core newGuestSpaceOrigin
  acceptanceRule := newGuestSpaceSurfaceProof.acceptanceRule
  idealRule := newGuestSpaceSurfaceProof.idealRule
  unitsAndCommutation := newGuestSpaceSurfaceProof.unitsAndCommutation
  implementationRule := newGuestSpaceSurfaceProof.implementationRule
  preservation := newGuestSpaceSurfaceProof.preservation
  jointlySatisfiable := newGuestSpaceSurfaceProof.jointlySatisfiable

public theorem newGuestSpaceCorePacket :
    RegistryPacketProof ``MemInstruction.newGuestSpace NewGuestSpaceCoreAussage :=
  ⟨⟨newGuestSpace_aussage, ⟨newGuestSpaceCoreEntry⟩⟩⟩

private def vmNewSurfaceProof : RegistryEntry ``MemTree.vmNew
    ⟨.surface, statementsMem ``MemTree.vmNew .vmNew⟩ := by
  obtain ⟨parse, inversion, unique, print, elaborated, realized, admitted, ideal, units,
    implementation, progress, preservation, safe, answers, outside, cost, bounds, labels, flow⟩ :=
    kernConj (memObligationsKern_alle .vmNew)
  exact ⟨.surface ⟨parse, inversion, unique, print⟩ elaborated realized,
    ⟨admitted, outside, vmNewMeaning, vmNewRun⟩, ideal, units, implementation,
    ⟨preservation, progress, safe, answers, cost, bounds, labels, flow⟩, vmNew_erfuellbar⟩

public def vmNewEntry : RegistryEntry ``MemTree.vmNew (schemaMem ``MemTree.vmNew) := by
  simp only [schemaMem, beq_iff_eq, Lean.Name.str.injEq, String.reduceEq, and_false, ite_true, ite_false]
  exact vmNewSurfaceProof

public def vmNewCoreEntry : RegistryEntry ``MemInstruction.vmNew vmNewCoreSchema where
  realization := .core vmNewOrigin
  acceptanceRule := vmNewSurfaceProof.acceptanceRule
  idealRule := vmNewSurfaceProof.idealRule
  unitsAndCommutation := vmNewSurfaceProof.unitsAndCommutation
  implementationRule := vmNewSurfaceProof.implementationRule
  preservation := vmNewSurfaceProof.preservation
  jointlySatisfiable := vmNewSurfaceProof.jointlySatisfiable

public theorem vmNewCorePacket : RegistryPacketProof ``MemInstruction.vmNew VmNewCoreAussage :=
  ⟨⟨vmNewCoreEntry⟩⟩

private def vmVcpuSurfaceProof : RegistryEntry ``MemTree.vmVcpu
    ⟨.surface, statementsMem ``MemTree.vmVcpu .vmVcpu⟩ := by
  obtain ⟨parse, inversion, unique, print, elaborated, realized, admitted, ideal, units,
    implementation, progress, preservation, safe, answers, outside, cost, bounds, labels, flow⟩ :=
    kernConj (memObligationsKern_alle .vmVcpu)
  exact ⟨.surface ⟨parse, inversion, unique, print⟩ elaborated realized,
    ⟨admitted, outside, vmVcpuMeaning⟩, ideal, units, implementation,
    ⟨preservation, progress, safe, answers, cost, bounds, labels, flow⟩, vmVcpu_erfuellbar⟩

public def vmVcpuEntry : RegistryEntry ``MemTree.vmVcpu (schemaMem ``MemTree.vmVcpu) := by
  simp only [schemaMem, beq_iff_eq, Lean.Name.str.injEq, String.reduceEq, and_false, ite_true, ite_false]
  exact vmVcpuSurfaceProof

public def vmVcpuCoreEntry : RegistryEntry ``MemInstruction.vmVcpu vmVcpuCoreSchema where
  realization := .core vmVcpuOrigin
  acceptanceRule := vmVcpuSurfaceProof.acceptanceRule
  idealRule := vmVcpuSurfaceProof.idealRule
  unitsAndCommutation := vmVcpuSurfaceProof.unitsAndCommutation
  implementationRule := vmVcpuSurfaceProof.implementationRule
  preservation := vmVcpuSurfaceProof.preservation
  jointlySatisfiable := vmVcpuSurfaceProof.jointlySatisfiable

public theorem vmVcpuCorePacket : RegistryPacketProof ``MemInstruction.vmVcpu VmVcpuCoreAussage :=
  ⟨⟨vmVcpuCoreEntry⟩⟩

public def mapEntry : RegistryEntry ``MemTree.mapSpace (schemaMem ``MemTree.mapSpace) := by
  simp only [schemaMem, beq_iff_eq, Lean.Name.str.injEq, String.reduceEq, and_false,
    ite_true, ite_false, statementsMem, MeaningAussageMem, JointAussageMem]
  rcases (show memObligationsKern .mapSpace ∧ MapMeaningAussage ∧
    MapJointAussage from map_aussage) with ⟨hkern, hMeaning, hJoint⟩
  rcases kernConj hkern with ⟨hParse, hInv, hEindeutig, hDruck, hElab, hReal, hAnnahme,
    hIdeal, hEinheit, hImpl, hFortschritt, hErhaltung, hSicher, hAntwortSicher,
    hAussen, hKosten, hSchranken, hEtiketten, hFluss⟩
  exact ⟨.surface ⟨hParse, hInv, hEindeutig, hDruck⟩ hElab hReal,
    ⟨hAnnahme, hAussen, hMeaning, mapKind_aussage.1, mapDevice_origin, mapDevice_meaning, mapDevice_run⟩,
    hIdeal, hEinheit, hImpl,
    ⟨hErhaltung, hFortschritt, hSicher, hAntwortSicher, hKosten, hSchranken,
      hEtiketten, hFluss⟩, ⟨hJoint, mapKind_aussage.2, mapDevice_erfuellbar⟩⟩

public def mapDeviceCoreEntry :
    RegistryEntry ``MemInstruction.mapDevice mapDeviceCoreSchema where
  realization := .core mapDevice_origin
  acceptanceRule := ⟨memAnnahmeKern .mapSpace, mapDevice_meaning⟩
  idealRule := memIdealKern .mapSpace
  unitsAndCommutation := memEinheitKern .mapSpace
  implementationRule := memImplKern .mapSpace
  preservation := ⟨memErhaltungKern .mapSpace, memRegelSicherKern .mapSpace, mapDevice_run,
    fun k sp virt endpoint rights => (memAnswersForInstruction k (.mapDevice sp virt endpoint rights)).1⟩
  jointlySatisfiable := mapDevice_erfuellbar

public theorem mapDeviceCorePacket :
    RegistryPacketProof ``MemInstruction.mapDevice MapDeviceCoreAussage :=
  ⟨⟨mapDevice_aussage, ⟨mapDeviceCoreEntry⟩⟩⟩

public def protectEntry : RegistryEntry ``MemTree.protectSpace (schemaMem ``MemTree.protectSpace) := by
  simp only [schemaMem, beq_iff_eq, Lean.Name.str.injEq, String.reduceEq, and_false,
    ite_true, ite_false, statementsMem, MeaningAussageMem, JointAussageMem]
  rcases (show memObligationsKern .protectSpace ∧ ProtectMeaningAussage ∧
    ProtectJointAussage from protect_aussage) with ⟨hkern, hMeaning, hJoint⟩
  rcases kernConj hkern with ⟨hParse, hInv, hEindeutig, hDruck, hElab, hReal, hAnnahme,
    hIdeal, hEinheit, hImpl, hFortschritt, hErhaltung, hSicher, hAntwortSicher,
    hAussen, hKosten, hSchranken, hEtiketten, hFluss⟩
  exact ⟨.surface ⟨hParse, hInv, hEindeutig, hDruck⟩ hElab hReal,
    ⟨hAnnahme, hAussen, hMeaning⟩, hIdeal, hEinheit, hImpl,
    ⟨hErhaltung, hFortschritt, hSicher, hAntwortSicher, hKosten, hSchranken,
      hEtiketten, hFluss⟩, hJoint⟩

public def unmapEntry : RegistryEntry ``MemTree.unmapSpace (schemaMem ``MemTree.unmapSpace) := by
  simp only [schemaMem, beq_iff_eq, Lean.Name.str.injEq, String.reduceEq, and_false,
    ite_true, ite_false, statementsMem, MeaningAussageMem, JointAussageMem]
  rcases (show memObligationsKern .unmapSpace ∧ UnmapMeaningAussage ∧
    UnmapJointAussage from unmap_aussage) with ⟨hkern, hMeaning, hJoint⟩
  rcases kernConj hkern with ⟨hParse, hInv, hEindeutig, hDruck, hElab, hReal, hAnnahme,
    hIdeal, hEinheit, hImpl, hFortschritt, hErhaltung, hSicher, hAntwortSicher,
    hAussen, hKosten, hSchranken, hEtiketten, hFluss⟩
  exact ⟨.surface ⟨hParse, hInv, hEindeutig, hDruck⟩ hElab hReal,
    ⟨hAnnahme, hAussen, hMeaning⟩, hIdeal, hEinheit, hImpl,
    ⟨hErhaltung, hFortschritt, hSicher, hAntwortSicher, hKosten, hSchranken,
      hEtiketten, hFluss⟩, hJoint⟩

public def flushEntry : RegistryEntry ``MemTree.flushSpace (schemaMem ``MemTree.flushSpace) := by
  simp only [schemaMem, beq_iff_eq, Lean.Name.str.injEq, String.reduceEq, and_false,
    ite_true, ite_false, statementsMem, MeaningAussageMem, JointAussageMem]
  rcases (show memObligationsKern .flushSpace ∧ FlushMeaningAussage ∧
    FlushJointAussage from flush_aussage) with ⟨hkern, hMeaning, hJoint⟩
  rcases kernConj hkern with ⟨hParse, hInv, hEindeutig, hDruck, hElab, hReal, hAnnahme,
    hIdeal, hEinheit, hImpl, hFortschritt, hErhaltung, hSicher, hAntwortSicher,
    hAussen, hKosten, hSchranken, hEtiketten, hFluss⟩
  exact ⟨.surface ⟨hParse, hInv, hEindeutig, hDruck⟩ hElab hReal,
    ⟨hAnnahme, hAussen, hMeaning⟩, hIdeal, hEinheit, hImpl,
    ⟨hErhaltung, hFortschritt, hSicher, hAntwortSicher, hKosten, hSchranken,
      hEtiketten, hFluss⟩, ⟨hJoint, flushNarrowJoint, flushNarrowWideJoint⟩⟩

public def unmapIoSpaceEntry : RegistryEntry ``MemTree.unmapIoSpace (schemaMem ``MemTree.unmapIoSpace) := by
  simp only [schemaMem, beq_iff_eq, Lean.Name.str.injEq, String.reduceEq, and_false,
    ite_true, ite_false, statementsMem, MeaningAussageMem, JointAussageMem]
  rcases (show memObligationsKern .unmapIoSpace ∧ UnmapIoSpaceMeaningAussage ∧
    UnmapIoSpaceJointAussage from unmapIoSpace_aussage) with ⟨hkern, hMeaning, hJoint⟩
  rcases kernConj hkern with ⟨hParse, hInv, hEindeutig, hDruck, hElab, hReal, hAnnahme,
    hIdeal, hEinheit, hImpl, hFortschritt, hErhaltung, hSicher, hAntwortSicher,
    hAussen, hKosten, hSchranken, hEtiketten, hFluss⟩
  exact ⟨.surface ⟨hParse, hInv, hEindeutig, hDruck⟩ hElab hReal,
    ⟨hAnnahme, hAussen, hMeaning⟩, hIdeal, hEinheit, hImpl,
    ⟨hErhaltung, hFortschritt, hSicher, hAntwortSicher, hKosten, hSchranken,
      hEtiketten, hFluss⟩, hJoint⟩

public def flushIoSpaceEntry : RegistryEntry ``MemTree.flushIoSpace (schemaMem ``MemTree.flushIoSpace) := by
  simp only [schemaMem, beq_iff_eq, Lean.Name.str.injEq, String.reduceEq, and_false,
    ite_true, ite_false, statementsMem, MeaningAussageMem, JointAussageMem]
  rcases (show memObligationsKern .flushIoSpace ∧ FlushIoSpaceMeaningAussage ∧
    FlushIoSpaceJointAussage from flushIoSpace_aussage) with ⟨hkern, hMeaning, hJoint⟩
  rcases kernConj hkern with ⟨hParse, hInv, hEindeutig, hDruck, hElab, hReal, hAnnahme,
    hIdeal, hEinheit, hImpl, hFortschritt, hErhaltung, hSicher, hAntwortSicher,
    hAussen, hKosten, hSchranken, hEtiketten, hFluss⟩
  exact ⟨.surface ⟨hParse, hInv, hEindeutig, hDruck⟩ hElab hReal,
    ⟨hAnnahme, hAussen, hMeaning⟩, hIdeal, hEinheit, hImpl,
    ⟨hErhaltung, hFortschritt, hSicher, hAntwortSicher, hKosten, hSchranken,
      hEtiketten, hFluss⟩, hJoint⟩

public def activateEntry : RegistryEntry ``MemTree.activateSpace (schemaMem ``MemTree.activateSpace) := by
  simp only [schemaMem, beq_iff_eq, Lean.Name.str.injEq, String.reduceEq, and_false,
    ite_true, ite_false, statementsMem, MeaningAussageMem, JointAussageMem]
  rcases (show memObligationsKern .activateSpace ∧ ActivateMeaningAussage ∧
    ActivateJointAussage from activate_aussage) with ⟨hkern, hMeaning, hJoint⟩
  rcases kernConj hkern with ⟨hParse, hInv, hEindeutig, hDruck, hElab, hReal, hAnnahme,
    hIdeal, hEinheit, hImpl, hFortschritt, hErhaltung, hSicher, hAntwortSicher,
    hAussen, hKosten, hSchranken, hEtiketten, hFluss⟩
  exact ⟨.surface ⟨hParse, hInv, hEindeutig, hDruck⟩ hElab hReal,
    ⟨hAnnahme, hAussen, hMeaning⟩, hIdeal, hEinheit, hImpl,
    ⟨hErhaltung, hFortschritt, hSicher, hAntwortSicher, hKosten, hSchranken,
      hEtiketten, hFluss⟩, hJoint⟩

end Gabbro.Core.Ast.LowLevel
