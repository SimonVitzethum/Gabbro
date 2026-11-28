module

public import Core.Ast.LowLevel.Iommu.DiscoveryReach

public section

namespace Gabbro.Core.Ast.LowLevel

open Waechter

theorem dmaFaultEntry_aussage : DmaFaultEntryAussage :=
  ⟨memObligationsKern_alle _, dmaFaultEntryMeaning, dmaFaultEntryDelivery, dmaFaultEntryOrigin,
    dmaFaultEntry_erfuellbar⟩

private def dmaFaultEntrySurfaceProof : RegistryEntry ``MemTree.dmaFaultEntry
    ⟨.surface, statementsMem ``MemTree.dmaFaultEntry .dmaFaultEntry⟩ where
  realization := .surface
    ⟨memParseKern _, memInversionKern _, memEindeutigKern _, memDruckKern _⟩ (memElaboriertKern _)
    (memRealisiertKern _)
  acceptanceRule := ⟨memAnnahmeKern _, memAussenLokalKern _, dmaFaultEntryMeaning, dmaFaultEntryDelivery⟩
  idealRule := memIdealKern _
  unitsAndCommutation := memEinheitKern _
  implementationRule := memImplKern _
  preservation := ⟨memErhaltungKern _, memFortschrittKern _, memRegelSicherKern _,
    memRegelAntwortSicherKern _, memKostenKern _, memSchranken, memEtiketten, memFluss⟩
  jointlySatisfiable := dmaFaultEntry_erfuellbar

def dmaFaultEntryEntry : RegistryEntry ``MemTree.dmaFaultEntry (schemaMem ``MemTree.dmaFaultEntry) := by
  simp only [schemaMem, beq_iff_eq, Lean.Name.str.injEq, String.reduceEq, and_false, ite_true, ite_false]
  exact dmaFaultEntrySurfaceProof

def dmaFaultEntryCoreSchema : RegistrySchema ``MemInstruction.declareDmaFaultEntry :=
  let surface := statementsMem ``MemTree.dmaFaultEntry .dmaFaultEntry
  ⟨.core, {
    realization := .core DmaFaultEntryOriginAussage
    acceptanceRule := surface.acceptanceRule
    idealRule := surface.idealRule
    unitsAndCommutation := surface.unitsAndCommutation
    implementationRule := surface.implementationRule
    preservation := surface.preservation
    jointlySatisfiable := surface.jointlySatisfiable }⟩

@[expose] def DmaFaultEntryCoreAussage : Prop :=
  DmaFaultEntryAussage ∧ Nonempty (RegistryEntry ``MemInstruction.declareDmaFaultEntry dmaFaultEntryCoreSchema)

def dmaFaultEntryCoreEntry : RegistryEntry ``MemInstruction.declareDmaFaultEntry dmaFaultEntryCoreSchema where
  realization := .core dmaFaultEntryOrigin
  acceptanceRule := dmaFaultEntrySurfaceProof.acceptanceRule
  idealRule := dmaFaultEntrySurfaceProof.idealRule
  unitsAndCommutation := dmaFaultEntrySurfaceProof.unitsAndCommutation
  implementationRule := dmaFaultEntrySurfaceProof.implementationRule
  preservation := dmaFaultEntrySurfaceProof.preservation
  jointlySatisfiable := dmaFaultEntrySurfaceProof.jointlySatisfiable

theorem dmaFaultEntryCorePacket :
    RegistryPacketProof ``MemInstruction.declareDmaFaultEntry DmaFaultEntryCoreAussage :=
  ⟨⟨dmaFaultEntry_aussage, ⟨dmaFaultEntryCoreEntry⟩⟩⟩

end Gabbro.Core.Ast.LowLevel
