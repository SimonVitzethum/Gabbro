module

public import Core.Ast.LowLevel.Iommu.DiscoveryReach

public section

namespace Gabbro.Core.Ast.LowLevel

open Waechter

theorem attachIoGroup_aussage : AttachIoGroupAussage :=
  ⟨memObligationsKern_alle _, attachIoGroupMeaning, attachIoGroupRouting, attachIoGroupOrigin,
    attachIoGroup_erfuellbar⟩

private def attachIoGroupSurfaceProof : RegistryEntry ``MemTree.attachIoGroup
    ⟨.surface, statementsMem ``MemTree.attachIoGroup .attachIoGroup⟩ where
  realization := .surface
    ⟨memParseKern _, memInversionKern _, memEindeutigKern _, memDruckKern _⟩ (memElaboriertKern _)
    (memRealisiertKern _)
  acceptanceRule := ⟨memAnnahmeKern _, memAussenLokalKern _, attachIoGroupMeaning, attachIoGroupRouting⟩
  idealRule := memIdealKern _
  unitsAndCommutation := memEinheitKern _
  implementationRule := memImplKern _
  preservation := ⟨memErhaltungKern _, memFortschrittKern _, memRegelSicherKern _,
    memRegelAntwortSicherKern _, memKostenKern _, memSchranken, memEtiketten, memFluss⟩
  jointlySatisfiable := attachIoGroup_erfuellbar

def attachIoGroupEntry : RegistryEntry ``MemTree.attachIoGroup (schemaMem ``MemTree.attachIoGroup) := by
  simp only [schemaMem, beq_iff_eq, Lean.Name.str.injEq, String.reduceEq, and_false, ite_true, ite_false]
  exact attachIoGroupSurfaceProof

def attachIoGroupCoreSchema : RegistrySchema ``MemInstruction.attachIoGroup :=
  let surface := statementsMem ``MemTree.attachIoGroup .attachIoGroup
  ⟨.core, {
    realization := .core AttachIoGroupOriginAussage
    acceptanceRule := surface.acceptanceRule
    idealRule := surface.idealRule
    unitsAndCommutation := surface.unitsAndCommutation
    implementationRule := surface.implementationRule
    preservation := surface.preservation
    jointlySatisfiable := surface.jointlySatisfiable }⟩

@[expose] def AttachIoGroupCoreAussage : Prop :=
  AttachIoGroupAussage ∧ Nonempty (RegistryEntry ``MemInstruction.attachIoGroup attachIoGroupCoreSchema)

def attachIoGroupCoreEntry : RegistryEntry ``MemInstruction.attachIoGroup attachIoGroupCoreSchema where
  realization := .core attachIoGroupOrigin
  acceptanceRule := attachIoGroupSurfaceProof.acceptanceRule
  idealRule := attachIoGroupSurfaceProof.idealRule
  unitsAndCommutation := attachIoGroupSurfaceProof.unitsAndCommutation
  implementationRule := attachIoGroupSurfaceProof.implementationRule
  preservation := attachIoGroupSurfaceProof.preservation
  jointlySatisfiable := attachIoGroupSurfaceProof.jointlySatisfiable

theorem attachIoGroupCorePacket :
    RegistryPacketProof ``MemInstruction.attachIoGroup AttachIoGroupCoreAussage :=
  ⟨⟨attachIoGroup_aussage, ⟨attachIoGroupCoreEntry⟩⟩⟩

end Gabbro.Core.Ast.LowLevel
