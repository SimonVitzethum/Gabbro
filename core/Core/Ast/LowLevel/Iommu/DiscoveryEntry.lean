module

public import Core.Ast.LowLevel.Iommu.DiscoveryReach

public section

namespace Gabbro.Core.Ast.LowLevel

open Waechter

theorem ioGroupOf_aussage : IoGroupOfAussage :=
  ⟨memObligationsKern_alle _, ioGroupOfMeaning, ioGroupAuthority, ioGroupContinuation,
    ioGroupLoader, ioGroupOfOrigin, ioGroupOf_erfuellbar⟩

private def ioGroupOfSurfaceProof : RegistryEntry ``MemTree.ioGroupOf
    ⟨.surface, statementsMem ``MemTree.ioGroupOf .ioGroupOf⟩ where
  realization := .surface
    ⟨memParseKern _, memInversionKern _, memEindeutigKern _, memDruckKern _⟩ (memElaboriertKern _)
    (memRealisiertKern _)
  acceptanceRule := ⟨memAnnahmeKern _, memAussenLokalKern _, ioGroupOfMeaning, ioGroupAuthority,
    ioGroupContinuation⟩
  idealRule := memIdealKern _
  unitsAndCommutation := memEinheitKern _
  implementationRule := memImplKern _
  preservation := ⟨memErhaltungKern _, memFortschrittKern _, memRegelSicherKern _,
    memRegelAntwortSicherKern _, memKostenKern _, memSchranken, memEtiketten, memFluss⟩
  jointlySatisfiable := ioGroupOf_erfuellbar

def ioGroupOfEntry : RegistryEntry ``MemTree.ioGroupOf (schemaMem ``MemTree.ioGroupOf) := by
  simp only [schemaMem, beq_iff_eq, Lean.Name.str.injEq, String.reduceEq, and_false, ite_true, ite_false]
  exact ioGroupOfSurfaceProof

def ioGroupOfCoreSchema : RegistrySchema ``MemInstruction.ioGroupOf :=
  let surface := statementsMem ``MemTree.ioGroupOf .ioGroupOf
  ⟨.core, {
    realization := .core IoGroupOfOriginAussage
    acceptanceRule := surface.acceptanceRule
    idealRule := surface.idealRule
    unitsAndCommutation := surface.unitsAndCommutation
    implementationRule := surface.implementationRule
    preservation := surface.preservation
    jointlySatisfiable := surface.jointlySatisfiable }⟩

@[expose] def IoGroupOfCoreAussage : Prop :=
  IoGroupOfAussage ∧ Nonempty (RegistryEntry ``MemInstruction.ioGroupOf ioGroupOfCoreSchema)

def ioGroupOfCoreEntry : RegistryEntry ``MemInstruction.ioGroupOf ioGroupOfCoreSchema where
  realization := .core ioGroupOfOrigin
  acceptanceRule := ioGroupOfSurfaceProof.acceptanceRule
  idealRule := ioGroupOfSurfaceProof.idealRule
  unitsAndCommutation := ioGroupOfSurfaceProof.unitsAndCommutation
  implementationRule := ioGroupOfSurfaceProof.implementationRule
  preservation := ioGroupOfSurfaceProof.preservation
  jointlySatisfiable := ioGroupOfSurfaceProof.jointlySatisfiable

theorem ioGroupOfCorePacket : RegistryPacketProof ``MemInstruction.ioGroupOf IoGroupOfCoreAussage :=
  ⟨⟨ioGroupOf_aussage, ⟨ioGroupOfCoreEntry⟩⟩⟩

end Gabbro.Core.Ast.LowLevel
