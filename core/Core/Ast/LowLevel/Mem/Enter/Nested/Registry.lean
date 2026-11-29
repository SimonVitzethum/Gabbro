module

public import Core.Ast.LowLevel.Mem.Enter.Nested.Reach
public import Core.Ast.LowLevel.Mem.Enter.Registry

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine Text Waechter

def nestedVcpuStatements (constructor : Lean.Name) (origin : RegistryOrigin)
    (realization : OriginStatements origin) : RegistryStatements constructor origin where
  realization := realization
  acceptanceRule := ∀ k code host op, IsNestedVcpuInstruction op →
    Annahme.RegelLokal (guestProgram k code host) (.inr op)
  idealRule := ∀ k code host op, IsNestedVcpuInstruction op →
    Ideal.RegelBestimmt (guestProgramRule k.plattform.ziel (.inr op)) ∧
    Ideal.RegelFortschritt (guestProgram k code host).system (.inr op)
  unitsAndCommutation := ∀ k code host op, IsNestedVcpuInstruction op →
    let E := guestProgram k code host
    E.stotterLaenge (.inr op) = 0 ∧ E.lokalerBezug = Eq
  implementationRule := ∀ k code host op, IsNestedVcpuInstruction op →
    let E := guestProgram k code host
    (E.system.regel (.inr op)).impl = (E.system.regel (.inr op)).ideal
  preservation := NestedVcpuCreateAussage ∧ NestedVcpuComposeAussage ∧
    NestedGuestByteAussage ∧ NestedGuestHostReturnAussage
  jointlySatisfiable := NestedVcpuJointAussage

def nestedVcpuSurfaceSchema (constructor : Lean.Name) : RegistrySchema constructor :=
  ⟨.surface, nestedVcpuStatements constructor .surface
    (.surface (GuestParseAussage ∧ GuestPrintAussage)
      (NestedVcpuCreateElaboriertAussage ∧ NestedVcpuEnterElaboriertAussage)
      (NestedVcpuCreateRealisiertAussage ∧ NestedVcpuEnterRealisiertAussage))⟩

def nestedVcpuCoreSchema (constructor : Lean.Name) : RegistrySchema constructor :=
  ⟨.core, nestedVcpuStatements constructor .core
    (.core (NestedVcpuCreateElaboriertAussage ∧ NestedVcpuEnterElaboriertAussage))⟩

def nestedVcpuSurfaceEntry :
    RegistryEntry ``GuestTree.createNestedVcpu (nestedVcpuSurfaceSchema ``GuestTree.createNestedVcpu) where
  realization := .surface ⟨guestParse, guestPrint⟩ ⟨nestedVcpuCreateElaboriert, nestedVcpuEnterElaboriert⟩
    ⟨nestedVcpuCreateRealisiert, nestedVcpuEnterRealisiert⟩
  acceptanceRule := fun k code host op _ => guestProgramRule_local k code host (.inr op)
  idealRule := by
    intro k code host op nested
    refine ⟨guestProgramRule_bestimmt k.plattform.ziel _, ?_⟩
    cases op <;> try exact nested.elim
    · exact createNestedVcpu_progress k code host _ _ _ _
    · exact nestedGuest_progress k code host _ _
  unitsAndCommutation := fun _ _ _ _ _ => ⟨rfl, rfl⟩
  implementationRule := fun _ _ _ op _ => by cases op <;> rfl
  preservation := ⟨nestedVcpuCreate, nestedVcpuCompose, nestedGuestByte, nestedGuestHostReturn⟩
  jointlySatisfiable := nestedVcpu_erfuellbar

def nestedVcpuCreateCoreEntry :
    RegistryEntry ``GuestInstruction.createNestedVcpu (nestedVcpuCoreSchema ``GuestInstruction.createNestedVcpu) where
  realization := .core ⟨nestedVcpuCreateElaboriert, nestedVcpuEnterElaboriert⟩
  acceptanceRule := nestedVcpuSurfaceEntry.acceptanceRule
  idealRule := nestedVcpuSurfaceEntry.idealRule
  unitsAndCommutation := nestedVcpuSurfaceEntry.unitsAndCommutation
  implementationRule := nestedVcpuSurfaceEntry.implementationRule
  preservation := nestedVcpuSurfaceEntry.preservation
  jointlySatisfiable := nestedVcpuSurfaceEntry.jointlySatisfiable

def nestedVcpuEnterCoreEntry :
    RegistryEntry ``GuestInstruction.enterNestedVm (nestedVcpuCoreSchema ``GuestInstruction.enterNestedVm) where
  realization := nestedVcpuCreateCoreEntry.realization
  acceptanceRule := nestedVcpuSurfaceEntry.acceptanceRule
  idealRule := nestedVcpuSurfaceEntry.idealRule
  unitsAndCommutation := nestedVcpuSurfaceEntry.unitsAndCommutation
  implementationRule := nestedVcpuSurfaceEntry.implementationRule
  preservation := nestedVcpuSurfaceEntry.preservation
  jointlySatisfiable := nestedVcpuSurfaceEntry.jointlySatisfiable

end Gabbro.Core.Ast.LowLevel
