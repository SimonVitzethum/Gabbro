module

public import Core.Ast.LowLevel.Mem.Enter.CopySamples
public import Core.Ast.LowLevel.Mem.Enter.Registry

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine Text Waechter

def GuestCopyJointAussage : Prop := GuestCopySuccessErfuellbarAussage ∧ GuestCopyFaultErfuellbarAussage

theorem guestCopy_erfuellbar : GuestCopyJointAussage :=
  ⟨guestCopySuccess_erfuellbar, guestCopyFault_erfuellbar⟩

def guestCopyStatements (constructor : Lean.Name) (origin : RegistryOrigin)
    (realization : OriginStatements origin) : RegistryStatements constructor origin where
  realization := realization
  acceptanceRule := ∀ k code host copy,
    Annahme.RegelLokal (guestProgram k code host) (.inr (.copyVm copy))
  idealRule := ∀ k code host copy,
    Ideal.RegelBestimmt (guestProgramRule k.plattform.ziel (.inr (.copyVm copy))) ∧
    Ideal.RegelFortschritt (guestProgram k code host).system (.inr (.copyVm copy))
  unitsAndCommutation := ∀ k code host copy,
    let E := guestProgram k code host
    E.stotterLaenge (.inr (.copyVm copy)) = 0 ∧ E.lokalerBezug = Eq
  implementationRule := ∀ k code host copy,
    let E := guestProgram k code host
    (E.system.regel (.inr (.copyVm copy))).impl = (E.system.regel (.inr (.copyVm copy))).ideal
  preservation := GuestCopyBindAussage ∧ GuestCopySingleFetchAussage ∧
    GuestCopyComposeAussage ∧ GuestCopyFrameAussage
  jointlySatisfiable := GuestCopyJointAussage

def guestCopySurfaceSchema (constructor : Lean.Name) : RegistrySchema constructor :=
  ⟨.surface, guestCopyStatements constructor .surface
    (.surface (GuestParseAussage ∧ GuestPrintAussage) GuestCopyElaboriertAussage GuestCopyRealisiertAussage)⟩

def guestCopyCoreSchema (constructor : Lean.Name) : RegistrySchema constructor :=
  ⟨.core, guestCopyStatements constructor .core (.core GuestCopyElaboriertAussage)⟩

def guestCopySurfaceEntry :
    RegistryEntry ``GuestTree.copyVm (guestCopySurfaceSchema ``GuestTree.copyVm) where
  realization := .surface ⟨guestParse, guestPrint⟩ guestCopyElaboriert guestCopyRealisiert
  acceptanceRule := fun k code host _ => guestProgramRule_local k code host _
  idealRule := fun k code host copy =>
    ⟨guestProgramRule_bestimmt k.plattform.ziel _, copyVm_progress k code host copy⟩
  unitsAndCommutation := fun _ _ _ _ => ⟨rfl, rfl⟩
  implementationRule := fun _ _ _ _ => rfl
  preservation := ⟨guestCopyBind, guestCopySingleFetch, guestCopyCompose, guestCopyFrame⟩
  jointlySatisfiable := guestCopy_erfuellbar

def guestCopyCoreEntry : RegistryEntry ``GuestInstruction.copyVm (guestCopyCoreSchema ``GuestInstruction.copyVm) where
  realization := .core guestCopyElaboriert
  acceptanceRule := guestCopySurfaceEntry.acceptanceRule
  idealRule := guestCopySurfaceEntry.idealRule
  unitsAndCommutation := guestCopySurfaceEntry.unitsAndCommutation
  implementationRule := guestCopySurfaceEntry.implementationRule
  preservation := guestCopySurfaceEntry.preservation
  jointlySatisfiable := guestCopySurfaceEntry.jointlySatisfiable

end Gabbro.Core.Ast.LowLevel
