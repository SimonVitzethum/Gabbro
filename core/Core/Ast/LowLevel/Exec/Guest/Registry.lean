module

public import Core.Ast.LowLevel.Exec.Guest.Proofs

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine Waechter

def guestRightStatements (constructor : Lean.Name) (origin : RegistryOrigin)
    (realization : OriginStatements origin) : RegistryStatements constructor origin where
  realization := realization
  acceptanceRule := GuestRightDecisionAussage
  idealRule := GuestRightFrameAussage ∧ GuestRightCopyElseAussage ∧ GuestRightNeverHaltAussage
  unitsAndCommutation := GuestRightNeverHaltAussage
  implementationRule := GuestRightElaboriertAussage
  preservation := GuestRightAussage
  jointlySatisfiable := GuestRightSatisfiableAussage

def guestRightSurfaceSchema (constructor : Lean.Name) : RegistrySchema constructor :=
  ⟨.surface, guestRightStatements constructor .surface
    (.surface GuestRightParseAussage GuestRightElaboriertAussage GuestRightAussage)⟩

public def guestRightSurfaceEntryAt (constructor : Lean.Name) :
    RegistryEntry constructor (guestRightSurfaceSchema constructor) where
  realization := .surface guestRightParse guestRightElaboriert guestRight_aussage
  acceptanceRule := guestRightDecision
  idealRule := ⟨guestRightFrame, guestRightCopyElse, guestRightNeverHalt⟩
  unitsAndCommutation := guestRightNeverHalt
  implementationRule := guestRightElaboriert
  preservation := guestRight_aussage
  jointlySatisfiable := guestRightSatisfiable

public def enterGuestEntry :
    RegistryEntry ``GuestRightTree.enterGuest (guestRightSurfaceSchema ``GuestRightTree.enterGuest) :=
  guestRightSurfaceEntryAt ``GuestRightTree.enterGuest

public def entrySyscallEntry :
    RegistryEntry ``GuestRightTree.entrySyscall (guestRightSurfaceSchema ``GuestRightTree.entrySyscall) :=
  guestRightSurfaceEntryAt ``GuestRightTree.entrySyscall

public def copyFromGuestEntry :
    RegistryEntry ``GuestRightTree.copyFromGuest (guestRightSurfaceSchema ``GuestRightTree.copyFromGuest) :=
  guestRightSurfaceEntryAt ``GuestRightTree.copyFromGuest

public def copyToGuestEntry :
    RegistryEntry ``GuestRightTree.copyToGuest (guestRightSurfaceSchema ``GuestRightTree.copyToGuest) :=
  guestRightSurfaceEntryAt ``GuestRightTree.copyToGuest

public def grantPortsEntry :
    RegistryEntry ``GuestRightTree.grantPorts (guestRightSurfaceSchema ``GuestRightTree.grantPorts) :=
  guestRightSurfaceEntryAt ``GuestRightTree.grantPorts

public def grantDeviceEntry :
    RegistryEntry ``GuestRightTree.grantDevice (guestRightSurfaceSchema ``GuestRightTree.grantDevice) :=
  guestRightSurfaceEntryAt ``GuestRightTree.grantDevice

public def grantCyclesEntry :
    RegistryEntry ``GuestRightTree.grantCycles (guestRightSurfaceSchema ``GuestRightTree.grantCycles) :=
  guestRightSurfaceEntryAt ``GuestRightTree.grantCycles

public def grantRegisterEntry :
    RegistryEntry ``GuestRightTree.grantRegister (guestRightSurfaceSchema ``GuestRightTree.grantRegister) :=
  guestRightSurfaceEntryAt ``GuestRightTree.grantRegister

end Gabbro.Core.Ast.LowLevel
