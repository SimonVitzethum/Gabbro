module

public import Core.Ast.LowLevel.Mem.Enter.Registry

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine Semantik Text Waechter

/-- The built-in value type supplied by an entry expression. Its constructors
    use the existing variant layout and the ordinary source match. -/
inductive VmExitTypeTree where
  | vmExit

def vmExitTypeSyntax : Text.Syntax VmExitTypeTree where
  reads := fun tokens _ => tokens = [.word vmExitName.val]
  unique := by intro _ a b _ _; cases a; cases b; rfl
  printPieces := fun _ => [vmExitName.print]
  reads_print := fun _ => rfl

def VmExitParse (text : RawText) (tree : VmExitTypeTree) : Prop :=
  Text.Parse vmExitTypeSyntax.grammar text tree

def elaborateVmExitType (_ : VmExitTypeTree) : Binding × Ty .value :=
  (vmExitDeclaration, vmExitType)

def VmExitParseAussage : Prop :=
  (∀ text tree, VmExitParse text tree ↔
    ∃ pieces, Lexed text pieces ∧ canonicalTokens pieces = [.word vmExitName.val]) ∧
  ∀ tree, VmExitParse (vmExitTypeSyntax.print tree) tree

theorem vmExitParse : VmExitParseAussage :=
  ⟨fun _ _ => vmExitTypeSyntax.parse_iff, vmExitTypeSyntax.parse_print⟩

def VmExitElaboriertAussage : Prop :=
  ∀ (tree : VmExitTypeTree),
    elaborateVmExitType tree = (vmExitDeclaration, variantValueType vmExitName.val vmExitLabels vmExitPayloads)

theorem vmExitElaboriert : VmExitElaboriertAussage := by
  intro tree
  cases tree
  rfl

def VmExitRealisiertAussage : Prop :=
  ∀ {text tree k code host vmId cpuId hw t s next c request reported saved trace}
    (slot : Nat) (frame : Rahmen),
    let E := guestProgram k code host
    VmExitParse text tree →
    E.system.kopf s c = some (.inr (.enterVm vmId cpuId)) →
    ImplSchritt E.einrichtung E.system k hw t s
      (.kontext c (.inr (.exit request reported saved)), trace) next →
    ∃ (sized : reported.WordSized) (bound : Rahmen),
      (next.lokal c).result = some (.vmExit reported) ∧
      bindVmExit slot (next.lokal c) frame = some bound ∧
      bound.temp slot =
        some ⟨(elaborateVmExitType tree).2, vmExitValue reported sized⟩

theorem vmExitRealisiert : VmExitRealisiertAussage := by
  intro text tree k code host vmId cpuId hw t s next c request reported saved trace slot frame E parsed head step
  obtain ⟨launch, resume, reason, _, same, _, sized, _, _, _, state, _⟩ := guestExitReturn head step
  subst reason
  have result : (next.lokal c).result = some (.vmExit reported) := by
    rw [state]
    simp only [Function.update_self]
  cases tree
  let value : Dynamisch := ⟨vmExitType, vmExitValue reported sized⟩
  let bound : Rahmen := { frame with temp := Function.update frame.temp slot (some value) }
  exact ⟨sized, bound, result,
    by simp only [bindVmExit, result, Option.bind_eq_bind, Option.bind_some, dif_pos sized, bound, value],
    by simp only [bound, Function.update_self, value, elaborateVmExitType]⟩

def VmExitJointAussage : Prop :=
  VmExitPatternsErfuellbarAussage ∧
    VmExitParse (vmExitTypeSyntax.print .vmExit) .vmExit ∧
    elaborateVmExitType .vmExit = (vmExitDeclaration, vmExitType)

theorem vmExit_erfuellbar : VmExitJointAussage :=
  ⟨vmExitPatterns_erfuellbar, vmExitParse.2 .vmExit, rfl⟩

def vmExitSchema (constructor : Lean.Name) : RegistrySchema constructor :=
  let base := guestEnterStatements constructor .surface
    (.surface VmExitParseAussage VmExitElaboriertAussage VmExitRealisiertAussage)
  ⟨.surface, { base with
    preservation := GuestExitReturnAussage ∧ VmExitDispatchAussage ∧ VmExitGenericMatchAussage
    jointlySatisfiable := VmExitJointAussage }⟩

def vmExitEntry : RegistryEntry ``VmExitTypeTree.vmExit (vmExitSchema ``VmExitTypeTree.vmExit) where
  realization := .surface vmExitParse vmExitElaboriert vmExitRealisiert
  acceptanceRule := guestEnterSurfaceEntry.acceptanceRule
  idealRule := guestEnterSurfaceEntry.idealRule
  unitsAndCommutation := guestEnterSurfaceEntry.unitsAndCommutation
  implementationRule := guestEnterSurfaceEntry.implementationRule
  preservation := ⟨guestExitReturn, vmExitDispatch, vmExitGenericMatch⟩
  jointlySatisfiable := vmExit_erfuellbar

end Gabbro.Core.Ast.LowLevel
