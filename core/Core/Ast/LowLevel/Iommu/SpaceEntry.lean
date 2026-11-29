module

public import Core.Ast.LowLevel.Mem.Proofs.NewSpace

public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine Waechter

theorem newIoSpaceMeaning : NewIoSpaceMeaningAussage :=
  fun _ _ _ _ _ => allocateIoSpace_exact

theorem newIoSpaceReservation : NewIoSpaceReservationAussage := by
  intro target s c tables next region evaluated held
  obtain ⟨_, found, _, foundHeld, _, _, pages, rfl⟩ := allocateIoSpace_exact.mp
    (show allocateIoSpace target s c tables = some next from evaluated)
  cases Option.some.inj (held.symm.trans foundHeld)
  have nonempty := pages.1
  have overlapping : ¬ region.extent.getrennt region.extent := by
    intro disjoint
    cases disjoint with
    | inl h => exact (Nat.not_le_of_lt nonempty) h
    | inr h => exact (Nat.not_le_of_lt nonempty) h
  simp only [MemFrame.unreserved, List.all_append, List.all_cons, List.all_nil, Adressraum.unreserved,
    decide_eq_false overlapping, Bool.false_and, Bool.and_false]

theorem newIoSpaceOrigin : NewIoSpaceOriginAussage := by
  intro form k scope tree slot checked
  cases tree
  case newIoSpace table =>
    obtain ⟨index, indexed, equal⟩ := Option.map_eq_some_iff.mp checked
    cases equal
    exact ⟨table, HEq.rfl, indexed⟩
  case mapSpace space address frames rights kind =>
    cases kind <;> simp only [elaborateMemIn, elaborateMemAt] at checked
    all_goals first
      | (split at checked <;> simp only [elaborateMem, Option.bind_eq_bind,
          Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, reduceCtorEq, and_false,
          exists_false] at checked)
      | simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq, reduceCtorEq, and_false, exists_false, ite_eq_right_iff] at checked
  all_goals
    simp only [elaborateMemIn, elaborateMemAt, elaborateMem, Option.map_eq_some_iff,
      Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      reduceCtorEq, and_false, exists_false] at checked
  case vmNew =>
    split at checked
    · simp only [Option.map_eq_some_iff, reduceCtorEq, and_false, exists_false] at checked
    · cases checked

theorem newIoSpace_aussage : NewIoSpaceAussage :=
  ⟨memObligationsKern_alle .newIoSpace, newIoSpaceMeaning, newIoSpaceReservation,
    newIoSpaceOrigin, newIoSpace_erfuellbar⟩

private def newIoSpaceSurfaceProof : RegistryEntry ``MemTree.newIoSpace
    ⟨.surface, statementsMem ``MemTree.newIoSpace .newIoSpace⟩ where
  realization := .surface
    ⟨memParseKern _, memInversionKern _, memEindeutigKern _, memDruckKern _⟩ (memElaboriertKern _)
    (memRealisiertKern _)
  acceptanceRule := ⟨memAnnahmeKern _, memAussenLokalKern _, newIoSpaceMeaning, newIoSpaceReservation⟩
  idealRule := memIdealKern _
  unitsAndCommutation := memEinheitKern _
  implementationRule := memImplKern _
  preservation := ⟨memErhaltungKern _, memFortschrittKern _, memRegelSicherKern _,
    memRegelAntwortSicherKern _, memKostenKern _, memSchranken, memEtiketten, memFluss⟩
  jointlySatisfiable := newIoSpace_erfuellbar

def newIoSpaceEntry : RegistryEntry ``MemTree.newIoSpace (schemaMem ``MemTree.newIoSpace) := by
  simp only [schemaMem, beq_iff_eq, Lean.Name.str.injEq, String.reduceEq, and_false, ite_true, ite_false]
  exact newIoSpaceSurfaceProof

def newIoSpaceCoreSchema : RegistrySchema ``MemInstruction.newIoSpace :=
  let surface := statementsMem ``MemTree.newIoSpace .newIoSpace
  ⟨.core, {
    realization := .core NewIoSpaceOriginAussage
    acceptanceRule := surface.acceptanceRule
    idealRule := surface.idealRule
    unitsAndCommutation := surface.unitsAndCommutation
    implementationRule := surface.implementationRule
    preservation := surface.preservation
    jointlySatisfiable := surface.jointlySatisfiable }⟩

@[expose] def NewIoSpaceCoreAussage : Prop :=
  NewIoSpaceAussage ∧ Nonempty (RegistryEntry ``MemInstruction.newIoSpace newIoSpaceCoreSchema)

def newIoSpaceCoreEntry : RegistryEntry ``MemInstruction.newIoSpace newIoSpaceCoreSchema where
  realization := .core newIoSpaceOrigin
  acceptanceRule := newIoSpaceSurfaceProof.acceptanceRule
  idealRule := newIoSpaceSurfaceProof.idealRule
  unitsAndCommutation := newIoSpaceSurfaceProof.unitsAndCommutation
  implementationRule := newIoSpaceSurfaceProof.implementationRule
  preservation := newIoSpaceSurfaceProof.preservation
  jointlySatisfiable := newIoSpaceSurfaceProof.jointlySatisfiable

theorem newIoSpaceCorePacket : RegistryPacketProof ``MemInstruction.newIoSpace NewIoSpaceCoreAussage :=
  ⟨⟨newIoSpace_aussage, ⟨newIoSpaceCoreEntry⟩⟩⟩

end Gabbro.Core.Ast.LowLevel
