module

public import Core.Ast.LowLevel.Iommu.DiscoveryProof
public import Core.Ast.LowLevel.Mem.Proofs.NewSpace
import Core.Ast.LowLevel.Mem.Proofs.Flush.Protocol

public section

namespace Gabbro.Core.Ast.LowLevel

open Text Katalog Maschine

private def deviceName : Identifier :=
  ⟨['d'], ⟨'d', [], rfl, by
    unfold isNameStart isLetter
    left
    left
    constructor <;> decide, by intro a h; cases h⟩⟩

private def failureName : Identifier :=
  ⟨['n'], ⟨'n', [], rfl, by
    unfold isNameStart isLetter
    left
    left
    constructor <;> decide, by intro a h; cases h⟩⟩

private def exampleDevice : Objekt := ⟨.virtio, 0⟩

private def exampleRequester : IommuRequester := ⟨0, none⟩

private def exampleGroup : IommuGroup := ⟨0, [exampleDevice], [exampleRequester], false⟩

private theorem iommuSelected : Plattform.x86_64.katalog.enthaelt .iommu := by
  change Zeile.iommu ∈ Plattform.x86_64.zeilen
  apply List.mem_append_right
  apply List.mem_cons_of_mem
  apply List.mem_append_right
  apply List.mem_append_right
  exact List.Mem.tail _ (List.mem_singleton_self _)

private def exampleDiscovery (isolated : Bool) : IommuDiscovery Plattform.x86_64.katalog where
  paths := ⟨fun d r => d = exampleDevice ∧ r = exampleRequester, fun _ _ => False, fun _ => False⟩
  load := ⟨⟨if isolated then [exampleGroup] else []⟩, [exampleDevice]⟩
  covered := by
    constructor
    · exact iommuSelected
    · cases isolated
      · exact ⟨List.nodup_nil, fun _ present => (List.not_mem_nil present).elim⟩
      · refine ⟨List.nodup_singleton _, ?_⟩
        intro group present
        cases List.mem_singleton.mp present
        refine ⟨?_, ?_, List.nodup_singleton _, List.nodup_singleton _, ?_, ?_, ?_⟩
        · intro h
          cases h
        · intro h
          cases h
        · intro other found distinct
          exact (distinct (congrArg IommuGroup.id (List.mem_singleton.mp found))).elim
        · intro requester found
          cases List.mem_singleton.mp found
          exact ⟨_, List.mem_singleton_self _, rfl, rfl⟩
        · intro device found
          cases List.mem_singleton.mp found
          refine ⟨⟨_, rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
          · intro requester eq
            cases eq.2
            exact List.mem_singleton_self _
          · intro peer impossible
            exact (impossible.elim id id).elim
          · intro other requester otherRequester own matched sameRequester
            cases matched.1
            exact List.mem_singleton_self _
          · intro impossible
            cases impossible

theorem ioGroupOf_erfuellbar : IoGroupOfJointAussage := by
  intro isolated
  let k := Plattform.x86_64.katalog
  let chosen := exampleDiscovery isolated
  let scope : MemScope := {
    regionen := []
    raeume := []
    marken := []
    ioDevices := [(deviceName, exampleDevice)]
    ioHandlers := [(failureName, 2)] }
  let tree := MemTree.ioGroupOf deviceName failureName
  let op := MemInstruction.ioGroupOf exampleDevice 2
  let env := Katalog.Umgebung.referenz k 1 (fun _ _ => AussenSicht.leer)
  let start : AussenStart := ⟨0, (fun i => if i = 0 then some 0 else none), [],
    (fun _ => none), env.politik.sicht 0 []⟩
  let E := memProgram k [op] (iommu := some chosen)
  let before := (I.startzustand E start).2
  let next := (before.lokal entryContext).reportIoGroup 2 (chosen.load.grantedGroup exampleDevice)
  let after := op.interior next entryContext before
  have wellFormed := Plattform.katalog_wohlgeformt .x86_64
  have hardware : Hardware k env := Katalog.Umgebung.referenz_hardware _ _ _ wellFormed (Nat.zero_lt_succ 0)
  have startOk : E.ZulStart env start :=
    MemUnit.referenceStartAdmitted hardware MemUnit.referenceImageValid List.Pairwise.nil
      (fun _ present => (List.not_mem_nil present).elim)
  have accepted : Annahme.Akzeptiert E := memProgramAkzeptiert k [op] wellFormed (iommu := some chosen)
  have loaded : (before.lokal entryContext).ioLoad = some chosen.load := rfl
  have evaluated : op.evaluate k.plattform.ziel before entryContext = some next :=
    MemFrame.discoverIoGroup_exact.mpr ⟨k, chosen.load, rfl, loaded, iommuSelected,
      by cases isolated <;> exact List.mem_singleton_self _, Nat.zero_lt_succ 1, rfl⟩
  have head : E.system.kopf before entryContext = some op := by
    change memHead k.plattform.ziel [op] before entryContext = some op
    exact memHead_singleton.mpr ⟨rfl, rfl, rfl, by rw [evaluated]; rfl⟩
  have step : op.step k.plattform.ziel entryContext before () [op.schrittPlan before entryContext] after :=
    ⟨next, evaluated, rfl, rfl⟩
  have resolved : elaborateMemIn k scope tree = some op := rfl
  refine ⟨k, chosen, scope, tree, exampleDevice, 2, env, start, next, hardware, startOk, accepted,
    (memDruckKern _ tree).2, resolved, .start, head, evaluated, ⟨op, head, step⟩,
    ⟨op, head, step⟩, ?_⟩
  cases isolated
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨0, rfl, List.mem_singleton_self 0, rfl⟩

end Gabbro.Core.Ast.LowLevel
