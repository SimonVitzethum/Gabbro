module

public import Core.Ast.LowLevel.Mem.Obligations

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine Text

def IoGroupOfMeaningAussage : Prop :=
  ∀ target s c device handler next,
    (MemInstruction.ioGroupOf device handler).evaluate target s c = some next ↔
      ∃ k load, (s.lokal c).deviceCatalogue = some k ∧ (s.lokal c).ioLoad = some load ∧
        k.enthaelt .iommu ∧ device ∈ load.devices ∧ (s.lokal c).pc < handler ∧
        next = (s.lokal c).reportIoGroup handler (load.grantedGroup device)

def IoGroupAuthorityAussage : Prop :=
  ∀ k (discovery : IommuDiscovery k) device group,
    discovery.load.grantedGroup device = some group →
    group ∈ discovery.load.topology.groups ∧ device ∈ group.devices ∧
    (∀ member ∈ group.devices, member ∈ discovery.load.devices) ∧
    (∀ member ∈ group.devices, ∀ requester,
      discovery.paths.requester member requester → requester ∈ group.requesters) ∧
    ∀ member ∈ group.devices, ∀ peer,
      discovery.paths.peer member peer ∨ discovery.paths.peer peer member → peer ∈ group.devices

def IoGroupOfOriginAussage : Prop :=
  ∀ (form : MemForm) k scope (tree : MemTree form) device handler,
    elaborateMemIn k scope tree = some (.ioGroupOf device handler) →
    ∃ name failure, HEq tree (MemTree.ioGroupOf name failure) ∧
      scope.ioDevice name = some device ∧ scope.ioHandler failure = some handler

def IoGroupContinuationAussage : Prop :=
  ∀ target (s : MemState) c device handler next load,
    (s.lokal c).ioLoad = some load →
    (MemInstruction.ioGroupOf device handler).evaluate target s c = some next →
    let after := (MemInstruction.ioGroupOf device handler).interior next c s
    match load.grantedGroup device with
    | none => (after.lokal c).pc = handler ∧ (after.lokal c).result = some (.ioNotIsolated handler) ∧
        (after.lokal c).ioGroups = (s.lokal c).ioGroups
    | some group => (after.lokal c).pc = (s.lokal c).pc + 1 ∧
        (after.lokal c).result = some (.ioGroup group.id) ∧ group.id ∈ (after.lokal c).ioGroups

def IoGroupLoaderAussage : Prop :=
  ∀ k code (discovery : IommuDiscovery k) start s,
    let E := memProgram k code (iommu := some discovery)
    E.system.ImplErreichbar (I.startzustand E start).2 s →
    (s.lokal entryContext).ioLoad = some discovery.load

def IoGroupOfJointAussage : Prop :=
  ∀ isolated : Bool,
  ∃ (k : Katalog) (discovery : IommuDiscovery k) (scope : MemScope) (tree : MemTree .ioGroupOf)
    (device : Objekt) (handler : Nat) (env : Katalog.Umgebung) (start : AussenStart) (next : MemFrame),
    let op := MemInstruction.ioGroupOf device handler
    let E := memProgram k [op] (iommu := some discovery)
    let before := (I.startzustand E start).2
    let after := op.interior next entryContext before
    Hardware k env ∧ E.ZulStart env start ∧ Annahme.Akzeptiert E ∧
    MemParse tree.print tree ∧ elaborateMemIn k scope tree = some op ∧
    E.system.IErreichbar (I.startzustand E start).2 before ∧ E.system.kopf before entryContext = some op ∧
    op.evaluate k.plattform.ziel before entryContext = some next ∧
    E.system.ISchritt entryContext before () [op.schrittPlan before entryContext] after ∧
    E.system.ImplSchritt entryContext before () [op.schrittPlan before entryContext] after ∧
    if isolated then ∃ id, (after.lokal entryContext).result = some (.ioGroup id) ∧
      id ∈ (after.lokal entryContext).ioGroups ∧ (after.lokal entryContext).pc = 1
    else (after.lokal entryContext).result = some (.ioNotIsolated handler) ∧
      (after.lokal entryContext).pc = handler ∧ (after.lokal entryContext).ioGroups = []

def IoGroupOfAussage : Prop :=
  memObligationsKern .ioGroupOf ∧ IoGroupOfMeaningAussage ∧ IoGroupAuthorityAussage ∧
    IoGroupContinuationAussage ∧ IoGroupLoaderAussage ∧ IoGroupOfOriginAussage ∧ IoGroupOfJointAussage

end Gabbro.Core.Ast.LowLevel
