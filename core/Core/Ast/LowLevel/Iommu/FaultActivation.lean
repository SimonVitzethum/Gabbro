module

public import Core.Ast.LowLevel.Mem.Obligations

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine Text

/-- A device fault captures historical data at the request cut. Its payload
    can be delivered after the mapping has changed. -/
def CapturedDmaFault {k : Katalog} (unit : IommuDiscovery k) (s : MemState)
    (info : IommuFaultInfo) : Prop :=
  (s.lokal entryContext).ioLoad = some unit.load ∧
  unit.paths.requester info.access.device info.access.requester ∧
  (s.lokal entryContext).checkIoAccess k.plattform.ziel info.access = .error info.reason

def installFaultArgument (delivered : MemState) (handler : Kontext) (body : Nat)
    (info : IommuFaultInfo) : MemState :=
  let argument := { delivered.lokal handler with pc := body, result := some (.ioFault info) }
  { delivered with lokal := Function.update delivered.lokal handler argument }

/-- The named unit associates the captured payload with the external raise
    identity. Delivery uses the existing masking, dispatch and consumption rule. -/
def DmaFaultEntryStep {k : Katalog} (unit : IommuDiscovery k) (run : HwLauf)
    (faults : Nat × Nat → Option IommuFaultInfo) (raised : Nat → MemState)
    (t core vector : Nat) (id : Nat × Nat) (before : MemState) (info : IommuFaultInfo)
    (spur : SchrittSpur Nat UInt8) (after : MemState) : Prop :=
  let handler := Kontext.handler core vector (Nat.pair id.1 id.2)
  faults id = some info ∧ CapturedDmaFault unit (raised id.1) info ∧
  (run.angebot t).softwareAuswahl = false ∧ vector = unit.faultVector ∧ vector ≠ shootdownVector ∧
  ∃ body priority delivered,
    (before.lokal entryContext).ioFaultEntry = some body ∧
    spur.aussen = [.interrupt core (.maskierbar vector priority) .handler] ∧
    UnterbrechungsSchritt memSetup run t id before spur delivered ∧
    after = installFaultArgument delivered handler body info

def DmaFaultEntryMeaningAussage : Prop :=
  ∀ target s c body next,
    (MemInstruction.declareDmaFaultEntry body).evaluate target s c = some next ↔
      ∃ (k : Katalog) (load : IommuLoad),
        (s.lokal c).deviceCatalogue = some k ∧ (s.lokal c).ioLoad = some load ∧
        k.enthaelt .iommu ∧ (s.lokal c).ioFaultEntry = none ∧ (s.lokal c).pc < body ∧
        next = { s.lokal c with ioFaultEntry := some body, result := some (.ioFaultDeclared body) }

def DmaFaultEntryDeliveryAussage : Prop :=
  ∀ k (unit : IommuDiscovery k) run faults raised t core vector id before info spur after,
    DmaFaultEntryStep unit run faults raised t core vector id before info spur after →
    let handler := Kontext.handler core vector (Nat.pair id.1 id.2)
    ∃ body, (before.lokal entryContext).ioFaultEntry = some body ∧
      after.status handler = .laeuft ∧ (after.lokal handler).pc = body ∧
      (after.lokal handler).result = some (.ioFault info) ∧
      (∀ other, other ≠ handler → after.lokal other = before.lokal other) ∧
      after.rechte = before.rechte ∧ after.leihen = before.leihen

theorem dmaFaultEntryDelivery : DmaFaultEntryDeliveryAussage := by
  intro k unit run faults raised t core vector id before info spur after step
  obtain ⟨_, _, external, _, _, body, priority, delivered, target, record, actual, rfl⟩ := step
  obtain ⟨otherCore, irq, entered, nmi, _, _, takes, _, observed, _, installed⟩ := actual
  have same := (List.singleton_inj.mp (observed.symm.trans record))
  simp only [Ereignis.interrupt.injEq, and_true] at same
  obtain ⟨rfl, rfl⟩ := same
  cases takes
  rw [installed, zustellzustand_extern external]
  refine ⟨body, target, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [installFaultArgument, Zustandseintritt, Function.update_self]
  · simp only [installFaultArgument, Function.update_self]
  · simp only [installFaultArgument, Function.update_self]
  · intro other different
    simp only [installFaultArgument, Function.update_of_ne different]
    rfl
  · rfl
  · rfl

def DmaFaultEntryOriginAussage : Prop :=
  ∀ (form : MemForm) k scope (tree : MemTree form) body,
    elaborateMemIn k scope tree = some (.declareDmaFaultEntry body) →
    ∃ parameter, HEq tree (MemTree.dmaFaultEntry parameter) ∧ scope.ioFaultBody = some body

def DmaFaultEntryJointAussage : Prop :=
  ∃ (k : Katalog) (unit : IommuDiscovery k) (scope : MemScope) (tree : MemTree .dmaFaultEntry)
    (env : Katalog.Umgebung) (start : AussenStart) (body : Nat)
    (frame : MemFrame) (hw : HwLauf) (info : IommuFaultInfo) (spur : SchrittSpur Nat UInt8) (after : MemState),
    let op := MemInstruction.declareDmaFaultEntry body
    let E := memProgram k [op, .newIoSpace 0] (iommu := some unit)
    let initial := (I.startzustand E start).2
    let installed := op.interior frame entryContext initial
    Hardware k env ∧ E.ZulStart env start ∧ Annahme.Akzeptiert E ∧
    MemParse tree.print tree ∧ elaborateMemIn k scope tree = some op ∧
    op.evaluate k.plattform.ziel initial entryContext = some frame ∧
    E.system.ISchritt entryContext initial () [op.schrittPlan initial entryContext] installed ∧
    E.system.ImplSchritt entryContext initial () [op.schrittPlan initial entryContext] installed ∧
    DmaFaultEntryStep unit hw (fun _ => some info) (fun _ => installed) 1 0 unit.faultVector
      (1, 0) installed info spur after ∧
    (after.lokal (.handler 0 unit.faultVector (Nat.pair 1 0))).result = some (.ioFault info)

def DmaFaultEntryAussage : Prop :=
  memObligationsKern .dmaFaultEntry ∧ DmaFaultEntryMeaningAussage ∧
    DmaFaultEntryDeliveryAussage ∧ DmaFaultEntryOriginAussage ∧ DmaFaultEntryJointAussage

end Gabbro.Core.Ast.LowLevel
