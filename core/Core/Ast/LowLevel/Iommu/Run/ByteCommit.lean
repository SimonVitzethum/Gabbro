module

public import Core.Ast.LowLevel.Iommu.Run.ByteAppend
public import Core.Ast.LowLevel.Iommu.Run.IssueOrigin

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine Speicher

def dmaGraphSuffix (before after : MemState) : List (Speicher.Ereignis (SpeicherAkteur Nat) Nat UInt8) :=
  (after.graph.ev.drop before.graph.ev.length).filter fun event =>
    match event.kontext with
    | .iommu .. => true
    | .kontext _ | .initial _ | .aussen => false

/-- A completion commits exactly the retained mapped byte. The exact booking
    and graph index are read from the machine states on either side of the cut. -/
def DmaByteCommitAussage : Prop :=
  ∀ {k code virtHost} {unit : IommuDiscovery k} env (run : MemRun k code virtHost (some unit))
      cut before after offer read spur,
    Laeufe (memProgram k code virtHost (some unit)) env run →
    MemStepAt run cut before (.iommu offer read, spur) after →
    match offer.activity with
    | .attempt _ => dmaGraphSuffix before after = []
    | .complete id index =>
      (dmaGraphSuffix before after = [] ∧ before.graph = after.graph) ∨
      ∃ (bus : IoTransport UInt8) (position : Nat) (pending : IoPendingByte) (key : Nat)
        (label : Speicher.Etikett Nat UInt8) (extent grant : Strecke),
        before.iommu = some bus ∧ bus.visible.row = k ∧ offer.unit = bus.visible.unit ∧
        bus.pending[position]? = some pending ∧ pending.request = id ∧ pending.index = index ∧
        id.epoch = before.epoche ∧ pending.issued.transfer.byte index = some pending.operation ∧
        IoByteIssuedBefore run cut pending ∧
        pending.label bus.visible key read = some label ∧
        bus.visible.resolveByte before pending.translation.physical pending.operation =
          some (extent, pending.address) ∧
        extent.enthaelt ⟨pending.translation.physical, pending.translation.physical + 1⟩ ∧
        bus.visible.arrival[pending.address.griff.objekt]? = some grant ∧
        grant.enthaelt ⟨pending.translation.physical, pending.translation.physical + 1⟩ ∧
        pending.address.offset = pending.translation.physical - grant.von ∧
        (before.buchung.umfang pending.address.griff.objekt)[pending.address.offset]? = some key ∧
        before.rechte.Gueltig pending.address.griff ∧
        before.buchung.haelt bus.visible.owner pending.address.griff (ioSpeicherrecht pending.operation) ∧
        dmaGraphSuffix before after =
          [⟨.iommu offer.unit pending.issued.ingress bus.visible.owner, label⟩] ∧
        after.buchung.adresse (after.graph.ev.length - 1) = some pending.address ∧
        (label.art.liest → ∃ source committed : Fin after.graph.ev.length,
          committed.val + 1 = after.graph.ev.length ∧
          after.graph.graph.rf source committed ∧
          (after.graph.graph.lab source).geschrieben = label.gelesen)
    | .notify .. => dmaGraphSuffix before after = []

theorem dmaSuffix_empty (before : MemState) :
    dmaGraphSuffix before before = [] := by
  simp only [dmaGraphSuffix, List.drop_length, List.filter_nil]

theorem dmaSuffix_commit {before after : MemState} {unit : Nat} {requester : IommuIngress} {owner : Kontext}
    {label events}
    (append : Speicherfolge before.initial (.iommu unit requester owner) before.graph [label] events after.graph) :
    dmaGraphSuffix before after = [⟨.iommu unit requester owner, label⟩] ∧
    (label.art.liest → ∃ source committed : Fin after.graph.ev.length,
      committed.val + 1 = after.graph.ev.length ∧ after.graph.graph.rf source committed ∧
      (after.graph.graph.lab source).geschrieben = label.gelesen) := by
  obtain ⟨between, init, prepare, commit, _⟩ := append.einzeln
  have suffix : after.graph.ev.drop before.graph.ev.length =
      init.map (fun event => ⟨event.1, event.2⟩) ++ [⟨.iommu unit requester owner, label⟩] := by
    rw [commit.ev, prepare.viele.ev, List.append_assoc, List.drop_left]
  constructor
  · rw [dmaGraphSuffix, suffix]
    cases prepare <;> rfl
  · intro reads
    have length := Speicher.Zustand.laenge_angehaengt commit.ev
    let atByte : Fin after.graph.ev.length := ⟨between.ev.length, by rw [length]; exact Nat.lt_succ_self _⟩
    have atLabel : after.graph.graph.lab atByte = label := congrArg Speicher.Ereignis.lab
      (Speicher.Zustand.getElem_angehaengt_neu commit.ev atByte.isLt)
    obtain ⟨source, rf⟩ := commit.vollstaendig atByte (by
      change (after.graph.graph.lab atByte).art.liest
      rw [atLabel]
      exact reads)
    have value := commit.konsistent.wf.rf_wert source atByte rf
    rw [atLabel] at value
    exact ⟨source, atByte, length.symm, rf, value⟩

theorem dmaByteCommit : DmaByteCommitAussage := by
  intro k code virtHost unit env run cut before after offer read spur real occurrence
  have transition := occurrence.2.2.2
  cases transition with
  | iommu dma =>
    obtain ⟨_, bus, loaded, row, selected, _, action⟩ := dma
    cases activity : offer.activity with
    | attempt request =>
      simp only [activity] at action ⊢
      obtain ⟨_, _, _, post⟩ := action
      rw [post]
      exact dmaSuffix_empty before
    | complete id index =>
      simp only [activity] at action ⊢
      cases computed : bus.resolveCompletion before id index with
      | none =>
        simp only [computed] at action
        obtain ⟨_, _, post⟩ := action
        rw [post]
        exact Or.inl ⟨dmaSuffix_empty before, rfl⟩
      | some output =>
        rcases output with ⟨position, pending, key⟩
        simp only [computed] at action
        obtain ⟨label, emitted, append, post⟩ := action
        obtain ⟨queued, idEq, indexEq, epoch, supplied, ⟨extent, resolved⟩, booked⟩ :=
          IoTransport.resolveCompletion_exact computed
        obtain ⟨grant, _, inside, original, covered, offset, _, valid, held⟩ :=
          IoVisible.resolveByte_booked resolved
        obtain ⟨suffix, reads⟩ := dmaSuffix_commit append
        have inPending : pending ∈ pendingIoBytes before := by
          simp only [pendingIoBytes, loaded, Option.map_some, Option.getD_some]
          exact List.mem_of_getElem? queued
        have issued := ioPendingIssued real occurrence.1 pending inPending
        refine Or.inr ⟨bus, position, pending, key, label, extent, grant, loaded, row, selected,
          queued, idEq, indexEq, epoch, supplied, issued, emitted, resolved, inside, original, covered, offset,
          booked, valid, held, suffix, ?_, reads⟩
        rw [post]
        exact Function.update_self _ _ _
    | notify id index core position priority =>
      simp only [activity] at action ⊢
      obtain ⟨_, _, _, _, _, _, _, _, post⟩ := action
      rw [post]
      exact dmaSuffix_empty before

end Gabbro.Core.Ast.LowLevel
