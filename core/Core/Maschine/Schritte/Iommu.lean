module

public import Core.Maschine.Absturz

@[expose] public section

namespace Gabbro.Core.Maschine

open Katalog Speicher

variable {L Ort Wert Raum Lok Grund : Type}

def ioSpeicherrecht : IommuByteOperation → Sicherheit.Speicherrecht
  | .read => .lesen
  | .write _ => .schreiben

/-- The address resolves through the original booked grant even when the
    mapped extent shares a backing handle with a neighbouring extent. -/
noncomputable def IoVisible.resolveByte (v : IoVisible Wert)
    (s : Zustand L Ort Wert Raum Lok Grund) (physical : Nat) (op : IommuByteOperation) :
    Option (Strecke × Sicherheit.Adresse) := by
  classical
  exact v.regions.findSome? fun (extent, backing) =>
    if extent.enthaelt ⟨physical, physical + 1⟩ then
      backing.findSome? fun handle => do
        let grant ← v.arrival[handle.objekt]?
        let offset := physical - grant.von
        let _ ← (s.buchung.umfang handle.objekt)[offset]?
        if grant.enthaelt ⟨physical, physical + 1⟩ ∧ s.rechte.Gueltig handle ∧
            (s.leihen handle.objekt).Zugriff ∧ s.buchung.haelt v.owner handle (ioSpeicherrecht op) then
          some (extent, ⟨handle, offset⟩)
        else none
    else none

noncomputable def IoVisible.admitByte (v : IoVisible Wert) (s : Zustand L Ort Wert Raum Lok Grund)
    (request : IommuRequest) (id : IommuRequestId) (index : Nat) :
    Option (Except IoPendingFault IoPendingByte) := do
  let op ← request.transfer.byte index
  let access := request.access index op
  pure <| match translateIoByte v.route v.table v.row.plattform.ziel access with
    | .error why => .error ⟨id, index, ⟨access, why⟩⟩
    | .ok translation =>
      match v.resolveByte s translation.physical op with
      | some (extent, address) => .ok ⟨id, index, op, translation, extent, address⟩
      | none => .error ⟨id, index, ⟨access, .booking⟩⟩

noncomputable def IoTransport.issue (bus : IoTransport Wert) (s : Zustand L Ort Wert Raum Lok Grund)
    (cut : Nat) (offer : IommuRequest) : IoTransport Wert :=
  let id : IommuRequestId := ⟨bus.visible.unit, s.epoche, cut, 0⟩
  let decisions := (List.range offer.transfer.length).filterMap (bus.visible.admitByte s offer id)
  { bus with pending := bus.pending ++ decisions.filterMap (fun decision => decision.toOption)
             faults := bus.faults ++ decisions.filterMap (fun decision =>
               match decision with | .error fault => some fault | .ok _ => none) }

def IoPendingByte.label (op : IoPendingByte) (v : IoVisible Wert) (location : Ort) (read : Wert) :
    Etikett Ort Wert :=
  match op.operation with
  | .read => ⟨.lesen, location, .na, read, v.byte 0⟩
  | .write value => ⟨.schreiben, location, .na, v.byte value, v.byte value⟩

noncomputable def IoTransport.resolveCompletion (bus : IoTransport Wert)
    (s : Zustand L Ort Wert Raum Lok Grund) (id : IommuRequestId) (index : Nat) :
    Option (Nat × IoPendingByte × Ort) := by
  classical
  exact do
    if id.epoch ≠ s.epoche then none else
    let position ← bus.pending.findIdx? (fun pending => decide (pending.request = id ∧ pending.index = index))
    let pending ← bus.pending[position]?
    let current ← bus.visible.resolveByte s pending.translation.physical pending.operation
    if current.1 ≠ pending.extent ∨ current.2.griff ≠ pending.address.griff ∨
        current.2.offset ≠ pending.address.offset then none else
    let key ← (s.buchung.umfang pending.address.griff.objekt)[pending.address.offset]?
    some (position, pending, key)

/-- One outside transition issues a request or consumes one pending byte.
    The graph chooses a read source. A write always carries the original byte. -/
def IommuSchritt (k : Katalog.Katalog) (run : HwLauf) (cut : Nat) (offer : IommuOffer)
    (s : Zustand L Ort Wert Raum Lok Grund) (spur : SchrittSpur Ort Wert)
    (next : Zustand L Ort Wert Raum Lok Grund) : Prop :=
  run.iommuAngeboten k cut offer ∧
  ∃ bus, s.iommu = some bus ∧ bus.visible.row = k ∧ offer.unit = bus.visible.unit ∧
    spur.aussen = [] ∧
    match offer.activity with
    | .attempt request =>
      bus.visible.paths.admitsIngress request.ingress ∧ spur.speicher = [] ∧
      next = { s with iommu := some (bus.issue s cut request) }
    | .complete id index =>
      match bus.resolveCompletion s id index with
      | none => spur.speicher = [] ∧ next = s
      | some (position, pending, location) => ∃ value,
        Speicherfolge s.initial (.iommu offer.unit pending.translation.binding.group.id bus.visible.owner)
          s.graph [pending.label bus.visible location value] spur.speicher next.graph ∧
        next = { s with
          graph := next.graph
          iommu := some { bus with pending := bus.pending.eraseIdx position }
          buchung := { s.buchung with adresse :=
            Function.update s.buchung.adresse (next.graph.ev.length - 1) (some pending.address) } }

theorem IommuSchritt.viele {k run cut offer s spur next}
    (step : @IommuSchritt L Ort Wert Raum Lok Grund k run cut offer s spur next) :
    s.graph.Viele spur.speicher next.graph := by
  obtain ⟨_, bus, _, _, _, _, action⟩ := step
  cases act : offer.activity with
  | attempt request =>
    rw [act] at action
    obtain ⟨_, rfl, rfl⟩ := action
    exact .nil _
  | complete id index =>
    rw [act] at action
    cases found : bus.resolveCompletion s id index with
    | none =>
      rw [found] at action
      obtain ⟨rfl, rfl⟩ := action
      exact .nil _
    | some value =>
      rcases value with ⟨position, pending, location⟩
      rw [found] at action
      obtain ⟨_, append, _⟩ := action
      exact append.viele

theorem IommuSchritt.frame {k run cut offer s spur next}
    (step : @IommuSchritt L Ort Wert Raum Lok Grund k run cut offer s spur next) :
    next = { s with graph := next.graph, iommu := next.iommu, buchung := next.buchung } := by
  obtain ⟨_, bus, _, _, _, _, action⟩ := step
  cases act : offer.activity with
  | attempt request =>
    rw [act] at action
    obtain ⟨_, _, rfl⟩ := action
    rfl
  | complete id index =>
    rw [act] at action
    cases found : bus.resolveCompletion s id index with
    | none =>
      rw [found] at action
      obtain ⟨_, rfl⟩ := action
      rfl
    | some value =>
      rcases value with ⟨position, pending, location⟩
      rw [found] at action
      obtain ⟨_, _, installed⟩ := action
      rw [installed]

theorem IommuSchritt.lokal {k run cut offer s spur next}
    (step : @IommuSchritt L Ort Wert Raum Lok Grund k run cut offer s spur next) :
    next.lokal = s.lokal :=
  congrArg Zustand.lokal step.frame

/-- Every input that affects a device transition is in the common machine
    projection. The implementation and ideal local frames can differ. -/
theorem IommuSchritt.withLocal {k run cut offer s spur next}
    (step : @IommuSchritt L Ort Wert Raum Lok Grund k run cut offer s spur next)
    (frames : Kontext → Lok) :
    IommuSchritt k run cut offer { s with lokal := frames } spur { next with lokal := frames } := by
  obtain ⟨scheduled, bus, loaded, row, unit, outside, action⟩ := step
  refine ⟨scheduled, bus, loaded, row, unit, outside, ?_⟩
  cases act : offer.activity with
  | attempt request =>
    rw [act] at action ⊢
    obtain ⟨ingress, empty, installed⟩ := action
    exact ⟨ingress, empty, congrArg (fun state => { state with lokal := frames }) installed⟩
  | complete id index =>
    rw [act] at action ⊢
    change (match bus.resolveCompletion s id index with
      | none => _
      | some _ => _)
    cases found : bus.resolveCompletion s id index with
    | none =>
      rw [found] at action
      obtain ⟨empty, installed⟩ := action
      exact ⟨empty, congrArg (fun state => { state with lokal := frames }) installed⟩
    | some value =>
      rcases value with ⟨position, pending, location⟩
      rw [found] at action
      obtain ⟨value, append, installed⟩ := action
      exact ⟨value, append, congrArg (fun state => { state with lokal := frames }) installed⟩

end Gabbro.Core.Maschine
