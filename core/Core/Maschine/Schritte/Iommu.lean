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

theorem IoVisible.resolveByte_booked {v : IoVisible Wert} {s : Zustand L Ort Wert Raum Lok Grund}
    {physical op extent address} (found : v.resolveByte s physical op = some (extent, address)) :
    ∃ grant key, extent.enthaelt ⟨physical, physical + 1⟩ ∧
      v.arrival[address.griff.objekt]? = some grant ∧ grant.enthaelt ⟨physical, physical + 1⟩ ∧
      address.offset = physical - grant.von ∧
      (s.buchung.umfang address.griff.objekt)[address.offset]? = some key ∧
      s.rechte.Gueltig address.griff ∧
      s.buchung.haelt v.owner address.griff (ioSpeicherrecht op) := by
  unfold resolveByte at found
  obtain ⟨⟨candidate, backing⟩, _, selected⟩ := List.exists_of_findSome?_eq_some found
  dsimp only at selected
  split at selected
  · rename_i within
    obtain ⟨handle, _, covers⟩ := List.exists_of_findSome?_eq_some selected
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at covers
    obtain ⟨grant, origin, key, booked, allowed⟩ := covers
    split at allowed
    · rename_i rights
      cases Option.some.inj allowed
      exact ⟨grant, key, within, origin, rights.1, rfl, booked, rights.2.1, rights.2.2.2⟩
    · cases allowed
  · cases selected

noncomputable def IoVisible.admitByte (v : IoVisible Wert) (s : Zustand L Ort Wert Raum Lok Grund)
    (request : IommuRequest) (id : IommuRequestId) (index : Nat) :
    Option (Except IoPendingFault IoPendingByte) := do
  let op ← request.transfer.byte index
  let access := request.access index op
  pure <| match translateIoByte v.route v.table v.row.plattform.ziel access with
    | .error why => .error ⟨id, index, ⟨access, why⟩⟩
    | .ok translation =>
      match v.resolveByte s translation.physical op with
      | some (extent, address) => .ok ⟨id, request, index, op, translation, extent, address⟩
      | none => .error ⟨id, index, ⟨access, .booking⟩⟩

noncomputable def IoTransport.issue (bus : IoTransport Wert) (s : Zustand L Ort Wert Raum Lok Grund)
    (cut : Nat) (offer : IommuRequest) : IoTransport Wert :=
  let id : IommuRequestId := ⟨bus.visible.unit, s.epoche, cut, 0⟩
  let decisions := (List.range offer.transfer.length).filterMap (bus.visible.admitByte s offer id)
  { bus with pending := bus.pending ++ decisions.filterMap (fun decision => decision.toOption)
             faults := bus.faults ++ decisions.filterMap (fun decision =>
               match decision with | .error fault => some fault | .ok _ => none) }

def IoPendingByte.label (op : IoPendingByte) (v : IoVisible Wert) (location : Ort) (read : Option UInt8) :
    Option (Etikett Ort Wert) :=
  match op.operation, read with
  | .read, some value => some ⟨.lesen, location, .na, v.byte value, v.byte 0⟩
  | .write value, none => some ⟨.schreiben, location, .na, v.byte value, v.byte value⟩
  | .read, none | .write _, some _ => none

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
        current.2.offset ≠ pending.address.offset ∨
        pending.issued.transfer.byte index ≠ some pending.operation then none else
    let key ← (s.buchung.umfang pending.address.griff.objekt)[pending.address.offset]?
    some (position, pending, key)

theorem IoTransport.resolveCompletion_exact {bus : IoTransport Wert}
    {s : Zustand L Ort Wert Raum Lok Grund} {id index position pending key}
    (found : bus.resolveCompletion s id index = some (position, pending, key)) :
    bus.pending[position]? = some pending ∧ pending.request = id ∧ pending.index = index ∧
    id.epoch = s.epoche ∧ pending.issued.transfer.byte index = some pending.operation ∧
    bus.visible.resolveByte s pending.translation.physical pending.operation =
      some (pending.extent, pending.address) ∧
    (s.buchung.umfang pending.address.griff.objekt)[pending.address.offset]? = some key := by
  unfold resolveCompletion at found
  split at found
  · cases found
  · rename_i fresh
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at found
    obtain ⟨selected, selection, entry, entryAt, ⟨extent, ⟨handle, offset⟩⟩, resolved, checked⟩ := found
    split at checked
    · cases checked
    · rename_i agrees
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at checked
      obtain ⟨observed, booked, equal⟩ := checked
      cases Option.some.inj equal
      obtain ⟨inQueue, matchKey, _⟩ := List.findIdx?_eq_some_iff_getElem.mp selection
      have actual := List.getElem?_eq_some_iff.mpr ⟨inQueue, rfl⟩
      have same := Option.some.inj (actual.symm.trans entryAt)
      rw [same] at matchKey
      have keyMatches := decide_eq_true_eq.mp matchKey
      have extentEq : extent = pending.extent := Classical.byContradiction fun h => agrees (.inl h)
      have handleEq : handle = pending.address.griff := Classical.byContradiction fun h => agrees (.inr (.inl h))
      have offsetEq : offset = pending.address.offset := Classical.byContradiction fun h => agrees (.inr (.inr (.inl h)))
      have bytes := Classical.byContradiction fun h => agrees (.inr (.inr (.inr h)))
      refine ⟨entryAt, keyMatches.1, keyMatches.2, Classical.byContradiction fresh, bytes, ?_, booked⟩
      rw [resolved, extentEq, handleEq, offsetEq]

def IoTransport.commitState (bus : IoTransport Wert) (s : Zustand L Ort Wert Raum Lok Grund)
    (position : Nat) (pending : IoPendingByte) (graph : SpeicherGraph Ort Wert) :
    Zustand L Ort Wert Raum Lok Grund :=
  { s with
    graph := graph
    iommu := some { bus with pending := bus.pending.eraseIdx position }
    buchung := { s.buchung with
      adresse := Function.update s.buchung.adresse (graph.ev.length - 1) (some pending.address) } }

/-- One outside transition issues a request or consumes one pending byte.
    The graph chooses a read source. A write always carries the original byte. -/
def IommuSchritt (k : Katalog.Katalog) (run : HwLauf) (cut : Nat) (offer : IommuOffer) (read : Option UInt8)
    (s : Zustand L Ort Wert Raum Lok Grund) (spur : SchrittSpur Ort Wert)
    (next : Zustand L Ort Wert Raum Lok Grund) : Prop :=
  run.iommuAngeboten k cut offer ∧
  ∃ bus, s.iommu = some bus ∧ bus.visible.row = k ∧ offer.unit = bus.visible.unit ∧
    spur.aussen = [] ∧
    match offer.activity with
    | .attempt request =>
      bus.visible.paths.admitsIngress request.ingress ∧ read = none ∧ spur.speicher = [] ∧
      next = { s with iommu := some (bus.issue s cut request) }
    | .complete id index =>
      match bus.resolveCompletion s id index with
      | none => read = none ∧ spur.speicher = [] ∧ next = s
      | some (position, pending, location) => ∃ label,
        pending.label bus.visible location read = some label ∧
        Speicherfolge s.initial (.iommu offer.unit pending.translation.binding.group.id bus.visible.owner)
          s.graph [label] spur.speicher next.graph ∧
        next = bus.commitState s position pending next.graph
    | .notify id index core position priority =>
      id.epoch = s.epoche ∧
      (run.angebot cut).interrupts[position]? =
        some (.erhoben core (.maskierbar bus.visible.faultVector priority)) ∧
      read = none ∧ spur.speicher = [] ∧
      ∃ atIndex fault,
        bus.faults.findIdx? (fun fault => decide (fault.request = id ∧ fault.index = index)) = some atIndex ∧
        bus.faults[atIndex]? = some fault ∧
        next = { s with iommu := some { bus with
          faults := bus.faults.eraseIdx atIndex
          notifications := bus.notifications ++ [((cut, position), fault)] } }

theorem IommuSchritt.aussen {k run cut offer read s spur next}
    (step : @IommuSchritt L Ort Wert Raum Lok Grund k run cut offer read s spur next) :
    spur.aussen = [] := by
  obtain ⟨_, _, _, _, _, empty, _⟩ := step
  exact empty

theorem IommuSchritt.viele {k run cut offer read s spur next}
    (step : @IommuSchritt L Ort Wert Raum Lok Grund k run cut offer read s spur next) :
    s.graph.Viele spur.speicher next.graph := by
  obtain ⟨_, bus, _, _, _, _, action⟩ := step
  cases act : offer.activity with
  | attempt request =>
    simp only [act] at action
    obtain ⟨_, _, empty, installed⟩ := action
    rw [empty, installed]
    exact .nil _
  | complete id index =>
    simp only [act] at action
    cases found : bus.resolveCompletion s id index with
    | none =>
      simp only [found] at action
      obtain ⟨_, empty, installed⟩ := action
      rw [empty, installed]
      exact .nil _
    | some value =>
      rcases value with ⟨position, pending, location⟩
      simp only [found] at action
      obtain ⟨_, _, append, _⟩ := action
      exact append.viele
  | notify id index core position priority =>
    simp only [act] at action
    obtain ⟨_, _, _, empty, _, _, _, _, installed⟩ := action
    rw [empty, installed]
    exact .nil _

theorem IommuSchritt.frame {k run cut offer read s spur next}
    (step : @IommuSchritt L Ort Wert Raum Lok Grund k run cut offer read s spur next) :
    next = { s with graph := next.graph, iommu := next.iommu, buchung := next.buchung } := by
  obtain ⟨_, bus, _, _, _, _, action⟩ := step
  cases act : offer.activity with
  | attempt request =>
    simp only [act] at action
    obtain ⟨_, _, _, rfl⟩ := action
    rfl
  | complete id index =>
    simp only [act] at action
    cases found : bus.resolveCompletion s id index with
    | none =>
      simp only [found] at action
      obtain ⟨_, _, rfl⟩ := action
      rfl
    | some value =>
      rcases value with ⟨position, pending, location⟩
      simp only [found] at action
      obtain ⟨_, _, _, installed⟩ := action
      rw [installed]
      rfl
  | notify id index core position priority =>
    simp only [act] at action
    obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := action
    rfl

theorem IommuSchritt.lokal {k run cut offer read s spur next}
    (step : @IommuSchritt L Ort Wert Raum Lok Grund k run cut offer read s spur next) :
    next.lokal = s.lokal := by
  have same := congrArg (fun state : Zustand L Ort Wert Raum Lok Grund => state.lokal) step.frame
  exact same

theorem IommuSchritt.buchung {k run cut offer read s spur next}
    (step : @IommuSchritt L Ort Wert Raum Lok Grund k run cut offer read s spur next) :
    next.buchung = { s.buchung with adresse := next.buchung.adresse } := by
  obtain ⟨_, bus, _, _, _, _, action⟩ := step
  cases act : offer.activity with
  | attempt request =>
    simp only [act] at action
    obtain ⟨_, _, _, post⟩ := action
    rw [post]
  | notify id index core position priority =>
    simp only [act] at action
    obtain ⟨_, _, _, _, _, _, _, _, post⟩ := action
    rw [post]
  | complete id index =>
    simp only [act] at action
    cases found : bus.resolveCompletion s id index with
    | none =>
      simp only [found] at action
      rw [action.2.2]
    | some value =>
      rcases value with ⟨position, pending, location⟩
      simp only [found] at action
      obtain ⟨_, _, _, post⟩ := action
      rw [post] <;> rfl

theorem IommuSchritt.wirkungen {k run cut offer read s spur next}
    (step : @IommuSchritt L Ort Wert Raum Lok Grund k run cut offer read s spur next) :
    next.buchung.wirkungen = s.buchung.wirkungen := by
  have same := congrArg Sicherheit.Buchung.wirkungen step.buchung
  exact same

/-- Every input that affects a device transition is in the common machine
    projection. The implementation and ideal local frames can differ. -/
theorem IommuSchritt.withLocal {k run cut offer read s spur next}
    (step : @IommuSchritt L Ort Wert Raum Lok Grund k run cut offer read s spur next)
    (frames : Kontext → Lok) :
    IommuSchritt k run cut offer read { s with lokal := frames } spur { next with lokal := frames } := by
  obtain ⟨scheduled, bus, loaded, row, unit, outside, action⟩ := step
  refine ⟨scheduled, bus, loaded, row, unit, outside, ?_⟩
  cases act : offer.activity with
  | attempt request =>
    simp only [act] at action ⊢
    obtain ⟨ingress, noRead, empty, installed⟩ := action
    exact ⟨ingress, noRead, empty, congrArg (fun state => { state with lokal := frames }) installed⟩
  | complete id index =>
    simp only [act] at action ⊢
    have localIndependent : bus.resolveCompletion { s with lokal := frames } id index =
        bus.resolveCompletion s id index := rfl
    rw [localIndependent]
    cases found : bus.resolveCompletion s id index with
    | none =>
      simp only [found] at action ⊢
      obtain ⟨noRead, empty, installed⟩ := action
      exact ⟨noRead, empty, congrArg (fun state => { state with lokal := frames }) installed⟩
    | some value =>
      rcases value with ⟨position, pending, location⟩
      simp only [found] at action ⊢
      obtain ⟨label, chosen, append, installed⟩ := action
      exact ⟨label, chosen, append, congrArg (fun state => { state with lokal := frames }) installed⟩
  | notify id index core position priority =>
    simp only [act] at action ⊢
    obtain ⟨epoch, signal, read, empty, atIndex, fault, found, lookup, installed⟩ := action
    exact ⟨epoch, signal, read, empty, atIndex, fault, found, lookup,
      congrArg (fun state => { state with lokal := frames }) installed⟩

end Gabbro.Core.Maschine
