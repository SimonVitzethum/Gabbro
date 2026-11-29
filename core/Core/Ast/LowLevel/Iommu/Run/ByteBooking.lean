module

public import Core.Ast.LowLevel.Mem.GuestMemory
public import Core.Ast.LowLevel.Iommu.Fault
public import Core.Katalog.IommuIngress
public import Core.Sicherheit.Speicher

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine

def ioBookingRight : IommuByteOperation → Sicherheit.Speicherrecht
  | .read => .lesen
  | .write _ => .schreiben

/-- The byte address is the original loader grant's key. The local extent
    is checked independently because a partition shares its backing handles. -/
structure IoByteBooking (state : MemState) (owner : Kontext) (extent : MemRegion)
    (physical : Nat) (op : IommuByteOperation) (address : Sicherheit.Adresse) : Prop where
  region : some extent ∈ (state.lokal owner).regions
  live : extent.live state = true
  covers : extent.extent.enthaelt ⟨physical, physical + 1⟩
  backing : address.griff ∈ extent.backing
  original : ∃ grant : Strecke,
    (state.lokal owner).arrivalRegions[address.griff.objekt]? = some grant ∧
    grant.enthaelt ⟨physical, physical + 1⟩ ∧
    physical = grant.von + address.offset
  booked : (state.buchung.umfang address.griff.objekt)[address.offset]? =
    some (guestByte address.griff.objekt address.offset)
  valid : state.rechte.Gueltig address.griff
  held : state.buchung.haelt owner address.griff (ioBookingRight op)

theorem IoByteBooking.access {state owner extent physical op address}
    (booking : IoByteBooking state owner extent physical op address)
    (value : UInt8) :
    let key := guestByte address.griff.objekt address.offset
    let label : Speicher.Etikett Nat UInt8 :=
      match op with
      | .read => ⟨.lesen, key, .na, value, 0⟩
      | .write byte => ⟨.schreiben, key, .na, byte, byte⟩
    Sicherheit.Speicherzugriff state owner label address := by
  refine ⟨booking.valid, booking.booked, ?_, ?_⟩
  · cases op
    · exact fun _ => booking.held
    · exact False.elim
  · cases op
    · exact False.elim
    · exact fun _ => booking.held

theorem IoByteBooking.excludes_disjoint_extent {state owner extent physical op address}
    (booking : IoByteBooking state owner extent physical op address) {other : Strecke}
    (disjoint : extent.extent.getrennt other) : ¬ other.enthaelt ⟨physical, physical + 1⟩ := by
  intro covers
  obtain ⟨first, _, last⟩ := booking.covers
  obtain ⟨otherFirst, _, otherLast⟩ := covers
  dsimp only at first last otherFirst otherLast
  cases disjoint <;> omega

end Gabbro.Core.Ast.LowLevel
