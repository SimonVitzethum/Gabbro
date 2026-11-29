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

def ioByteKey (address : Sicherheit.Adresse) : Nat :=
  guestByte address.griff.objekt address.offset

def ioByteLabel (address : Sicherheit.Adresse) (op : IommuByteOperation) (read : UInt8) :
    Speicher.Etikett Nat UInt8 :=
  match op with
  | .read => ⟨.lesen, ioByteKey address, .na, read, 0⟩
  | .write byte => ⟨.schreiben, ioByteKey address, .na, byte, byte⟩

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
  booked : (state.buchung.umfang address.griff.objekt)[address.offset]? = some (ioByteKey address)
  valid : state.rechte.Gueltig address.griff
  held : state.buchung.haelt owner address.griff (ioBookingRight op)

theorem IoByteBooking.access {state owner extent physical op address}
    (booking : IoByteBooking state owner extent physical op address)
    (value : UInt8) :
    Sicherheit.Speicherzugriff state owner (ioByteLabel address op value) address := by
  cases op with
  | read => exact ⟨booking.valid, booking.booked, fun _ => booking.held, False.elim⟩
  | write => exact ⟨booking.valid, booking.booked, False.elim, fun _ => booking.held⟩

theorem IoByteBooking.excludes_disjoint_extent {state owner extent physical op address}
    (booking : IoByteBooking state owner extent physical op address) {other : Strecke}
    (disjoint : extent.extent.getrennt other) : ¬ other.enthaelt ⟨physical, physical + 1⟩ := by
  intro covers
  obtain ⟨first, _, last⟩ := booking.covers
  obtain ⟨otherFirst, _, otherLast⟩ := covers
  dsimp only at first last otherFirst otherLast
  cases disjoint <;> omega

/-- Split or merged local slots cannot give the same physical byte two
    different original graph keys. The loader grants are disjoint by admission. -/
theorem IoByteBooking.uniqueKey {state owner first second physical firstOp secondOp left right}
    (a : IoByteBooking state owner first physical firstOp left)
    (b : IoByteBooking state owner second physical secondOp right)
    (disjoint : (state.lokal owner).arrivalRegions.Pairwise Strecke.getrennt) :
    ioByteKey left = ioByteKey right := by
  obtain ⟨leftGrant, leftLookup, leftCovers, leftOffset⟩ := a.original
  obtain ⟨rightGrant, rightLookup, rightCovers, rightOffset⟩ := b.original
  obtain ⟨leftBound, leftAt⟩ := List.getElem?_eq_some_iff.mp leftLookup
  obtain ⟨rightBound, rightAt⟩ := List.getElem?_eq_some_iff.mp rightLookup
  have overlap : ¬ leftGrant.getrennt rightGrant := by
    intro apart
    obtain ⟨leftStart, _, leftEnd⟩ := leftCovers
    obtain ⟨rightStart, _, rightEnd⟩ := rightCovers
    dsimp only at leftStart leftEnd rightStart rightEnd
    cases apart <;> omega
  have key : left.griff.objekt = right.griff.objekt := by
    rcases lt_trichotomy left.griff.objekt right.griff.objekt with earlier | same | later
    · have apart := disjoint.rel_getElem_of_lt leftBound rightBound earlier
      exact (overlap (leftAt ▸ rightAt ▸ apart)).elim
    · exact same
    · have apart := disjoint.rel_getElem_of_lt rightBound leftBound later
      have found : rightGrant.getrennt leftGrant := rightAt ▸ leftAt ▸ apart
      exact (overlap (Strecke.getrennt_symm found)).elim
  rw [key, rightLookup] at leftLookup
  cases leftLookup
  have offset : left.offset = right.offset := by omega
  simp only [ioByteKey, key, offset]

end Gabbro.Core.Ast.LowLevel
