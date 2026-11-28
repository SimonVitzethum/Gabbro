module

public import Core.Ast.Semantik.Runtime.Speicherplan.Zelle
public import Core.Katalog.Seiten
public import Core.Maschine.Buchung

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Ast.Semantik (Zelle)

/-- Complete cells in a physical grant, in the location representation of the receiving machine. -/
def handoffCellsWith (cell : Nat → Nat → Ort) (bytes : Nat)
    (regions : List Katalog.Strecke) (slot : Nat) : List Ort :=
  match regions[slot]? with
  | none => []
  | some extent => (List.range ((extent.bis - extent.von) / bytes)).map (cell slot)

def handoffCells (bytes : Nat) (regions : List Katalog.Strecke) (slot : Nat) : List Zelle :=
  handoffCellsWith Zelle.region bytes regions slot

theorem handoffCellsWith_lookup (cell : Nat → Nat → Ort) {bytes : Nat}
    {regions : List Katalog.Strecke} {slot offset : Nat} {extent : Katalog.Strecke}
    (grant : regions[slot]? = some extent) (fits : offset < (extent.bis - extent.von) / bytes) :
    (handoffCellsWith cell bytes regions slot)[offset]? = some (cell slot offset) := by
  simp only [handoffCellsWith, grant, List.getElem?_map, List.getElem?_range fits, Option.map_some]

/-- The extent projection used by access checks and live-cell accounting. -/
def handoffBooking (bytes : Nat) (regions : List Katalog.Strecke)
    (booking : Sicherheit.Buchung Zelle) : Sicherheit.Buchung Zelle :=
  { booking with umfang := handoffCells bytes regions }

end Gabbro.Core.Beobachtung
