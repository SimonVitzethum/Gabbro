module

public import Core.Ast.Semantik.Runtime.Speicherplan.Zelle
public import Core.Katalog.Seiten
public import Core.Maschine.Buchung

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Ast.Semantik (Zelle)

/-- Complete cells in a physical grant for a given storage width. -/
def handoffCells (bytes : Nat) (regions : List Katalog.Strecke) (slot : Nat) : List Zelle :=
  match regions[slot]? with
  | none => []
  | some extent => (List.range ((extent.bis - extent.von) / bytes)).map (.region slot)

/-- The extent projection used by access checks and live-cell accounting. -/
def handoffBooking (bytes : Nat) (regions : List Katalog.Strecke)
    (booking : Sicherheit.Buchung Zelle) : Sicherheit.Buchung Zelle :=
  { booking with umfang := handoffCells bytes regions }

/-- Number of physical bytes in the entire grant list. -/
def handoffByteFootprint (regions : List Katalog.Strecke) : Nat :=
  (regions.map (fun r => r.bis - r.von)).sum

end Gabbro.Core.Beobachtung
