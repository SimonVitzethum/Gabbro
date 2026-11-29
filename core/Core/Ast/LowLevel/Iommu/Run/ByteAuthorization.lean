module

public import Core.Ast.LowLevel.Iommu.Run.ByteAppend

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine Speicher

/-- The retained authorization of an individual byte, including the exact
    table entry and booking found at issue. -/
structure IoByteAuthorization (k : Katalog.Katalog) (unit : IommuDiscovery k)
    (state : MemState) (request : IommuRequest) (index : Nat) (op : IommuByteOperation)
    (translation : IoTranslation) (extent : MemRegion) (address : Sicherheit.Adresse) : Prop where
  loaded : (state.lokal entryContext).ioLoad = some unit.load
  ingress : unit.paths.admitsIngress request.ingress
  byte : request.transfer.byte index = some op
  walk : (state.lokal entryContext).translateIoAccess k.plattform.ziel
    (request.access index op) = .ok translation
  booking : IoByteBooking state entryContext extent translation.physical op address

/-- The address record uses the actual append index. A lazy initial write has
    its own index and never receives the translated byte's capability. -/
def recordIoByte (state : MemState) (graph : SpeicherGraph Nat UInt8)
    (address : Sicherheit.Adresse) : MemState :=
  { state with
    graph := graph
    buchung := { state.buchung with
      adresse := Function.update state.buchung.adresse (graph.ev.length - 1) (some address) } }

theorem recordIoByte_exact {state : MemState} {actor : SpeicherAkteur Nat} {graph events address op value}
    (append : Speicherfolge state.initial actor state.graph [ioByteLabel address op value] events graph) :
    let next := recordIoByte state graph address
    let index := next.graph.ev.length - 1
    next.graph.ev[index]? = some ⟨actor, ioByteLabel address op value⟩ ∧
    next.buchung.adresse index = some address ∧
    ∀ other, other ≠ index → next.buchung.adresse other = state.buchung.adresse other := by
  obtain ⟨between, _, _, commit, _, observed⟩ := ioByteAppend_exact append
  have index : graph.ev.length - 1 = between.ev.length := by
    rw [Speicher.Zustand.laenge_angehaengt commit.ev, Nat.add_sub_cancel]
  dsimp only [recordIoByte]
  exact ⟨index.symm ▸ observed, Function.update_self .., fun _ other => Function.update_of_ne other _ _⟩

end Gabbro.Core.Ast.LowLevel
