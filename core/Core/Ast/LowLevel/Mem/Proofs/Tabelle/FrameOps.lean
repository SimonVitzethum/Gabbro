module

public import Core.Ast.LowLevel.Mem.Translation

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel

open Katalog Maschine

/-- Both RAM and device mappings install entries by the same range check. -/
def MemFrame.installMapping (frame : MemFrame) (target : ZielDaten) (sp virt : Nat)
    (space : Adressraum) (extent : Strecke) (rights : List Speicherdienst) (kind : MemoryKind)
    (allowed : Bool) (io : Bool := false) : Option MemFrame :=
  let granule := target.seitengranule
  let pages := (extent.bis - extent.von) / granule
  let base := virt / granule
  let range := List.range pages
  if allowed = true ∧ rights ≠ [] ∧ extent.seiten target ∧
      validVirtualRange target virt pages ∧
      (range.all fun i => (space.abbildung (base + i)).isNone) ∧
      (space.ausstehend.all fun token =>
        range.all fun i => decide (¬ token.contains (base + i))) then
    let entries := range.map fun i => (base + i, ⟨extent.von / granule + i, rights, space.generation, kind⟩)
    let table := { space with entries := space.entries ++ entries }
    some { frame with
      result := some .mapped
      spaces := if io then frame.spaces else frame.spaces.set sp table
      ioSpaces := if io then frame.ioSpaces.set sp table else frame.ioSpaces }
  else none

end Gabbro.Core.Ast.LowLevel
