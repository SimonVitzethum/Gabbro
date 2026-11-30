/-
  File:      core/Core/Katalog/Rows/RiscV/Lowering/Katalog.lean
  Subject:   The RC11 -> RVWMO lowering catalogue root: one pinned proposition joining the proved
             parts (coherence/atomicity, ordering, SC litmus) and the two satisfiability lemmas.
             Every group statement is proved in its own module; this root is the single pin root.
 -/
module

public import Core.Katalog.Rows.RiscV.Lowering.Litmus
public import Core.Katalog.Rows.RiscV.Lowering.Erfuellbar
public import Core.Katalog.Rows.RiscV.Lowering.KorrektUnbedingt

@[expose] public section

namespace Gabbro.Core.Katalog.Rows.RiscV.Lowering

/-- **The RC11 -> RVWMO lowering statement:** every proved part and both satisfiability lemmas,
    joined by conjunction. -/
def LowerRiscVKatalogAussage : Prop :=
  LowerRiscVErfuellbarAussage ∧
  LowerRiscVKorrektErfuellbarAussage ∧
  LowerRiscVKohaerenzAussage ∧
  LowerRiscVKorrektAussage ∧
  LowerRiscVLitmusAussage

/-- The lowering catalogue holds: all conjuncts are the proved statements of the modules. -/
theorem lowerRiscVKatalog : LowerRiscVKatalogAussage :=
  ⟨lowerRiscV_erfuellbar, lowerRiscVKorrekt_erfuellbar, lowerRiscVKohaerenz,
    lowerRiscVKorrekt, lowerRiscVLitmus⟩

end Gabbro.Core.Katalog.Rows.RiscV.Lowering
