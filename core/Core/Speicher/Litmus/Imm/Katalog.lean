/-
  File:      core/Core/Speicher/Litmus/Imm/Katalog.lean
  Subject:   THE IMM ROOT: the source-side correctness statement and the joint satisfiability of its
             premise bundle in one pinned proposition, so the guard reaches every statement of the
             new group.
 -/
module

public import Core.Speicher.Litmus.Imm.Erfuellbar

@[expose] public section

namespace Gabbro.Core.Speicher

/-- **The IMM group statement.** The source-side theorem of the paper and the non-vacuity of its
    premise bundle. -/
def ImmKatalogAussage : Prop := Graph.ImmToRC11Aussage ∧ ImmErfuellbarAussage

theorem immKatalog : ImmKatalogAussage := ⟨Graph.imm_to_rc11, imm_erfuellbar⟩

end Gabbro.Core.Speicher
