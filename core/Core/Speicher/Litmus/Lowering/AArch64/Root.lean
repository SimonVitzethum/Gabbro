/-
  File:      core/Core/Speicher/Litmus/Lowering/AArch64/Root.lean
  Subject:   THE LOWERING-ROW ROOT: one proposition joining the correctness theorem of the RC11 to
             AArch64 lowering, the lowered seq_cst litmus statements and satisfiability. This is
             the single pinned root of the group; the guard covers every lowering statement
             reachable from it.
 -/
module

public import Core.Speicher.Litmus.Lowering.AArch64.Erfuellbar

@[expose] public section

namespace Gabbro.Core.Speicher

open Gabbro.Core.Speicher.Graph.LowerAArch64
open Gabbro.Core.Speicher.LowerAArch64

/-- **The RC11-to-AArch64 lowering-row statement.** -/
def lowerAArch64KatalogAussage : Prop :=
  lowerAArch64KorrektAussage ∧
    lowerAArch64SbScVerbotenAussage ∧
    lowerAArch64MpScVerbotenAussage ∧
    lowerAArch64IriwScVerbotenAussage ∧
    lowerAArch64ErfuellbarAussage

theorem lowerAArch64_katalog : lowerAArch64KatalogAussage :=
  ⟨lowerAArch64_korrekt, lowerAArch64_sb_sc_verboten, lowerAArch64_mp_sc_verboten,
    lowerAArch64_iriw_sc_verboten, lowerAArch64_erfuellbar⟩

end Gabbro.Core.Speicher
