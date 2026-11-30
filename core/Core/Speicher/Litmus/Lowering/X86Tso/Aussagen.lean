/-
  File:      core/Core/Speicher/Litmus/Lowering/X86Tso/Aussagen.lean
  Subject:   The single catalogue-facing root of the x86-TSO lowering. It joins the proved
             statements, the unconditional correctness theorem, the litmus outcomes and the
             satisfiability statement. No conditional correctness claim remains.
-/
module

public import Core.Speicher.Litmus.Lowering.X86Tso.Litmus
public import Core.Speicher.Litmus.Lowering.X86Tso.Erfuellbar

@[expose] public section

namespace Gabbro.Core.Speicher.Litmus.Lowering.X86Tso

/-- **The x86-TSO lowering statements.** Every conjunct is proved. -/
def XLowerAussage : Prop :=
  XLowerAtomarAussage ∧ XLowerHbIrreflexivAussage ∧ XLowerKohaerenzAussage ∧
    XLowerOhneLBAussage ∧ XLowerPscAussage ∧ XLowerKorrektAussage ∧
    XLowerLitmusAussage ∧ XLowerSbScAussage ∧ XLowerErfuellbarAussage

/-- Everything proved in this lowering module. -/
theorem xlower_bewiesen : XLowerAussage :=
  ⟨xlower_atomar, xlower_hb_irreflexiv, xlower_kohaerenz, xlower_ohne_lb_aussage,
    xlower_psc_aussage, xlower_korrekt, xlower_litmus, xlower_sb_sc, xlower_erfuellbar⟩

end Gabbro.Core.Speicher.Litmus.Lowering.X86Tso
