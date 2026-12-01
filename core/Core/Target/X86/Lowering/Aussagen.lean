/-
  File:      core/Core/Target/X86/Lowering/Aussagen.lean
  Subject:   The single catalogue-facing root of the x86-TSO lowering. It joins the proved
             statements, the unconditional correctness theorem, the litmus outcomes and the
             satisfiability statement. No conditional correctness claim remains.
-/
module

public import Core.Target.X86.Lowering.Litmus
public import Core.Target.X86.Lowering.Erfuellbar
public import Core.Target.X86.Lowering.KonkretAussagen
public import Core.Target.X86.Lowering.SbFence

@[expose] public section

namespace Gabbro.Core.Speicher.Litmus.Lowering.X86Tso

/-- **The x86-TSO lowering statements.** Every conjunct is proved. -/
def XLowerAussage : Prop :=
  XLowerAtomarAussage ∧ XLowerHbIrreflexivAussage ∧ XLowerKohaerenzAussage ∧
    XLowerOhneLBAussage ∧ XLowerPscAussage ∧ XLowerKorrektAussage ∧
    XLowerLitmusAussage ∧ XLowerSbScAussage ∧ XLowerErfuellbarAussage ∧
    XLowerErfuellbarScFenceAussage ∧ XLowerFelderErfuellbarAussage ∧
    XLowerSbScFenceKonsistentAussage

/-- Everything proved in this lowering module. -/
theorem xlower_bewiesen : XLowerAussage :=
  ⟨xlower_atomar, xlower_hb_irreflexiv, xlower_kohaerenz, xlower_ohne_lb_aussage,
    xlower_psc_aussage, xlower_korrekt, xlower_litmus, xlower_sb_sc, xlower_erfuellbar,
    xlower_erfuellbar_scFence, xlower_felder_erfuellbar, xlower_sb_scFence_konsistent⟩

end Gabbro.Core.Speicher.Litmus.Lowering.X86Tso
