/-
  File:      core/Core/Speicher/Litmus/Lowering/X86Tso/Aussagen.lean
  Subject:   The single catalogue-facing root of the x86-TSO lowering. It joins the proved
             statements, the conditional correctness statement, the full correctness statement,
             the litmus outcomes and the satisfiability statement. The full correctness statement
             is deliberately a definition, not a theorem: its proof still needs the three lift
             obligations named in `Korrekt.lean`.
-/
module

public import Core.Speicher.Litmus.Lowering.X86Tso.Litmus
public import Core.Speicher.Litmus.Lowering.X86Tso.Erfuellbar

@[expose] public section

namespace Gabbro.Core.Speicher.Litmus.Lowering.X86Tso

/-- **The x86-TSO lowering statements.** The first nine conjuncts are proved; the tenth is the
    full correctness claim whose three lift obligations are stated in `Korrekt.lean`. -/
def XLowerAussage : Prop :=
  XLowerAtomarAussage ∧ XLowerKohaerenzUnterAussage ∧ XLowerHbUnterAussage ∧
    XLowerOhneLBUnterAussage ∧ XLowerPscUnterAussage ∧ XLowerKorrektUnterAussage ∧
    XLowerKorrektAussage ∧ XLowerLitmusAussage ∧ XLowerSbScAussage ∧ XLowerErfuellbarAussage

/-- Everything proved in this lowering module. -/
theorem xlower_bewiesen :
    XLowerAtomarAussage ∧ XLowerKohaerenzUnterAussage ∧ XLowerHbUnterAussage ∧
      XLowerOhneLBUnterAussage ∧ XLowerPscUnterAussage ∧ XLowerKorrektUnterAussage ∧
      XLowerLitmusAussage ∧ XLowerSbScAussage ∧ XLowerErfuellbarAussage :=
  ⟨xlower_atomar, xlower_kohaerenz_unter, xlower_hb_unter, xlower_ohne_lb_unter,
    xlower_psc_unter, xlower_korrekt_unter, xlower_litmus, xlower_sb_sc, xlower_erfuellbar⟩

end Gabbro.Core.Speicher.Litmus.Lowering.X86Tso
