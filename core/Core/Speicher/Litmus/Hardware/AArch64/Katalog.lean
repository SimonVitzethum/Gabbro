/-
  File:      core/Core/Speicher/Litmus/Hardware/AArch64/Katalog.lean
  Subject:   THE AARCH64 HARDWARE-ROW ROOT: one proposition joining every proved litmus statement
             and the satisfiability lemma. This is the single pinned root of the new group; the
             guard covers every AArch64 statement reachable from it.
-/
module

public import Core.Speicher.Litmus.Hardware.AArch64.Erfuellbar
public import Core.Speicher.Litmus.Hardware.AArch64.Iriw
public import Core.Speicher.Litmus.Hardware.AArch64.Kohaerenz
public import Core.Speicher.Litmus.Hardware.AArch64.Lb
public import Core.Speicher.Litmus.Hardware.AArch64.Mp
public import Core.Speicher.Litmus.Hardware.AArch64.Sb
public import Core.Speicher.Litmus.Hardware.AArch64.Wrc
public import Core.Speicher.Litmus.Hardware.AArch64.ZweiPlusZweiW

@[expose] public section

namespace Gabbro.Core.Speicher

/-- **The AArch64 hardware-row statement.** Every allowed outcome is exhibited by a consistent
    execution and every forbidden one is ruled out for all consistent executions. -/
def AArch64KatalogAussage : Prop :=
  SbErlaubtAussage ∧ SbDmbVerbotenAussage ∧ SbArVerbotenAussage ∧
    MpErlaubtAussage ∧ MpDmbVerbotenAussage ∧ MpArVerbotenAussage ∧
    LbErlaubtAussage ∧ LbDatenVerbotenAussage ∧
    IriwErlaubtAussage ∧ IriwDmbVerbotenAussage ∧
    WrcErlaubtAussage ∧ WrcArVerbotenAussage ∧
    Zp2wErlaubtAussage ∧ Zp2wDmbVerbotenAussage ∧
    AArch64CoRrVerbotenAussage ∧ AArch64CoWwVerbotenAussage ∧
    AArch64ErfuellbarAussage

theorem aarch64Katalog : AArch64KatalogAussage :=
  ⟨sb_erlaubt, sb_dmb_verboten, sb_ar_verboten,
    mp_erlaubt, mp_dmb_verboten, mp_ar_verboten,
    lb_erlaubt, lb_daten_verboten,
    iriw_erlaubt, iriw_dmb_verboten,
    wrc_erlaubt, wrc_ar_verboten,
    zp2w_erlaubt, zp2w_dmb_verboten,
    aarch64_co_rr_verboten, aarch64_co_ww_verboten,
    aarch64_erfuellbar⟩

end Gabbro.Core.Speicher
