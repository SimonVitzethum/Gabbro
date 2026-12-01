/-
  File:      core/Core/Target/AArch64/Litmus/Katalog.lean
  Subject:   THE AARCH64 HARDWARE-ROW ROOT: one proposition joining every proved litmus statement
             and the satisfiability lemma. This is the single pinned root of the new group; the
             guard covers every AArch64 statement reachable from it.
-/
module

public import Core.Target.AArch64.Litmus.Erfuellbar
public import Core.Target.AArch64.Litmus.Iriw
public import Core.Target.AArch64.Litmus.Kohaerenz
public import Core.Target.AArch64.Litmus.Lb
public import Core.Target.AArch64.Litmus.Mp
public import Core.Target.AArch64.Litmus.Sb
public import Core.Target.AArch64.Litmus.Wrc
public import Core.Target.AArch64.Litmus.ZweiPlusZweiW

@[expose] public section

namespace Gabbro.Core.Speicher

/-- **The AArch64 hardware-row statement.** Every allowed outcome is exhibited by a consistent
    execution and every forbidden one is ruled out for all consistent executions. -/
def a64AArch64KatalogAussage : Prop :=
  a64SbErlaubtAussage ∧ a64SbDmbVerbotenAussage ∧ a64SbArVerbotenAussage ∧
    a64MpErlaubtAussage ∧ a64MpDmbVerbotenAussage ∧ a64MpArVerbotenAussage ∧
      a64MpCtrlIsbVerbotenAussage ∧ a64MpQVerbotenAussage ∧
    a64LbErlaubtAussage ∧ a64LbDatenVerbotenAussage ∧
    a64IriwErlaubtAussage ∧ a64IriwDmbVerbotenAussage ∧
    a64WrcErlaubtAussage ∧ a64WrcArVerbotenAussage ∧
    a64Zp2wErlaubtAussage ∧ a64Zp2wDmbVerbotenAussage ∧
    a64AArch64CoRrVerbotenAussage ∧ a64AArch64CoWwVerbotenAussage ∧
    a64AArch64ErfuellbarAussage

theorem a64aarch64Katalog : a64AArch64KatalogAussage :=
  ⟨a64sb_erlaubt, a64sb_dmb_verboten, a64sb_ar_verboten,
    a64mp_erlaubt, a64mp_dmb_verboten, a64mp_ar_verboten,
    a64mp_ctrl_isb_verboten, a64mp_q_verboten,
    a64lb_erlaubt, a64lb_daten_verboten,
    a64iriw_erlaubt, a64iriw_dmb_verboten,
    a64wrc_erlaubt, a64wrc_ar_verboten,
    a64zp2w_erlaubt, a64zp2w_dmb_verboten,
    a64aarch64_co_rr_verboten, a64aarch64_co_ww_verboten,
    a64aarch64_erfuellbar⟩

end Gabbro.Core.Speicher
