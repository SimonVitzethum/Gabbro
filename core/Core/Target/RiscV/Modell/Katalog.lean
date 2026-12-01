/-
  File:      core/Core/Target/RiscV/Modell/Katalog.lean
  Subject:   The RVWMO hardware-row catalogue root: one pinned proposition joining every proved
             allowed and forbidden outcome and the non-degeneracy lemma of the consistency
             predicate. Every group statement is proved in its own module; this root is the single
             pin root for them.
-/
module

public import Core.Target.RiscV.Modell.Erlaubt2
public import Core.Target.RiscV.Modell.Erlaubt3

@[expose] public section

namespace Gabbro.Core.Katalog.Rows.RiscV

/-- **The RVWMO catalogue statement:** every proved litmus outcome and the satisfiability lemma,
    joined by conjunction. -/
def RiscVKatalogAussage : Prop :=
  RvwmoErfuellbarAussage ∧
  SbVerbotenAussage ∧ SbErlaubtAussage ∧
  MpVerbotenAussage ∧ MpErlaubtAussage ∧
  LbVerbotenAussage ∧ LbErlaubtAussage ∧
  IriwVerbotenAussage ∧ IriwErlaubtAussage ∧
  WrcVerbotenAussage ∧ WrcErlaubtAussage ∧
  ZweiPlusZweiWVerbotenAussage ∧ ZweiPlusZweiWErlaubtAussage ∧
  CoRRVerbotenAussage ∧ CoWWVerbotenAussage ∧
  CoRRErlaubtAussage ∧ CoWWErlaubtAussage

/-- The catalogue holds: all conjuncts are the proved statements of the row. -/
theorem riscVKatalog : RiscVKatalogAussage := by
  exact ⟨rvwmo_erfuellbar,
    sb_verboten, sb_erlaubt,
    mp_verboten, mp_erlaubt,
    lb_verboten, lb_erlaubt,
    iriw_verboten, iriw_erlaubt,
    wrc_verboten, wrc_erlaubt,
    zwei_plus_zwei_w_verboten, zwei_plus_zwei_w_erlaubt,
    coRR_verboten, coWW_verboten,
    co_erlaubt.1, co_erlaubt.2⟩

end Gabbro.Core.Katalog.Rows.RiscV
