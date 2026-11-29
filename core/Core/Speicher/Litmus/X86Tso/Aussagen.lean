/-
  File:      core/Core/Speicher/Litmus/X86Tso/Aussagen.lean
  Subject:   The single catalogue-facing root of the x86-TSO hardware row. It joins the proved
             allowed and forbidden litmus outcomes and the satisfiability lemma.

  Scope report (x86-TSO, source Owens/Sarkar/Sewell 2009 and Sewell et al. CACM 2010):
  * SB is allowed; MP, LB, IRIW, WRC, 2+2W, CoRR, CoWW and SB with MFENCE are forbidden.
  * MFENCE is the `.zaun` event; a LOCK'd instruction is the `.rmw` event, and both are covered by
    `Graph.barriere`. x86 has no separate acquire/release tier: release/acquire ordering is exactly
    the ordering of ordinary accesses under x86-TSO, so no additional mode or outcome exists. What
    the source leaves free (the time at which a buffered write becomes visible) is not fixed here:
    the predicates quantify over all `Graph`s that meet the axioms.
  * The named premise predicates `reinesSchreiben`/`reinesLesen` exclude an RMW being mistaken for
    a plain write/read; a LOCK'd update is a barrier, not a plain access.
-/
module

public import Core.Speicher.Litmus.X86Tso.Verboten
public import Core.Speicher.Litmus.X86Tso.Kohaerenz
public import Core.Speicher.Litmus.X86Tso.Erfuellbar

@[expose] public section

namespace Gabbro.Core.Speicher

/-- **The x86-TSO hardware row.** Every conjunct is a proved statement over the shared event
    structure of `Core.Speicher`: one allowed outcome, eight forbidden outcomes and the
    non-emptiness of the consistency predicate. -/
def XTsoLitmusAussage : Prop :=
  XTsoSbErlaubtAussage ∧
    XTsoMpVerbotenAussage ∧
    XTsoLbVerbotenAussage ∧
    XTsoIriwVerbotenAussage ∧
    XTsoWrcVerbotenAussage ∧
    XTsoZweiPlusZweiWVerbotenAussage ∧
    XTsoCoRRVerbotenAussage ∧
    XTsoCoWWVerbotenAussage ∧
    XTsoSbFenceVerbotenAussage ∧
    XTsoErfuellbarAussage

theorem xtso_litmus : XTsoLitmusAussage :=
  ⟨xtso_sb_erlaubt, xtso_mp_verboten, xtso_lb_verboten, xtso_iriw_verboten,
    xtso_wrc_verboten, xtso_zwei_plus_zwei_w_verboten, xtso_corr_verboten,
    xtso_coww_verboten, xtso_sb_fence_verboten, xtso_erfuellbar⟩

end Gabbro.Core.Speicher
