/-
  File:      core/Core/Speicher/Litmus/X86Tso/Verboten.lean
  Subject:   The forbidden x86-TSO litmus outcomes as proved statements over EVERY consistent
             execution: message passing, load buffering, IRIW (multi-copy atomicity), write-read
             causality and store buffering with an MFENCE. Each statement is an impossibility of a
             cycle in `Graph.ghb`; the premise bundles are non-vacuous (see `X86Tso/Erfuellbar.lean`
             and the allowed store-buffering exhibit).

  Source: Owens/Sarkar/Sewell 2009 and Sewell et al., CACM 2010 (x86-TSO). The outcomes are the
  ones the published model forbids; an outcome that TSO allows is not stated here.
-/
module

public import Core.Speicher.Litmus.X86Tso.Modell

@[expose] public section

namespace Gabbro.Core.Speicher

/-- **Message passing is forbidden in x86-TSO.** A plain write `wd` before a plain flag write
    `wf` in one context; a plain read `rf'` of the flag from `wf` in another context, followed by
    a plain read `rd` of the data. Then `rd` cannot read a write older than `wd`. -/
def XTsoMpVerbotenAussage : Prop :=
  ¬ ∃ (E Ort Wert : Type) (G : Graph E Ort Wert), G.XtsoKonsistent ∧
    ∃ wd wf rf' rd : E,
      G.reinesSchreiben wd ∧ G.reinesSchreiben wf ∧ G.reinesLesen rf' ∧ G.reinesLesen rd ∧
      G.po wd wf ∧ G.rf wf rf' ∧ G.extern wf rf' ∧
      G.po rf' rd ∧ G.rb rd wd ∧ G.extern rd wd

theorem xtso_mp_verboten : XTsoMpVerbotenAussage := by
  rintro ⟨E, Ort, Wert, G, hxt, wd, wf, rf', rd,
    hwd, hwf, hrf', hrd, p₁, f, e₁, p₂, r, e₂⟩
  exact G.ghb_zyklisch hxt wd
    (G.ghb_trans
      (G.ghb_trans
        (G.ghb_trans (G.ghb_von_ppo (G.ppo_schreiben_schreiben p₁ hwd hwf))
          (G.ghb_von_rfe (G.rfe_von_rf f e₁)))
        (G.ghb_von_ppo (G.ppo_lesen_lesen p₂ hrf' hrd)))
      (G.ghb_von_fre (G.fre_von_rb r e₂)))

/-- **Load buffering is forbidden in x86-TSO.** A plain read before a plain write in each of two
    contexts, each write being the reads-from source of the other context's read. -/
def XTsoLbVerbotenAussage : Prop :=
  ¬ ∃ (E Ort Wert : Type) (G : Graph E Ort Wert), G.XtsoKonsistent ∧
    ∃ r₁ w₁ r₂ w₂ : E,
      G.reinesLesen r₁ ∧ G.reinesSchreiben w₁ ∧ G.reinesLesen r₂ ∧ G.reinesSchreiben w₂ ∧
      G.po r₁ w₁ ∧ G.rf w₁ r₂ ∧ G.extern w₁ r₂ ∧
      G.po r₂ w₂ ∧ G.rf w₂ r₁ ∧ G.extern w₂ r₁

theorem xtso_lb_verboten : XTsoLbVerbotenAussage := by
  rintro ⟨E, Ort, Wert, G, hxt, r₁, w₁, r₂, w₂,
    hr₁, hw₁, hr₂, hw₂, p₁, f₁, e₁, p₂, f₂, e₂⟩
  exact G.ghb_zyklisch hxt r₁
    (G.ghb_trans
      (G.ghb_trans
        (G.ghb_trans (G.ghb_von_ppo (G.ppo_lesen_schreiben p₁ hr₁ hw₁))
          (G.ghb_von_rfe (G.rfe_von_rf f₁ e₁)))
        (G.ghb_von_ppo (G.ppo_lesen_schreiben p₂ hr₂ hw₂)))
      (G.ghb_von_rfe (G.rfe_von_rf f₂ e₂)))

/-- **IRIW is forbidden in x86-TSO.** Two plain writes of independent locations; two reader
    contexts that each see the first write but miss the second. x86-TSO is multi-copy atomic, so
    all contexts agree on the order of the two writes. -/
def XTsoIriwVerbotenAussage : Prop :=
  ¬ ∃ (E Ort Wert : Type) (G : Graph E Ort Wert), G.XtsoKonsistent ∧
    ∃ wx wy r₁x r₁y r₂y r₂x : E,
      G.reinesSchreiben wx ∧ G.reinesSchreiben wy ∧
      G.reinesLesen r₁x ∧ G.reinesLesen r₁y ∧ G.reinesLesen r₂y ∧ G.reinesLesen r₂x ∧
      G.rf wx r₁x ∧ G.extern wx r₁x ∧
      G.po r₁x r₁y ∧ G.rb r₁y wy ∧ G.extern r₁y wy ∧
      G.rf wy r₂y ∧ G.extern wy r₂y ∧
      G.po r₂y r₂x ∧ G.rb r₂x wx ∧ G.extern r₂x wx

theorem xtso_iriw_verboten : XTsoIriwVerbotenAussage := by
  rintro ⟨E, Ort, Wert, G, hxt, wx, wy, r₁x, r₁y, r₂y, r₂x,
    hwx, hwy, hr₁x, hr₁y, hr₂y, hr₂x, f₁, e₁, p₁, r₁, e₂, f₂, e₃, p₂, r₂, e₄⟩
  exact G.ghb_zyklisch hxt wx
    (G.ghb_trans
      (G.ghb_trans
        (G.ghb_trans
          (G.ghb_trans
            (G.ghb_trans (G.ghb_von_rfe (G.rfe_von_rf f₁ e₁))
              (G.ghb_von_ppo (G.ppo_lesen_lesen p₁ hr₁x hr₁y)))
            (G.ghb_von_fre (G.fre_von_rb r₁ e₂)))
          (G.ghb_von_rfe (G.rfe_von_rf f₂ e₃)))
        (G.ghb_von_ppo (G.ppo_lesen_lesen p₂ hr₂y hr₂x)))
      (G.ghb_von_fre (G.fre_von_rb r₂ e₄)))

/-- **Write-read causality (WRC) is forbidden in x86-TSO.** The third context sees the second
    context's write of `y` but misses the first context's write of `x` it causally depends on. -/
def XTsoWrcVerbotenAussage : Prop :=
  ¬ ∃ (E Ort Wert : Type) (G : Graph E Ort Wert), G.XtsoKonsistent ∧
    ∃ wx wy r₁ r₂ r₃ : E,
      G.reinesSchreiben wx ∧ G.reinesSchreiben wy ∧
      G.reinesLesen r₁ ∧ G.reinesLesen r₂ ∧ G.reinesLesen r₃ ∧
      G.rf wx r₁ ∧ G.extern wx r₁ ∧
      G.po r₁ wy ∧ G.rf wy r₂ ∧ G.extern wy r₂ ∧
      G.po r₂ r₃ ∧ G.rb r₃ wx ∧ G.extern r₃ wx

theorem xtso_wrc_verboten : XTsoWrcVerbotenAussage := by
  rintro ⟨E, Ort, Wert, G, hxt, wx, wy, r₁, r₂, r₃,
    hwx, hwy, hr₁, hr₂, hr₃, f₁, e₁, p₁, f₂, e₂, p₂, r, e₃⟩
  exact G.ghb_zyklisch hxt wx
    (G.ghb_trans
      (G.ghb_trans
        (G.ghb_trans
          (G.ghb_trans (G.ghb_von_rfe (G.rfe_von_rf f₁ e₁))
            (G.ghb_von_ppo (G.ppo_lesen_schreiben p₁ hr₁ hwy)))
          (G.ghb_von_rfe (G.rfe_von_rf f₂ e₂)))
        (G.ghb_von_ppo (G.ppo_lesen_lesen p₂ hr₂ hr₃)))
      (G.ghb_von_fre (G.fre_von_rb r e₃)))

/-- **Store buffering is forbidden once each writer drains its buffer with MFENCE.** Without the
    fences the same outcome is allowed (`XTsoSbErlaubtAussage`); a fence event (`.zaun`) orders
    the write before it and the read after it, closing the cycle. -/
def XTsoSbFenceVerbotenAussage : Prop :=
  ¬ ∃ (E Ort Wert : Type) (G : Graph E Ort Wert), G.XtsoKonsistent ∧
    ∃ wx₁ f₁ r₁ wy₁ f₂ r₂ : E,
      G.reinesSchreiben wx₁ ∧ G.istZaun f₁ ∧ G.reinesLesen r₁ ∧
      G.reinesSchreiben wy₁ ∧ G.istZaun f₂ ∧ G.reinesLesen r₂ ∧
      G.po wx₁ f₁ ∧ G.po f₁ r₁ ∧ G.rb r₁ wy₁ ∧ G.extern r₁ wy₁ ∧
      G.po wy₁ f₂ ∧ G.po f₂ r₂ ∧ G.rb r₂ wx₁ ∧ G.extern r₂ wx₁

theorem xtso_sb_fence_verboten : XTsoSbFenceVerbotenAussage := by
  rintro ⟨E, Ort, Wert, G, hxt, wx₁, f₁, r₁, wy₁, f₂, r₂,
    hwx, hf₁, hr₁, hwy, hf₂, hr₂, p₁, p₁', rb₁, e₁, p₂, p₂', rb₂, e₂⟩
  have hb₁ : G.barriere f₁ := Or.inl hf₁
  have hb₂ : G.barriere f₂ := Or.inl hf₂
  exact G.ghb_zyklisch hxt wx₁
    (G.ghb_trans
      (G.ghb_trans
        (G.ghb_trans
          (G.ghb_trans
            (G.ghb_trans (G.ghb_von_ppo (G.ppo_vor_barriere p₁ hb₁))
              (G.ghb_von_ppo (G.ppo_nach_barriere p₁' hb₁)))
            (G.ghb_von_fre (G.fre_von_rb rb₁ e₁)))
          (G.ghb_von_ppo (G.ppo_vor_barriere p₂ hb₂)))
        (G.ghb_von_ppo (G.ppo_nach_barriere p₂' hb₂)))
      (G.ghb_von_fre (G.fre_von_rb rb₂ e₂)))

end Gabbro.Core.Speicher
