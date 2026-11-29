/-
  File:      core/Core/Speicher/Litmus/X86Tso/Kohaerenz.lean
  Subject:   The coherence litmus outcomes of x86-TSO as proved impossibility statements over
             every consistent execution: 2+2W, coherence read-read and coherence write-write.
             Same-location program order is preserved (the read sees its own write buffer first)
             and external modification order is globally agreed on (multi-copy atomicity).

  Source: Owens/Sarkar/Sewell 2009; Sewell et al., CACM 2010 (x86-TSO).
-/
module

public import Core.Speicher.Litmus.X86Tso.Verboten

@[expose] public section

namespace Gabbro.Core.Speicher

/-- **2+2W is forbidden in x86-TSO.** Two contexts write two locations in opposite order and each
    observes the other context's first write as the later one (`mo wy₂ wy₁`, `mo wx₂ wx₁`). The
    two preserved write-write program-order steps and the two external modification-order steps
    close a global-happens-before cycle. -/
def XTsoZweiPlusZweiWVerbotenAussage : Prop :=
  ¬ ∃ (E Ort Wert : Type) (G : Graph E Ort Wert), G.XtsoKonsistent ∧
    ∃ wx₁ wy₂ wy₁ wx₂ : E,
      G.reinesSchreiben wx₁ ∧ G.reinesSchreiben wy₂ ∧
      G.reinesSchreiben wy₁ ∧ G.reinesSchreiben wx₂ ∧
      G.po wx₁ wy₂ ∧ G.mo wy₂ wy₁ ∧ G.extern wy₂ wy₁ ∧
      G.po wy₁ wx₂ ∧ G.mo wx₂ wx₁ ∧ G.extern wx₂ wx₁

theorem xtso_zwei_plus_zwei_w_verboten : XTsoZweiPlusZweiWVerbotenAussage := by
  rintro ⟨E, Ort, Wert, G, hxt, wx₁, wy₂, wy₁, wx₂,
    hwx₁, hwy₂, hwy₁, hwx₂, p₁, m₁, e₁, p₂, m₂, e₂⟩
  exact G.ghb_zyklisch hxt wx₁
    (G.ghb_trans
      (G.ghb_trans
        (G.ghb_trans (G.ghb_von_ppo (G.ppo_schreiben_schreiben p₁ hwx₁ hwy₂))
          (G.ghb_von_coe (G.coe_von_mo m₁ e₁)))
        (G.ghb_von_ppo (G.ppo_schreiben_schreiben p₂ hwy₁ hwx₂)))
      (G.ghb_von_coe (G.coe_von_mo m₂ e₂)))

/-- **Coherence read-read is forbidden in x86-TSO.** A plain read `r₂` after a plain read `r₁`
    in one context cannot read a write older than the write `r₁` read. -/
def XTsoCoRRVerbotenAussage : Prop :=
  ¬ ∃ (E Ort Wert : Type) (G : Graph E Ort Wert), G.XtsoKonsistent ∧
    ∃ wx r₁ r₂ : E,
      G.reinesSchreiben wx ∧ G.reinesLesen r₁ ∧ G.reinesLesen r₂ ∧
      G.rf wx r₁ ∧ G.extern wx r₁ ∧
      G.po r₁ r₂ ∧ G.rb r₂ wx ∧ G.extern r₂ wx

theorem xtso_corr_verboten : XTsoCoRRVerbotenAussage := by
  rintro ⟨E, Ort, Wert, G, hxt, wx, r₁, r₂, hwx, hr₁, hr₂, f, e₁, p, r, e₂⟩
  exact G.ghb_zyklisch hxt wx
    (G.ghb_trans
      (G.ghb_trans (G.ghb_von_rfe (G.rfe_von_rf f e₁))
        (G.ghb_von_ppo (G.ppo_lesen_lesen p hr₁ hr₂)))
      (G.ghb_von_fre (G.fre_von_rb r e₂)))

/-- **Coherence write-write is forbidden in x86-TSO.** Two writes of one location in one context
    must be flushed in program order (the FIFO write buffer); modification order cannot reverse
    them. -/
def XTsoCoWWVerbotenAussage : Prop :=
  ¬ ∃ (E Ort Wert : Type) (G : Graph E Ort Wert), G.XtsoKonsistent ∧
    ∃ w₁ w₂ : E,
      G.reinesSchreiben w₁ ∧ G.reinesSchreiben w₂ ∧
      G.po w₁ w₂ ∧ G.ort w₁ = G.ort w₂ ∧ G.mo w₂ w₁

theorem xtso_coww_verboten : XTsoCoWWVerbotenAussage := by
  rintro ⟨E, Ort, Wert, G, hxt, w₁, w₂, h₁, h₂, p, ho, m⟩
  have vorwärts : G.mo w₁ w₂ := hxt.fifo w₁ w₂ p h₁.1 h₂.1 ho
  exact hxt.wf.mo_irrefl w₁ (hxt.wf.mo_trans w₁ w₂ w₁ vorwärts m)

end Gabbro.Core.Speicher
