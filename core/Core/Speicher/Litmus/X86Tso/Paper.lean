/-
  File:      core/Core/Speicher/Litmus/X86Tso/Paper.lean
  Subject:   The three named litmus tests n5, n6 and n7 of Owens/Sarkar/Sewell 2009 as statements
             over every `XtsoKonsistent` execution. n5 is forbidden by the published model and by
             this model. n6 and n7 are ALLOWED by the published model but REFUSED by this model;
             the two `modell_verboten` theorems below record that divergence as findings, with the
             exact clause responsible (same-location W->R in `Graph.ppo`).
-/
module

public import Core.Speicher.Litmus.X86Tso.Modell

@[expose] public section

namespace Gabbro.Core.Speicher

/-- **n5 (forbidden).** Two plain writes of one location in two contexts, each read by the other
     context's following read: `0:EAX=2 ∧ 1:EBX=1` cannot happen. Either modification order makes
     a same-location programme-order edge meet its own extended coherence order, which
     `kohaerent` refuses. -/
def XTsoN5VerbotenAussage : Prop :=
  ¬ ∃ (E Ort Wert : Type) (G : Graph E Ort Wert), G.XtsoKonsistent ∧
    ∃ wx₁ wx₂ r₁ r₂ : E,
      G.reinesSchreiben wx₁ ∧ G.reinesSchreiben wx₂ ∧
      G.reinesLesen r₁ ∧ G.reinesLesen r₂ ∧
      G.ort wx₁ = G.ort wx₂ ∧ wx₁ ≠ wx₂ ∧
      G.po wx₁ r₁ ∧ G.rf wx₂ r₁ ∧ G.extern wx₂ r₁ ∧
      G.po wx₂ r₂ ∧ G.rf wx₁ r₂ ∧ G.extern wx₁ r₂

theorem xtso_n5_verboten : XTsoN5VerbotenAussage := by
  rintro ⟨E, Ort, Wert, G, hxt, wx₁, wx₂, r₁, r₂,
    hwx₁, hwx₂, hr₁, hr₂, hort, hne, p₁, f₁, e₁, p₂, f₂, e₂⟩
  have ho₁ : G.ort wx₁ = G.ort r₁ := hort.trans (hxt.wf.rf_ort _ _ f₁)
  have ho₂ : G.ort wx₂ = G.ort r₂ := hort.symm.trans (hxt.wf.rf_ort _ _ f₂)
  have hne₁ : r₁ ≠ wx₁ := fun h => hr₁.2 (by rw [h]; exact hwx₁.1)
  have hne₂ : r₂ ≠ wx₂ := fun h => hr₂.2 (by rw [h]; exact hwx₂.1)
  rcases hxt.wf.mo_total wx₁ wx₂ hwx₁.1 hwx₂.1 hort hne with hm | hm
  · have hrb : G.rb r₂ wx₂ := ⟨wx₁, f₂, hm, hne₂⟩
    exact hxt.kohaerent wx₂ r₂ p₂ ho₂ (G.eco_von_rb hrb)
  · have hrb : G.rb r₁ wx₁ := ⟨wx₂, f₁, hm, hne₁⟩
    exact hxt.kohaerent wx₁ r₁ p₁ ho₁ (G.eco_von_rb hrb)

/-! ## Findings: allowed paper outcomes refused by this model -/

/-- **n6 (paper verdict: allowed).** Context 0 writes `x`, reads its own write from the store
     buffer, then reads `y` as 0; context 1 writes `y` then `x`; the final `x` is context 0's
     write. `x86tso.cat` admits this execution (`mo x` puts context 1's buffered write first). -/
def XTsoN6ErlaubtAussage : Prop :=
  ∃ (E Ort Wert : Type) (G : Graph E Ort Wert), G.XtsoKonsistent ∧
    ∃ wx wy rx ry wx₂ : E,
      G.reinesSchreiben wx ∧ G.reinesSchreiben wy ∧ G.reinesSchreiben wx₂ ∧
      G.reinesLesen rx ∧ G.reinesLesen ry ∧
      G.ort wx = G.ort rx ∧ G.ort wy = G.ort ry ∧ G.ort wx = G.ort wx₂ ∧
      G.po wx rx ∧ G.rf wx rx ∧
      G.po rx ry ∧ G.rb ry wy ∧ G.extern ry wy ∧
      G.po wy wx₂ ∧
      G.mo wx₂ wx ∧ G.extern wx₂ wx

/-- **FINDING (n6).** The current model refuses the n6 outcome because `Graph.ppo` keeps the
     same-location write-to-read pair `wx → rx`, closing the global-happens-before cycle
     `wx → rx → ry → wy → wx₂ → wx`. The published model drops every write-to-read pair from
     `ppo` and places same-location coherence in `po-loc | amo | com` instead. -/
theorem xtso_n6_modell_verboten : ¬ XTsoN6ErlaubtAussage := by
  rintro ⟨E, Ort, Wert, G, hxt, wx, wy, rx, ry, wx₂,
    hwx, hwy, hwx₂, hrx, hry, horx, hory, hort₂,
    p₁, f, p₂, rb, he, p₃, hm, he₂⟩
  exact G.ghb_zyklisch hxt wx (G.ghb_trans
    (G.ghb_trans
      (G.ghb_trans
        (G.ghb_trans (G.ghb_von_ppo (G.ppo_von_po p₁ (Or.inl horx)))
          (G.ghb_von_ppo (G.ppo_lesen_lesen p₂ hrx hry)))
        (G.ghb_von_fre (G.fre_von_rb rb he)))
      (G.ghb_von_ppo (G.ppo_schreiben_schreiben p₃ hwy hwx₂)))
    (G.ghb_von_coe (G.coe_von_mo hm he₂)))

/-- **n7 (paper verdict: allowed).** Three contexts: `x:=1; r1=[x]; r2=[y]`, `y:=1; r3=[x]`,
     `r4=[y]; r5=[x]`, with `r1=1, r2=0, r4=1, r5=0` (context 0 forwards from its own buffer,
     both other reads miss context 0's `x`). -/
def XTsoN7ErlaubtAussage : Prop :=
  ∃ (E Ort Wert : Type) (G : Graph E Ort Wert), G.XtsoKonsistent ∧
    ∃ wx wy rx ry rx' ry' rx'',
      G.reinesSchreiben wx ∧ G.reinesSchreiben wy ∧
      G.reinesLesen rx ∧ G.reinesLesen ry ∧ G.reinesLesen rx' ∧
      G.reinesLesen ry' ∧ G.reinesLesen rx'' ∧
      G.ort wx = G.ort rx ∧ G.ort wy = G.ort ry ∧ G.ort wx = G.ort rx' ∧
      G.ort wy = G.ort ry' ∧ G.ort wx = G.ort rx'' ∧
      G.po wx rx ∧ G.rf wx rx ∧
      G.po rx ry ∧ G.rb ry wy ∧ G.extern ry wy ∧
      G.po wy rx' ∧ G.rb rx' wx ∧ G.extern rx' wx ∧
      G.rf wy ry' ∧ G.extern wy ry' ∧
      G.po ry' rx'' ∧ G.rb rx'' wx ∧ G.extern rx'' wx

/-- **FINDING (n7).** Same root cause as n6: the same-location pair `wx → rx` is kept in `ppo`,
     closing `wx → rx → ry → wy → ry' → rx'' → wx`. -/
theorem xtso_n7_modell_verboten : ¬ XTsoN7ErlaubtAussage := by
  rintro ⟨E, Ort, Wert, G, hxt, wx, wy, rx, ry, rx', ry', rx'',
    hwx, hwy, hrx, hry, hrx', hry', hrx'',
    horx, hory, horx', hory', horx'',
    p₁, f, p₂, rb₁, he₁, p₃, rb₂, he₂, f₄, he₄, p₄, rb₃, he₃⟩
  exact G.ghb_zyklisch hxt wx (G.ghb_trans
    (G.ghb_trans
      (G.ghb_trans
        (G.ghb_trans
          (G.ghb_trans (G.ghb_von_ppo (G.ppo_von_po p₁ (Or.inl horx)))
            (G.ghb_von_ppo (G.ppo_lesen_lesen p₂ hrx hry)))
          (G.ghb_von_fre (G.fre_von_rb rb₁ he₁)))
        (G.ghb_von_rfe (G.rfe_von_rf f₄ he₄)))
      (G.ghb_von_ppo (G.ppo_lesen_lesen p₄ hry' hrx'')))
    (G.ghb_von_fre (G.fre_von_rb rb₃ he₃)))

end Gabbro.Core.Speicher
