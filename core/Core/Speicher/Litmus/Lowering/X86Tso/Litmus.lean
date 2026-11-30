/-
  File:      core/Core/Speicher/Litmus/Lowering/X86Tso/Litmus.lean
  Subject:   The litmus outcomes of the lowered program. Store buffering is allowed in `rlx`
             and forbidden with `seq_cst`; message passing and IRIW are forbidden in x86-TSO.
             The forbidden hardware outcomes are those already proved for the hardware row; the
             SC store-buffering statement is proved directly from the inserted barriers.

  Source: Batty et al., "Mathematizing C++ Concurrency" (POPL 2011), the SB/MP/IRIW tests;
  Owens/Sarkar/Sewell 2009 and Sewell et al., CACM 2010 (x86-TSO outcomes).
-/
module

public import Core.Speicher.Litmus.Lowering.X86Tso.Korrekt
public import Core.Speicher.Litmus.X86Tso.Aussagen

@[expose] public section

namespace Gabbro.Core.Speicher.Litmus.Lowering.X86Tso

/-- **Store buffering with `seq_cst` is forbidden after the lowering.** The two `seq_cst` stores
    carry a barrier before their later reads (MFENCE) or are themselves a barrier (XCHG). With
    the external from-read edges of the SB outcome the barriers close a `ghb` cycle. -/
def XLowerSbScAussage : Prop :=
  ¬ ∃ (F E Ort Wert : Type) (H : Graph F Ort Wert) (G : Graph E Ort Wert) (g : F → E),
    Abbildung H G g ∧ G.XtsoKonsistent ∧
      ∃ wx₁ wx₂ r₁ r₂ : F,
        H.schreibt wx₁ ∧ H.schreibt wx₂ ∧ H.liest r₁ ∧ H.liest r₂ ∧ H.po wx₁ r₁ ∧ H.po wx₂ r₂ ∧
        (G.barriere (g wx₁) ∨ ∃ z₁ : E, G.barriere z₁ ∧ G.po (g wx₁) z₁ ∧ G.po z₁ (g r₁)) ∧
        (G.barriere (g wx₂) ∨ ∃ z₂ : E, G.barriere z₂ ∧ G.po (g wx₂) z₂ ∧ G.po z₂ (g r₂)) ∧
        G.rb (g r₁) (g wx₂) ∧ G.extern (g r₁) (g wx₂) ∧
        G.rb (g r₂) (g wx₁) ∧ G.extern (g r₂) (g wx₁)

theorem xlower_sb_sc : XLowerSbScAussage := by
  rintro ⟨F, E, Ort, Wert, H, G, g, A, hk, wx₁, wx₂, r₁, r₂,
    hwx₁, hwx₂, hr₁, hr₂, p₁, p₂, b₁, b₂, rb₁, e₁, rb₂, e₂⟩
  have po₁ : G.po (g wx₁) (g r₁) := (A.po wx₁ r₁).1 p₁
  have po₂ : G.po (g wx₂) (g r₂) := (A.po wx₂ r₂).1 p₂
  have ghb₁ : G.ghb (g wx₁) (g r₁) := by
    rcases b₁ with hb | ⟨z, hz, h₁, h₂⟩
    · exact G.ghb_von_ppo (G.ppo_nach_barriere po₁ hb)
    · exact G.ghb_trans (G.ghb_von_ppo (G.ppo_vor_barriere h₁ hz))
        (G.ghb_von_ppo (G.ppo_nach_barriere h₂ hz))
  have ghb₂ : G.ghb (g wx₂) (g r₂) := by
    rcases b₂ with hb | ⟨z, hz, h₁, h₂⟩
    · exact G.ghb_von_ppo (G.ppo_nach_barriere po₂ hb)
    · exact G.ghb_trans (G.ghb_von_ppo (G.ppo_vor_barriere h₁ hz))
        (G.ghb_von_ppo (G.ppo_nach_barriere h₂ hz))
  exact G.ghb_zyklisch hk (g wx₁)
    (G.ghb_trans (G.ghb_trans (G.ghb_trans ghb₁
      (G.ghb_von_fre (G.fre_von_rb rb₁ e₁))) ghb₂)
      (G.ghb_von_fre (G.fre_von_rb rb₂ e₂)))

/-- **The litmus outcomes of the lowered program.** The allowed SB outcome of `rlx` and the
    forbidden MP/IRIW outcomes are the proved statements of the x86-TSO hardware row; the
    forbidden SC SB outcome is `xlower_sb_sc`. -/
def XLowerLitmusAussage : Prop :=
  XTsoSbErlaubtAussage ∧ XTsoMpVerbotenAussage ∧ XTsoIriwVerbotenAussage ∧ XLowerSbScAussage

theorem xlower_litmus : XLowerLitmusAussage :=
  ⟨xtso_sb_erlaubt, xtso_mp_verboten, xtso_iriw_verboten, xlower_sb_sc⟩

end Gabbro.Core.Speicher.Litmus.Lowering.X86Tso
