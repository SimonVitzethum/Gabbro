/-
  File:      core/Core/Speicher/Litmus/Hardware/AArch64/Kohaerenz.lean
  Subject:   The two coherence outcomes of the AArch64 hardware row (Pulte et al., POPL 2018):
             read-read coherence (CoRR) and write-write coherence (CoWW) are forbidden by the
             internal visibility axiom, acyclic (po-loc | a64ca | rf). Both are generic: no concrete
             graph is assumed.
-/
module

public import Core.Speicher.Litmus.Hardware.AArch64.Relationen

@[expose] public section

namespace Gabbro.Core.Speicher

open Gabbro.Core.Speicher.Graph

/-- **CoRR is forbidden.** Two same-location reads in program order never read their writes in
    the wrong coherence order. -/
def a64AArch64CoRrVerbotenAussage : Prop :=
  ¬ ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (Z : a64Zusatz E),
    G.a64AArch64Konsistent Z ∧ ∃ r₁ r₂ w₁ w₂ : E,
      G.po r₁ r₂ ∧ G.ort r₁ = G.ort r₂ ∧ G.rf w₂ r₁ ∧ G.rf w₁ r₂ ∧ G.mo w₁ w₂

theorem a64aarch64_co_rr_verboten : a64AArch64CoRrVerbotenAussage := by
  rintro ⟨E, Ort, Wert, G, Z, hk, r₁, r₂, w₁, w₂, hpo, hloc, hf₁, hf₂, hmo⟩
  by_cases hne : r₂ = w₂
  · subst w₂
    exact hk.intern r₁ (.tail (.single (Or.inl ⟨hpo, hloc⟩)) (Or.inr (Or.inr hf₁)))
  · have hrb : G.rb r₂ w₂ := ⟨w₁, hf₂, hmo, hne⟩
    exact hk.intern r₁ (.tail (.tail (.single (Or.inl ⟨hpo, hloc⟩))
      (Or.inr (Or.inl (Or.inl hrb)))) (Or.inr (Or.inr hf₁)))

/-- **CoWW is forbidden.** Two same-location writes in program order keep that order in
    modification order. -/
def a64AArch64CoWwVerbotenAussage : Prop :=
  ¬ ∃ (E Ort Wert : Type) (G : Graph E Ort Wert) (Z : a64Zusatz E),
    G.a64AArch64Konsistent Z ∧ ∃ w₁ w₂ : E,
      G.po w₁ w₂ ∧ G.ort w₁ = G.ort w₂ ∧ G.mo w₂ w₁

theorem a64aarch64_co_ww_verboten : a64AArch64CoWwVerbotenAussage := by
  rintro ⟨E, Ort, Wert, G, Z, hk, w₁, w₂, hpo, hloc, hmo⟩
  exact hk.intern w₁ (.tail (.single (Or.inl ⟨hpo, hloc⟩)) (Or.inr (Or.inl (Or.inr hmo))))

end Gabbro.Core.Speicher
