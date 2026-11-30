/-
  File:      core/Core/Ziel/Korrektheit/Beweise2/NichtinterferenzErfuellbarCore.lean
  Subject:   M10, PERFECT-MODEL §2.1/§2.4 — non-vacuity of the hardware-core NI premise bundle. The bundle
             is satisfiable at the generic unit type; `hardwareCore_strict_lauf` shows separately that a
             row-breaking environment carries a maximal core run.
-/
module

public import Core.Beobachtung.NichtinterferenzErfuellbar
public import Core.Maschine.Schritte.LaeufeCoreNonEmpty

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Annahme.Hosted

/-- The hardware-core NI comparison premises hold jointly at the generic unit type: two low-equal core
    runs of an accepted unit under core environments with the same public policy. -/
def NIKernErfuellbarAussage : Prop :=
  ∃ (E : Modell) (H₁ H₂ : Umgebung) (ρ₁ : Lauf E) (s₂ : AussenStart) (ρ₂ : Lauf E),
    HardwareCore E.katalog H₁ ∧ HardwareCore E.katalog H₂ ∧
    LaeufeCore E H₁ ρ₁ ∧ GleicheNiedrigeUmgebung E H₁ H₂ ∧ E.ZulStart H₂ s₂ ∧
    NiedrigGleich E ρ₁.start s₂ ∧ LaeufeCore E H₂ ρ₂ ∧ ρ₂.start = s₂ ∧ GleichePolitik E ρ₁ ρ₂

theorem niKernErfuellbar : NIKernErfuellbarAussage := by
  obtain ⟨E, H₁, H₂, ρ₁, s₂, ρ₂, _, _, _, _, _, _, _, _, _, r⟩ := ni_erfuellbar
  refine ⟨E, H₁, H₂, ρ₁, s₂, ρ₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Katalog.hardware_to_core r.1
  · exact Katalog.hardware_to_core r.2.1
  · exact r.2.2.1.core
  · exact r.2.2.2.1
  · exact r.2.2.2.2.1
  · exact r.2.2.2.2.2.1
  · exact r.2.2.2.2.2.2.1.core
  · exact r.2.2.2.2.2.2.2.1
  · exact r.2.2.2.2.2.2.2.2.1

end Gabbro.Core.Beobachtung
