/-
  File:      core/Core/Ziel/Korrektheit/Beweise2/ZielNICore.lean
  Subject:   M10 — the noninterference statement over `HardwareCore` runs, proved down to
             its trace obligation. The existence half is discharged by the hardware-core
             comparison run; the public-trace half is exactly the missing obligation for
             core runs (the pinned obligations are stated over full `Vergleich` runs).
-/
module

public import Core.Ziel.Korrektheit.Beweise2.ZielNI
public import Core.Maschine.Schritte.LaeufeCore
public import Core.Beobachtung.Projektion

@[expose] public section

namespace Gabbro.Core.Ziel.Korrektheit

open Gabbro.Core

/-- The frame-level NI statement with `HardwareCore` and `LaeufeCore` runs follows from one
    trace obligation on core comparisons. The added hypothesis is the core analogue of
    `VergleichSpurenAussage`; no environment row is used in the proof below. -/
theorem zielNI_core_aus_spuren (P : Katalog.Plattform) (B : FormBeleg)
    (spuren : ∀ {E : Ast.Semantik.Einheit} {H₁ H₂ : Katalog.Umgebung}
        {ρ₁ ρ₂ : Maschine.Lauf E},
      Maschine.LaeufeCore E H₁ ρ₁ → Maschine.LaeufeCore E H₂ ρ₂ →
      Beobachtung.GleicheNiedrigeUmgebung E H₁ H₂ →
      Beobachtung.NiedrigGleich E ρ₁.start ρ₂.start →
      Beobachtung.GleichePolitik E ρ₁ ρ₂ →
      Beobachtung.NiedrigAequiv E (Beobachtung.NiedrigeBeob E ρ₁)
        (Beobachtung.NiedrigeBeob E ρ₂)) :
    ∀ E H₁ H₂ ρ₁ s₂,
      (R₀ P B).HardwareCore ((R₀ P B).katalog E) H₁ →
      (R₀ P B).HardwareCore ((R₀ P B).katalog E) H₂ →
      ρ₁.1 = E ∧ Maschine.LaeufeCore ρ₁.1 H₁ ρ₁.2 →
      (R₀ P B).GleicheNiedrigeUmgebung E H₁ H₂ →
      (R₀ P B).ZulStart E H₂ s₂ →
      (R₀ P B).NiedrigGleich E ((R₀ P B).start ρ₁) s₂ →
      (∃ ρ₂, ρ₂.1 = E ∧ Maschine.LaeufeCore ρ₂.1 H₂ ρ₂.2 ∧
          (R₀ P B).start ρ₂ = s₂ ∧ (R₀ P B).GleichePolitik E ρ₁ ρ₂) ∧
      ∀ ρ₂, ρ₂.1 = E ∧ Maschine.LaeufeCore ρ₂.1 H₂ ρ₂.2 →
        (R₀ P B).start ρ₂ = s₂ → (R₀ P B).GleichePolitik E ρ₁ ρ₂ →
        (R₀ P B).NiedrigAequiv E ((R₀ P B).NiedrigeBeob E ρ₁)
          ((R₀ P B).NiedrigeBeob E ρ₂) := by
  intro E H₁ H₂ ρ₁ s₂ hw₁ hw₂ links umgebung zul niedrig
  rcases ρ₁ with ⟨E₁, linksLauf⟩
  change E₁ = E ∧ Maschine.LaeufeCore E₁ H₁ linksLauf at links
  have tag : E₁ = E := links.1
  subst E₁
  change Katalog.HardwareCore E.katalog H₁ at hw₁
  change Katalog.HardwareCore E.katalog H₂ at hw₂
  change Beobachtung.GleicheNiedrigeUmgebung E H₁ H₂ at umgebung
  change E.ZulStart H₂ s₂ at zul
  change Beobachtung.NiedrigGleich E linksLauf.start s₂ at niedrig
  obtain ⟨rechts, admitted, start, policy⟩ :=
    Beobachtung.vergleichslauf_core E links.2 hw₂ umgebung zul niedrig
  refine ⟨?_, ?_⟩
  · refine ⟨⟨E, rechts⟩, rfl, admitted, ?_, ?_⟩
    · change rechts.start = s₂
      exact start
    · exact ⟨rfl, rfl, policy⟩
  · intro ρ₂ coreRechts start₂ politik
    rcases ρ₂ with ⟨E₂, rechtsLauf⟩
    change E₂ = E ∧ Maschine.LaeufeCore E₂ H₂ rechtsLauf at coreRechts
    have tag₂ : E₂ = E := coreRechts.1
    subst E₂
    change rechtsLauf.start = s₂ at start₂
    change (E = E ∧ ∃ h : E = E, Beobachtung.GleichePolitik E linksLauf (h ▸ rechtsLauf)) at politik
    obtain ⟨_, htag, gleich⟩ := politik
    cases htag
    change Beobachtung.NiedrigAequiv E (Beobachtung.NiedrigeBeob E linksLauf)
      (Beobachtung.NiedrigeBeob E rechtsLauf)
    exact spuren links.2 coreRechts.2 umgebung (start₂.symm ▸ niedrig) gleich

/-- The lifted frame statement follows from hwcore3's core trace obligation: the earlier theorem already
    quantifies over `HardwareCore` environments and `LaeufeCore` runs, so adding the acceptance premise of
    `Ziel.NI` is the only difference. -/
theorem zielNI_core_fertig (P : Katalog.Plattform) (B : FormBeleg)
    (spuren : ∀ {E : Ast.Semantik.Einheit} {H₁ H₂ : Katalog.Umgebung}
        {ρ₁ ρ₂ : Maschine.Lauf E},
      Maschine.LaeufeCore E H₁ ρ₁ → Maschine.LaeufeCore E H₂ ρ₂ →
      Beobachtung.GleicheNiedrigeUmgebung E H₁ H₂ →
      Beobachtung.NiedrigGleich E ρ₁.start ρ₂.start →
      Beobachtung.GleichePolitik E ρ₁ ρ₂ →
      Beobachtung.NiedrigAequiv E (Beobachtung.NiedrigeBeob E ρ₁)
        (Beobachtung.NiedrigeBeob E ρ₂)) :
    Ziel.NI (R₀ P B) := by
  intro E H₁ H₂ ρ₁ s₂ _ hw₁ hw₂ lauf umgebung zul niedrig
  obtain ⟨exist, spur⟩ :=
    zielNI_core_aus_spuren P B spuren E H₁ H₂ ρ₁ s₂ hw₁ hw₂ lauf umgebung zul niedrig
  rcases exist with ⟨ρ₂, tag₂, kern₂, start, politik⟩
  refine ⟨?_, ?_⟩
  · exact ⟨ρ₂, ⟨tag₂, kern₂⟩, start, politik⟩
  · intro ρ₂ kern₂' start' politik'
    exact spur ρ₂ kern₂' start' politik'

end Gabbro.Core.Ziel.Korrektheit
