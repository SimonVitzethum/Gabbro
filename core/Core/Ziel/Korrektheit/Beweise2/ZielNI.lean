module

public import Core.Ziel.Korrektheit.Instanz
public import Core.Beobachtung.Satz
public import Core.Beobachtung.Projektion

@[expose] public section

namespace Gabbro.Core.Ziel.Korrektheit

open Gabbro.Core

/-- The comparison run required by the existential half of the earlier full-premise NI statement.
    The concrete machine preserves the requested start and total public policy. -/
theorem zielNI_vergleichslauf (P : Katalog.Plattform) (B : FormBeleg)
    {E : (R₀ P B).Einheit} {H₁ H₂ : (R₀ P B).Umgebung}
    {ρ₁ : (R₀ P B).Lauf} {s₂ : (R₀ P B).Start}
    (lauf : (R₀ P B).Laeufe E H₁ ρ₁)
    (hardware : (R₀ P B).Hardware ((R₀ P B).katalog E) H₂)
    (umgebung : (R₀ P B).GleicheNiedrigeUmgebung E H₁ H₂)
    (zul : (R₀ P B).ZulStart E H₂ s₂)
    (niedrig : (R₀ P B).NiedrigGleich E ((R₀ P B).start ρ₁) s₂) :
    ∃ ρ₂, (R₀ P B).Laeufe E H₂ ρ₂ ∧ (R₀ P B).start ρ₂ = s₂ ∧
      (R₀ P B).GleichePolitik E ρ₁ ρ₂ := by
  rcases ρ₁ with ⟨E₁, links⟩
  have tag : E₁ = E := lauf.1
  subst E₁
  obtain ⟨rechts, admitted, start, policy⟩ :=
    Beobachtung.vergleichslauf E lauf.2 hardware umgebung zul niedrig
  exact ⟨⟨E, rechts⟩, ⟨rfl, admitted⟩, start, ⟨rfl, rfl, policy⟩⟩

/-- The comparison run required by the existential half of the hardware-core NI statement.
    No environment row is used: the run's own schedule is reused with the right environment's policy. -/
theorem zielNI_vergleichslauf_core (P : Katalog.Plattform) (B : FormBeleg)
    {E : (R₀ P B).Einheit} {H₁ H₂ : (R₀ P B).Umgebung}
    {ρ₁ : (R₀ P B).Lauf} {s₂ : (R₀ P B).Start}
    (lauf : (R₀ P B).LaeufeCore E H₁ ρ₁)
    (hardware : (R₀ P B).HardwareCore ((R₀ P B).katalog E) H₂)
    (umgebung : (R₀ P B).GleicheNiedrigeUmgebung E H₁ H₂)
    (zul : (R₀ P B).ZulStart E H₂ s₂)
    (niedrig : (R₀ P B).NiedrigGleich E ((R₀ P B).start ρ₁) s₂) :
    ∃ ρ₂, (R₀ P B).LaeufeCore E H₂ ρ₂ ∧ (R₀ P B).start ρ₂ = s₂ ∧
      (R₀ P B).GleichePolitik E ρ₁ ρ₂ := by
  rcases ρ₁ with ⟨E₁, links⟩
  have tag : E₁ = E := lauf.1
  subst E₁
  obtain ⟨rechts, admitted, start, policy⟩ :=
    Beobachtung.vergleichslauf_core E lauf.2 hardware umgebung zul niedrig
  exact ⟨⟨E, rechts⟩, ⟨rfl, admitted⟩, start, ⟨rfl, rfl, policy⟩⟩

/-- The low traces of every admitted comparison of every accepted unit agree up to release. -/
def VergleichSpurenAussage : Prop :=
  ∀ (E : Ast.Semantik.Einheit), Annahme.Quelle.Akzeptiert E →
    ∀ {H₁ H₂ : Katalog.Umgebung} {ρ₁ ρ₂ : Maschine.Lauf E},
      Beobachtung.Vergleich E H₁ H₂ ρ₁ ρ₂ →
      Beobachtung.NiedrigAequiv E (Beobachtung.NiedrigeBeob E ρ₁) (Beobachtung.NiedrigeBeob E ρ₂)

/-- The low traces of every admitted hardware-core comparison of every accepted unit agree up to release.
    This is the stronger obligation: it covers comparisons whose environment party breaks a row. -/
def VergleichCoreSpurenAussage : Prop :=
  ∀ (E : Ast.Semantik.Einheit), Annahme.Quelle.Akzeptiert E →
    ∀ {H₁ H₂ : Katalog.Umgebung} {ρ₁ ρ₂ : Maschine.Lauf E},
      Beobachtung.VergleichCore E H₁ H₂ ρ₁ ρ₂ →
      Beobachtung.NiedrigAequiv E (Beobachtung.NiedrigeBeob E ρ₁) (Beobachtung.NiedrigeBeob E ρ₂)

/-- The core trace obligation implies the earlier full one: a full comparison is a core comparison. -/
theorem vergleichCoreSpuren_zu_vergleichSpuren (spuren : VergleichCoreSpurenAussage) :
    VergleichSpurenAussage := by
  intro E akzeptiert H₁ H₂ ρ₁ ρ₂ vergleich
  exact spuren E akzeptiert vergleich.core

/-- Over the concrete frame, the earlier full-premise NI is equivalent to the full trace obligation. -/
theorem zielNI_iff_vergleich (P : Katalog.Plattform) (B : FormBeleg) :
    Ziel.NIAlt (R₀ P B) ↔ VergleichSpurenAussage := by
  constructor
  · intro ni E akzeptiert H₁ H₂ links rechts vergleich
    have result := ni E H₁ H₂ ⟨E, links⟩ rechts.start akzeptiert
      vergleich.links.1 vergleich.rechts.1 ⟨rfl, vergleich.links⟩ vergleich.umgebung
      vergleich.rechts.2.2.1 vergleich.start
    exact result.2 ⟨E, rechts⟩ ⟨rfl, vergleich.rechts⟩ rfl ⟨rfl, rfl, vergleich.politik⟩
  · intro vergleichsbeweis E H₁ H₂ ρ₁ s₂ akzeptiert _ hardware links umgebung zul niedrig
    refine ⟨zielNI_vergleichslauf P B links hardware umgebung zul niedrig, ?_⟩
    intro ρ₂ rechts start politik
    rcases ρ₁ with ⟨E₁, linksLauf⟩
    rcases ρ₂ with ⟨E₂, rechtsLauf⟩
    have tag₁ : E₁ = E := links.1
    have tag₂ : E₂ = E := rechts.1
    subst E₁
    subst E₂
    change rechtsLauf.start = s₂ at start
    rw [← start] at niedrig
    obtain ⟨_, tag, gleich⟩ := politik
    cases tag
    exact vergleichsbeweis E akzeptiert ⟨links.2, rechts.2, umgebung, niedrig, gleich⟩

/-- Over the concrete frame, the hardware-core NI is equivalent to the core trace obligation.
    Existence is discharged by `zielNI_vergleichslauf_core`. -/
theorem zielNI_core_iff_vergleich (P : Katalog.Plattform) (B : FormBeleg) :
    Ziel.NI (R₀ P B) ↔ VergleichCoreSpurenAussage := by
  constructor
  · intro ni E akzeptiert H₁ H₂ links rechts vergleich
    have result := ni E H₁ H₂ ⟨E, links⟩ rechts.start akzeptiert
      vergleich.links.1 vergleich.rechts.1 ⟨rfl, vergleich.links⟩ vergleich.umgebung
      vergleich.rechts.2.2.1 vergleich.start
    exact result.2 ⟨E, rechts⟩ ⟨rfl, vergleich.rechts⟩ rfl ⟨rfl, rfl, vergleich.politik⟩
  · intro vergleichsbeweis E H₁ H₂ ρ₁ s₂ akzeptiert _ hardware links umgebung zul niedrig
    refine ⟨zielNI_vergleichslauf_core P B links hardware umgebung zul niedrig, ?_⟩
    intro ρ₂ rechts start politik
    rcases ρ₁ with ⟨E₁, linksLauf⟩
    rcases ρ₂ with ⟨E₂, rechtsLauf⟩
    have tag₁ : E₁ = E := links.1
    have tag₂ : E₂ = E := rechts.1
    subst E₁
    subst E₂
    change rechtsLauf.start = s₂ at start
    rw [← start] at niedrig
    obtain ⟨_, tag, gleich⟩ := politik
    cases tag
    exact vergleichsbeweis E akzeptiert ⟨links.2, rechts.2, umgebung, niedrig, gleich⟩

/-- The core NI is stronger than the earlier full-premise one. -/
theorem zielNI_core_zu_NIAlt (P : Katalog.Plattform) (B : FormBeleg) :
    Ziel.NI (R₀ P B) → Ziel.NIAlt (R₀ P B) := by
  intro ni E H₁ H₂ ρ₁ s₂ akzeptiert hw₁ hw₂ lauf umgebung zul niedrig
  have kern := ni E H₁ H₂ ρ₁ s₂ akzeptiert (Katalog.hardware_to_core hw₁)
    (Katalog.hardware_to_core hw₂) ⟨lauf.1, lauf.2.core⟩ umgebung zul niedrig
  rcases kern.1 with ⟨ρ₂, kernLauf, start, politik⟩
  rcases ρ₂ with ⟨E₂, rechts⟩
  change E₂ = E ∧ Maschine.LaeufeCore E₂ H₂ rechts at kernLauf
  have tag : E₂ = E := kernLauf.1
  subst E₂
  have vollLauf : Maschine.Laeufe E H₂ rechts :=
    ⟨hw₂, kernLauf.2.2.1, kernLauf.2.2.2.1, kernLauf.2.2.2.2.1, kernLauf.2.2.2.2.2⟩
  refine ⟨⟨⟨E, rechts⟩, ⟨rfl, vollLauf⟩, start, politik⟩, ?_⟩
  intro ρ₂ voll₂ start₂ politik₂
  exact kern.2 ρ₂ ⟨voll₂.1, voll₂.2.core⟩ start₂ politik₂

end Gabbro.Core.Ziel.Korrektheit
