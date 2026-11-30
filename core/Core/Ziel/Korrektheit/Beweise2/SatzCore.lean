/-
  File:      core/Core/Ziel/Korrektheit/Beweise2/SatzCore.lean
  Subject:   M10, PERFECT-MODEL §2.4 — the statement-level lift of noninterference to hardware-core
             environments and runs. The earlier full-premise statement is derived from the core one.
-/
module

public import Core.Ziel.Korrektheit.Beweise2.NichtinterferenzCore
public import Core.Beobachtung.Satz

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme

variable {L Ort Wert Raum Lok Grund Bedingung Wahl Form : Type} [DecidableEq L]
variable (E : Einheit L Ort Wert Raum Lok Grund Bedingung Wahl Form)

/-- Low-equal starts agree on the public initial observation under the hardware-only premise. -/
def LaderNIPflichtCore : Prop :=
  ∀ h₁ h₂ s₁ s₂, HardwareCore E.katalog h₁ → HardwareCore E.katalog h₂ →
    E.ZulStart h₁ s₁ → E.ZulStart h₂ s₂ →
    GleicheNiedrigeUmgebung E h₁ h₂ → NiedrigGleich E s₁ s₂ →
    LaderSicht E h₁ s₁ = LaderSicht E h₂ s₂

theorem laderNIPflichtCore_zu_laderNIPflicht (pflicht : LaderNIPflichtCore E) : LaderNIPflicht E := by
  intro h₁ h₂ s₁ s₂ hw₁ hw₂ zul₁ zul₂ umgebung start
  exact pflicht h₁ h₂ s₁ s₂ (Katalog.hardware_to_core hw₁) (Katalog.hardware_to_core hw₂)
    zul₁ zul₂ umgebung start

/-- The initial observation of a hardware-core run includes loader failure as well as public memory. -/
theorem anfangsbeobCore (ρ : Lauf E) (h : Umgebung) (lauf : LaeufeCore E h ρ) (p : Praediktor) :
    NiedrigeBeob E ρ p 0 =
      [match LaderSicht E h ρ.start with
        | none => ladefehlerBeob E ρ.start
        | some inhalt => .anfangsspeicher inhalt] := by
  simp only [NiedrigeBeob, NiedrigeBeob.praefix, lauf.anfang, LaderSicht]
  cases E.laden ρ.start (h.lade E.bild) <;> rfl

/-- The coupling starts from every admitted core comparison, using only the core loader obligation. -/
theorem anfangAusLaderCore (pflicht : LaderNIPflichtCore (E := E)) {h₁ h₂ ρ₁ ρ₂}
    (v : VergleichCore E h₁ h₂ ρ₁ ρ₂) (p : Praediktor) : PraefixAbgedeckt E ρ₁ ρ₂ p 0 := by
  have gleich := pflicht h₁ h₂ ρ₁.start ρ₂.start
    v.links.1 v.rechts.1 v.links.2.2.1 v.rechts.2.2.1 v.umgebung v.start
  unfold PraefixAbgedeckt
  refine ⟨0, ?_⟩
  have fehler := ladefehlerBeob_niedrig v.start
  rw [anfangsbeobCore E ρ₁ h₁ v.links p, anfangsbeobCore E ρ₂ h₂ v.rechts p, gleich, fehler,
    List.take_length]
  exact .cons (.gleich _) .nil

/-- The hardware-core noninterference statement: every core run and every low-equal start has a core
    comparison run under the same policies, and every such run has a related low trace. -/
def NichtinterferentCore : Prop :=
  ∀ h₁ h₂ ρ₁ s₂, HardwareCore E.katalog h₁ → HardwareCore E.katalog h₂ →
    LaeufeCore E h₁ ρ₁ → GleicheNiedrigeUmgebung E h₁ h₂ → E.ZulStart h₂ s₂ →
    NiedrigGleich E ρ₁.start s₂ →
    (∃ ρ₂, LaeufeCore E h₂ ρ₂ ∧ ρ₂.start = s₂ ∧ GleichePolitik E ρ₁ ρ₂) ∧
      ∀ ρ₂, LaeufeCore E h₂ ρ₂ → ρ₂.start = s₂ → GleichePolitik E ρ₁ ρ₂ →
        NiedrigAequiv E (NiedrigeBeob E ρ₁) (NiedrigeBeob E ρ₂)

/-- The earlier full-premise statement follows from the core one: a full run is a core run and a core
    witness under full hardware is a full run. -/
theorem nichtinterferentCore_zu_nichtinterferent (ni : NichtinterferentCore E) : Nichtinterferent E := by
  intro h₁ h₂ ρ₁ s₂ hw₁ hw₂ lauf umgebung zul start
  obtain ⟨⟨ρ₂, kern₂, start₂, politik⟩, spur⟩ :=
    ni h₁ h₂ ρ₁ s₂ (Katalog.hardware_to_core hw₁) (Katalog.hardware_to_core hw₂)
      lauf.core umgebung zul start
  have voll₂ : Laeufe E h₂ ρ₂ :=
    ⟨hw₂, kern₂.2.1, kern₂.2.2.1, kern₂.2.2.2.1, kern₂.2.2.2.2⟩
  refine ⟨⟨ρ₂, voll₂, start₂, politik⟩, ?_⟩
  intro ρ₂ voll₂' start₂' politik'
  exact spur ρ₂ voll₂'.core start₂' politik'

/-- Source acceptance supplies the initialization and form rules for core runs as well. -/
theorem niAkzeptierterEinheitCore (h : Akzeptiert E)
    (start : StartNIPflichtCore (E := E))
    (formen : ∀ f, RegelFluss E f → RegelNIPflichtCore (E := E) f)
    (protokoll : ProtokollNIPflichtCore (E := E))
    (pause : PausenNIPflichtCore (E := E)) : NichtinterferentCore E := by
  have fluss := akzeptiert_fluss h
  have pflichten : NIPflichtenCore (E := E) :=
    ⟨start, fun f => formen f (fluss.2 f), protokoll, pause⟩
  intro _ _ _ _ _ hardware lauf umgebung zul start
  exact niAusPflichtenCore pflichten lauf hardware umgebung zul start

end Gabbro.Core.Beobachtung
