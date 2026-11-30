/-
  File:      core/Core/Ziel/Korrektheit/Beweise2/NichtinterferenzCore.lean
  Subject:   M10, PERFECT-MODEL §2.4 — the noninterference chain over hardware-core runs. The public trace
             of every core comparison follows from local obligations whose premise is `VergleichCore`; the
             earlier full-premise chain is derived from it by wrapping full runs and hardware.
-/
module

public import Core.Beobachtung.Nichtinterferenz
public import Core.Beobachtung.Projektion

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine

variable {L Ort Wert Raum Lok Grund Bedingung Wahl Form : Type} [DecidableEq L]
variable {E : Einheit L Ort Wert Raum Lok Grund Bedingung Wahl Form}

/-- One finite public prefix of a core comparison is matched by the other core run. -/
def StartNIPflichtCore : Prop :=
  ∀ {h₁ h₂ ρ₁ ρ₂}, VergleichCore E h₁ h₂ ρ₁ ρ₂ → ∀ predictor, Kopplung E ρ₁ ρ₂ predictor 0 0

/-- An idle left cut of a core comparison keeps the coupling. -/
def PausenNIPflichtCore : Prop :=
  ∀ {h₁ h₂ ρ₁ ρ₂}, VergleichCore E h₁ h₂ ρ₁ ρ₂ → ∀ predictor t,
    ρ₁.zeit.spur t = none → Kopplung E ρ₁ ρ₂ predictor t t → Kopplung E ρ₁ ρ₂ predictor (t + 1) (t + 1)

/-- A non-form protocol step of a core comparison keeps the coupling. -/
def ProtokollNIPflichtCore : Prop :=
  ∀ {h₁ h₂ ρ₁ ρ₂}, VergleichCore E h₁ h₂ ρ₁ ρ₂ → ∀ predictor t w spur,
    ρ₁.zeit.spur t = some (w, spur) → ProtokollWahl w →
    Kopplung E ρ₁ ρ₂ predictor t t → Kopplung E ρ₁ ρ₂ predictor (t + 1) (t + 1)

/-- One source form of a core comparison keeps the coupling. -/
def RegelNIPflichtCore (f : Form) : Prop :=
  ∀ {h₁ h₂ ρ₁ ρ₂}, VergleichCore E h₁ h₂ ρ₁ ρ₂ → ∀ predictor t c w spur vor,
    ρ₁.zeit.zustand t = some vor → E.system.kopf vor c = some f →
    ρ₁.zeit.spur t = some (.kontext c w, spur) →
    Kopplung E ρ₁ ρ₂ predictor t t → Kopplung E ρ₁ ρ₂ predictor (t + 1) (t + 1)

/-- The local obligations for two hardware-core runs to have related low traces. -/
structure NIPflichtenCore : Prop where
  start : StartNIPflichtCore (E := E)
  regel : ∀ f, RegelNIPflichtCore (E := E) f
  protokoll : ProtokollNIPflichtCore (E := E)
  pause : PausenNIPflichtCore (E := E)

/-- Core obligations serve the full-premise chain: a full comparison is a core comparison. -/
theorem nipflichtenCore_zu_nipflichten (pflicht : NIPflichtenCore (E := E)) : NIPflichten E := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h₁ h₂ ρ₁ ρ₂ v
    exact pflicht.start v.core
  · intro f h₁ h₂ ρ₁ ρ₂ v
    exact pflicht.regel f v.core
  · intro h₁ h₂ ρ₁ ρ₂ v
    exact pflicht.protokoll v.core
  · intro h₁ h₂ ρ₁ ρ₂ v
    exact pflicht.pause v.core

private theorem anfangUndSchritteCore (pflicht : NIPflichtenCore (E := E)) {h₁ h₂ ρ₁ ρ₂}
    (vergleich : VergleichCore E h₁ h₂ ρ₁ ρ₂) (predictor : Praediktor) (t : Nat) :
    Kopplung E ρ₁ ρ₂ predictor t t := by
  induction t with
  | zero => exact pflicht.start vergleich predictor
  | succ t gekoppelt =>
    cases tick : ρ₁.zeit.spur t with
    | none => exact pflicht.pause vergleich predictor t tick gekoppelt
    | some label =>
      rcases label with ⟨w, spur⟩
      cases w with
      | antwort _ | interrupt _ | absturz | iommu _ _ =>
        exact pflicht.protokoll vergleich predictor t _ spur tick trivial gekoppelt
      | kontext c w =>
        have recorded := ρ₁.zeit.takt t
        rw [tick] at recorded
        generalize vorEq : ρ₁.zeit.zustand t = vor at recorded
        generalize ρ₁.zeit.zustand (t + 1) = nach at recorded
        cases recorded with
        | wartet impossible _ _ => cases impossible
        | schritt mark transition =>
          cases mark
          cases transition with
          | schritt step =>
            cases step with
            | kontext _ _ regel _ =>
              obtain ⟨f, kopf, _⟩ := regel
              exact pflicht.regel f vergleich predictor t c w spur _ vorEq kopf tick gekoppelt

private theorem EreignisAequivCore.umkehren {a b : NiedrigesEreignis Ort Wert Grund Form}
    {d : Nat → Option (Freigabe Wert)} (h : EreignisAequiv d a b) : EreignisAequiv d b a := by
  cases h with
  | gleich _ => exact .gleich _
  | freigabe c id a b g d h => exact .freigabe c id b a g d h.symm

private theorem relationCoreUmkehren {a b : List (NiedrigesEreignis Ort Wert Grund Form)}
    {d : Nat → Option (Freigabe Wert)} (h : List.Forall₂ (EreignisAequiv d) a b) :
    List.Forall₂ (EreignisAequiv d) b a := by
  induction h with
  | nil => exact .nil
  | cons h _ ih => exact .cons (EreignisAequivCore.umkehren h) ih

/-- The low traces of every admitted hardware-core comparison are related. -/
theorem niSpurAusPflichtenCore (pflicht : NIPflichtenCore (E := E)) {h₁ h₂ ρ₁ ρ₂}
    (vergleich : VergleichCore E h₁ h₂ ρ₁ ρ₂) :
    NiedrigAequiv E (NiedrigeBeob E ρ₁) (NiedrigeBeob E ρ₂) := by
  refine fun p => ⟨fun t => kopplung_prefix (anfangUndSchritteCore pflicht vergleich p t), fun u => ?_⟩
  obtain ⟨t, h⟩ := kopplung_prefix (anfangUndSchritteCore pflicht vergleich.symm p u)
  exact ⟨t, relationCoreUmkehren h⟩

/-- The earlier trace conclusion follows from the core one at every full comparison. -/
theorem niSpurCoreZuNiSpur (pflicht : NIPflichtenCore (E := E)) {h₁ h₂ ρ₁ ρ₂}
    (vergleich : Vergleich E h₁ h₂ ρ₁ ρ₂) :
    NiedrigAequiv E (NiedrigeBeob E ρ₁) (NiedrigeBeob E ρ₂) :=
  niSpurAusPflichtenCore pflicht vergleich.core

/-- Both NI conclusions over an admitted hardware-core comparison start: existence is discharged by the
    core comparison run, public-trace preservation by the local obligations. -/
theorem niAusPflichtenCore (pflicht : NIPflichtenCore (E := E)) {h₁ h₂ ρ₁ s₂}
    (run : LaeufeCore E h₁ ρ₁) (hardware : HardwareCore E.katalog h₂)
    (umgebung : GleicheNiedrigeUmgebung E h₁ h₂) (zul : E.ZulStart h₂ s₂)
    (start : NiedrigGleich E ρ₁.start s₂) :
    (∃ ρ₂, LaeufeCore E h₂ ρ₂ ∧ ρ₂.start = s₂ ∧ GleichePolitik E ρ₁ ρ₂) ∧
    ∀ ρ₂, LaeufeCore E h₂ ρ₂ → ρ₂.start = s₂ → GleichePolitik E ρ₁ ρ₂ →
      NiedrigAequiv E (NiedrigeBeob E ρ₁) (NiedrigeBeob E ρ₂) :=
  ⟨vergleichslauf_core E run hardware umgebung zul start, fun ρ₂ run₂ start₂ politik =>
    niSpurAusPflichtenCore pflicht ⟨run, run₂, umgebung, start₂.symm ▸ start, politik⟩⟩

/-- The earlier full-premise NI conclusion follows from the core one; a core witness under full hardware
    is a full run. -/
theorem niAusPflichtenCoreZuNiAusPflichten (pflicht : NIPflichtenCore (E := E)) {h₁ h₂ ρ₁ s₂}
    (run : Laeufe E h₁ ρ₁) (hardware : Hardware E.katalog h₂)
    (umgebung : GleicheNiedrigeUmgebung E h₁ h₂) (zul : E.ZulStart h₂ s₂)
    (start : NiedrigGleich E ρ₁.start s₂) :
    (∃ ρ₂, Laeufe E h₂ ρ₂ ∧ ρ₂.start = s₂ ∧ GleichePolitik E ρ₁ ρ₂) ∧
    ∀ ρ₂, Laeufe E h₂ ρ₂ → ρ₂.start = s₂ → GleichePolitik E ρ₁ ρ₂ →
      NiedrigAequiv E (NiedrigeBeob E ρ₁) (NiedrigeBeob E ρ₂) := by
  obtain ⟨⟨ρ₂, kern₂, start₂, politik⟩, spur⟩ :=
    niAusPflichtenCore pflicht run.core (Katalog.hardware_to_core hardware) umgebung zul start
  have voll₂ : Laeufe E h₂ ρ₂ :=
    ⟨hardware, kern₂.2.1, kern₂.2.2.1, kern₂.2.2.2.1, kern₂.2.2.2.2⟩
  refine ⟨⟨ρ₂, voll₂, start₂, politik⟩, ?_⟩
  intro ρ₂ voll₂' start₂' politik'
  exact spur ρ₂ voll₂'.core start₂' politik'

end Gabbro.Core.Beobachtung
