/-
  File:      core/Core/Fortschritt/OsFair/FairOs.lean
  Subject:   W2 outside-universal — progress fairness from the OS row and the hardware only.

  Fairness comes from the OS row (hosted delivery for the program's own threads) or
  from the hardware (cores, interrupts, persistence, the cycle bound). A scheduler in
  the image (written in Gabbro) is NO axiom: the progress leg is stated over the
  language — every context that may take a step infinitely often in the one run
  (the schedule premise OF THE LEG, bound to that run) makes progress — and the fair
  schedule `fairerZeit` shows that such progress exists as a construction
  (`osFortschritt`), with its joint satisfiability (`osFortschritt_erfuellbar`).
  Any other in-image scheduler's fairness is a theorem about it, or user logic
  (GabbroProve) — never an assumption of the goal.

  `FairOs` is `FairLaeufe` without the environment rows: no mandatory answers and no
  delivery for firmware, devices, foreign callers, guests or network peers
  (`fairLaeufe_zu_fairOs` forgets exactly those fields). The pinned `FairLaeufe`
  is untouched; only the new, weaker structure is a premise of the new leg.
-/
module

public import Core.Maschine.Start
public import Core.Maschine.Schritte.LaeufeCore
public import Core.Katalog.Rows.HardwareCore.Proofs
public import Core.Katalog.Erfuellbar
public import Core.Annahme.Annahme

@[expose] public section

namespace Gabbro.Core.Fortschritt.OsFair

open Gabbro.Core.Katalog
open Gabbro.Core.Maschine

/-- Fair hardware and OS history, without any environment row: cores step, supported
    interrupts are offered, the HOSTED delivery the OS row promises arrives, the
    persistence row and the cycle bound behave. Firmware, device, foreign-caller,
    guest and peer delivery are not required: those parties may never answer. -/
structure FairOs (k : Katalog) (h : Umgebung) (run : HwLauf) : Prop where
  hardware : HardwareCore k h
  politik : run.politik = h.politik
  gueltig : ∀ i, AngebotGueltig k h (run.angebot i) (run.interruptUrsprung i)
  kerne : kerneSchreiten h.kernzahl (fun i => (run.angebot i).core)
  interrupts : ∀ c, c < h.kernzahl → ∀ cut, ∃ i, cut ≤ i ∧ (run.angebot i).interrupt c = true
  osAuslieferung : k.enthaelt (.endpoint .hosted) →
    ∀ cut, ∃ i, cut ≤ i ∧ (run.angebot i).delivery .hosted = true
  medium : k.enthaelt .persistence → ∀ cut, ∃ i, cut ≤ i ∧ (run.angebot i).medium = true
  cycles : ∀ i j, i ≤ j → (run.angebot i).cycles ≤ (run.angebot j).cycles
  zeit : ∀ cut cycles, ∃ i, cut ≤ i ∧ cycles ≤ (run.angebot i).cycles

/-- Every fully fair history is OS-fair: forgetting the environment rows keeps the
    hardware and OS obligations. -/
theorem fairLaeufe_zu_fairOs {k : Katalog} {h : Umgebung} {run : HwLauf}
    (fair : FairLaeufe k h run) : FairOs k h run :=
  { hardware := hardware_to_core fair.hardware
    politik := fair.politik
    gueltig := fair.gueltig
    kerne := fair.kerne
    interrupts := fair.interrupts
    osAuslieferung := fun sel cut => fair.auslieferung .hosted sel cut
    medium := fair.medium
    cycles := fair.cycles
    zeit := fair.zeit }

/-- OS fairness is satisfiable on every well-formed catalogue: the reference history
    carries it. No environment row contributes. -/
theorem fairOs_erfuellbar (k : Katalog) (valid : KatalogWohlgeformt k) :
    ∃ h run, HardwareCore k h ∧ FairOs k h run := by
  refine ⟨Umgebung.referenz k 2 (fun _ _ => AussenSicht.leer),
    Umgebung.referenzLauf k 2 (fun _ _ => AussenSicht.leer), ?_, ?_⟩
  · exact hardware_to_core (Umgebung.referenz_hardware k 2 _ valid (by decide))
  · exact fairLaeufe_zu_fairOs (Umgebung.referenz_fair k 2 _ valid (by decide))

/-- **Progress as a statement over the language**: under the hardware-only premise,
    OS fairness and row-conformant input, every admissible start lifts to a
    scheduler-fair maximal run. The fair schedule is the construction `fairerZeit`;
    no in-image scheduler fairness is assumed. -/
def OsFortschrittAussage : Prop :=
  ∀ {L Ort Wert Raum Lok Grund Bedingung Wahl ι : Type} [DecidableEq L]
    (E : Einheit L Ort Wert Raum Lok Grund Bedingung Wahl ι)
    {h : Umgebung} {s : AussenStart} {hw : HwLauf},
    HardwareCore E.katalog h → E.ZulStart h s → hw.konform E.katalog h →
      FairOs E.katalog h hw → startRegionVoll E.schranken.speicher s = false →
      ∃ ρ, LaeufeCore E h ρ ∧ SchedulerFair E ρ ∧ ρ.start = s ∧ ρ.hw = hw

theorem osFortschritt : OsFortschrittAussage := by
  intro L Ort Wert Raum Lok Grund Bedingung Wahl ι _ E h s hw hardware start konform _ passt
  refine ⟨⟨s, hw, fairerZeit E hw (E.laden s (h.lade E.bild))⟩,
    ⟨hardware, konform, start, fairerZeit_start E hw _, passt⟩,
    fairer_zeit_fair E hw _ s, rfl, rfl⟩

/-- The premises hold jointly: the trivial unit starts from the empty grant on the
    reference history, which is OS-fair. -/
theorem osFortschritt_erfuellbar :
    ∃ (E : Einheit Unit Unit Unit Unit Unit Unit Unit Unit Unit)
      (h : Umgebung) (s : AussenStart) (hw : HwLauf),
      HardwareCore E.katalog h ∧ E.ZulStart h s ∧ hw.konform E.katalog h ∧
        FairOs E.katalog h hw ∧ startRegionVoll E.schranken.speicher s = false := by
  let E := Gabbro.Core.Annahme.trivialeEinheit
  let sicht : Nat → AussenVerlauf → AussenSicht := fun _ _ => AussenSicht.leer
  let h := Umgebung.referenz E.katalog 2 sicht
  let hw := Umgebung.referenzLauf E.katalog 2 sicht
  have valid : KatalogWohlgeformt E.katalog := Plattform.katalog_wohlgeformt .x86_64
  have hwFull : Hardware E.katalog h :=
    Umgebung.referenz_hardware E.katalog 2 sicht valid (by decide)
  have fair : FairLaeufe E.katalog h hw := Umgebung.referenz_fair E.katalog 2 sicht valid (by decide)
  have image : E.bild.gueltig E.katalog.plattform.ziel :=
    ⟨List.Mem.head _, (fun _ _ h => nomatch h), fun _ h => (List.not_mem_nil h).elim⟩
  obtain ⟨s, zul, leer⟩ := zulStart_leer_erfuellbar_core (hardware_to_core hwFull) image
  exact ⟨E, h, s, hw, hardware_to_core hwFull, zul, fair.konform,
    fairLaeufe_zu_fairOs fair, startRegionVoll_leer _ leer⟩

end Gabbro.Core.Fortschritt.OsFair
