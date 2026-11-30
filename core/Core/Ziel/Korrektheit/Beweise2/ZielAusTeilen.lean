/-
  File:      core/Core/Ziel/Korrektheit/Beweise2/ZielAusTeilen.lean
  Subject:   Composition of the goal theorem GabbroZielForm (R₀ P B) from its proof obligations.

  The same ideal run carries simulation, answer accounting and progress. Progress is
  conditional on fair hardware and reinstatement of preempted live contexts.
-/
module

public import Core.Ziel.Korrektheit.Zusammensetzung
public import Core.Ziel.Korrektheit.Frontend
public import Core.Ziel.Korrektheit.Verfeinerung
public import Core.Ziel.Korrektheit.Beweise.NIAkzeptiert
public import Core.Ziel.Korrektheit.Beweise2.ZielNI
public import Core.Ziel.Korrektheit.Beweise2.VergleichSpurenCore
import Core.Ziel.Korrektheit.Beweise.Zusammensetzung.VergleichSpuren
public import Core.Ziel.Korrektheit.Beweise2.EinheitHerkunft
public import Core.Ziel.Korrektheit.SchrankenAkzeptiert
public import Core.Ziel.Korrektheit.Beweise.Fortschritt.SchedulerEinheit
public import Core.Ziel.Korrektheit.Zugriff
public import Core.Annahme.Annahme
public import Core.Katalog.Erfuellbar
public import Core.Katalog.Rows.HardwareCore.Proofs
public import Core.Katalog.Start
public import Core.Maschine.Start
public import Core.Fortschritt.Saetze
import Core.Ziel.Korrektheit.Beweise.BildGueltig
import Core.Ziel.Korrektheit.Beweise2.ZugriffSchrittExistiert

@[expose] public section

namespace Gabbro.Core.Ziel.Korrektheit

open Gabbro.Core
open Gabbro.Core.Maschine
open Gabbro.Core.Fortschritt

/-- The matching ideal run keeps the implementation environment. Its progress follows
    on hardware-fair histories with crash-free preemption return. -/
theorem fairSim_mitRueckkehr (P : Katalog.Plattform) : FairSimMitRueckkehrAussage P := by
  intro t _ _ H ρ run
  obtain ⟨η, valid, env, sim, _, _, progress⟩ :=
    einheitVon_sim_ziel_fortschritt_absturzfrei zugriffSchrittExistiert P t run
  exact ⟨η, valid, env, sim, fun fair returned => (progress fair returned).1⟩

/-- Every non-vacuity clause of the concrete frame follows from image validity and form coverage. -/
theorem zielAusTeilenNichtLeer (P : Katalog.Plattform) (B : FormBeleg)
    (bildG : BildGueltigAussage P) (formG : FormenGedecktAussage P B) : Ziel.NichtLeer (R₀ P B) := by
  unfold Ziel.NichtLeer
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    exact text_wohlgeformt P a
  · intro a E E' hE hE'
    exact bezeichnet_funktional P Ast.Category.unit a E E' hE hE'
  · intro f
    obtain ⟨a, E, enthaelt, bezeichnet, akzeptiert, realisiert⟩ := formG f
    have h : Annahme.Quelle.Akzeptiert E := by
      obtain ⟨t, _, elaboriert, _⟩ := bezeichnet
      rw [Ast.Semantik.elab_vollstaendig elaboriert] at akzeptiert ⊢
      exact (Annahme.Quelle.akzeptiert_elaboriert_iff P t).mpr akzeptiert
    exact ⟨a, E, enthaelt, bezeichnet, h, realisiert⟩
  · intro E hE
    exact Annahme.akzeptiert_katalog E hE.regeln
  · intro K H hw
    exact Katalog.hardware_to_core hw
  · intro K hK
    exact Katalog.katalog_nichtLeer K hK
  · intro a E hbez hacc H hwH
    obtain ⟨t, _, hElab, hZul⟩ := hbez
    change E = einheitVon P t at hElab
    have img : (einheitVon P t).bild.gueltig (einheitVon P t).katalog.plattform.ziel :=
      bildG t hZul
    subst E
    exact Katalog.zulStart_erfuellbar hwH img
  · intro a E hbez hacc H s hwLauf hw zul fair
    obtain ⟨t, _, hElab, _⟩ := hbez
    change E = einheitVon P t at hElab
    subst E
    obtain ⟨ρ, run, st, hwEq⟩ := fairer_lauf (einheitVon P t) zul fair rfl
    exact ⟨⟨einheitVon P t, ρ⟩, ⟨rfl, run⟩, st, hwEq⟩
  · intro E hacc
    exact ideal_akzeptiert_quellbindung hacc

/-- Every implementation run has one ideal run carrying the hardware-core part of refinement. No environment
    row is used: the run itself already records the full catalogue assumption. -/
theorem zielAusTeilenVerfeinerungKern {P : Katalog.Plattform} (B : FormBeleg)
    (schranken : SchrankenAkzeptiertAussage P) :
      (∀ a E, (R₀ P B).Bezeichnet a E → (R₀ P B).Akzeptiert E →
        ∀ H, (R₀ P B).HardwareCore ((R₀ P B).katalog E) H →
          ∀ ρ, (R₀ P B).Laeufe E H ρ →
          ∃ ι, (R₀ P B).IdealLaeufe E ι ∧
            Ziel.VerfeinertKern (R₀ P B) E H ρ ι) := by
  intro a E hbez hacc H hwH ρ laufR
  obtain ⟨t, _, hElab, hZul⟩ := hbez
  change E = einheitVon P t at hElab
  rcases ρ with ⟨E', ρ'⟩
  change E' = E ∧ Maschine.Laeufe E' H ρ' at laufR
  have run : Maschine.Laeufe E' H ρ' := laufR.2
  have e't : E' = einheitVon P t := laufR.1.trans hElab
  subst E'
  subst E
  obtain ⟨η, valid, _, sim, _⟩ := fairSim_mitRueckkehr P t hZul hacc.regeln H ρ' run
  refine ⟨⟨einheitVon P t, η⟩, ⟨rfl, valid⟩, ?_⟩
  unfold Ziel.VerfeinertKern
  dsimp only [R₀]
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨rfl, ⟨rfl, sim⟩⟩
  · intro k
    exact ⟨rfl, zielFX_akzeptiert P t hacc.regeln H ρ' run k⟩
  · exact ⟨rfl, schranken t hacc.regeln H ρ' run⟩

/-- Every admissible start has a run, and every implementation run has one ideal run carrying the progress
    leg. This is the only refinement theorem that needs the environment rows. -/
theorem zielAusTeilenFortschritt {P : Katalog.Plattform} (B : FormBeleg) :
      (∀ a E, (R₀ P B).Bezeichnet a E → (R₀ P B).Akzeptiert E →
        ∀ H, (R₀ P B).Hardware ((R₀ P B).katalog E) H →
          (∀ s, (R₀ P B).ZulStart E H s →
            ∃ ρ, (R₀ P B).Laeufe E H ρ ∧ (R₀ P B).start ρ = s)
          ∧ (∀ ρ, (R₀ P B).Laeufe E H ρ →
            ∃ ι, (R₀ P B).IdealLaeufe E ι ∧
              Ziel.VerfeinertFortschritt (R₀ P B) E H ρ ι)) := by
  intro a E hbez hacc H hwH
  constructor
  · intro s zul
    obtain ⟨t, _, hElab, _⟩ := hbez
    change E = einheitVon P t at hElab
    subst E
    obtain ⟨ρ, run, st⟩ := lauf_ab_start (einheitVon P t) hwH zul rfl
    exact ⟨⟨einheitVon P t, ρ⟩, ⟨rfl, run⟩, st⟩
  · intro ρ laufR
    obtain ⟨t, _, hElab, hZul⟩ := hbez
    change E = einheitVon P t at hElab
    rcases ρ with ⟨E', ρ'⟩
    change E' = E ∧ Maschine.Laeufe E' H ρ' at laufR
    have run : Maschine.Laeufe E' H ρ' := laufR.2
    have e't : E' = einheitVon P t := laufR.1.trans hElab
    subst E'
    subst E
    obtain ⟨η, valid, _, _, progress⟩ := fairSim_mitRueckkehr P t hZul hacc.regeln H ρ' run
    refine ⟨⟨einheitVon P t, η⟩, ⟨rfl, valid⟩, ?_⟩
    unfold Ziel.VerfeinertFortschritt
    dsimp only [R₀]
    intro fair
    refine ⟨?_, ?_⟩
    · intro c hc
      obtain ⟨_, returned, hEq, hAng⟩ := hc
      cases hEq
      exact progress fair returned c hAng
    · refine ⟨rfl, ?_⟩
      change DeadlockFrei η
      exact deadlockfrei_aus_waechter valid hacc.2.2

/-- The goal over `R₀` follows from the listed proof obligations. -/
theorem zielAusTeilen (P : Katalog.Plattform) (B : FormBeleg) : ZielAusTeilenAussage P B := by
  intro bildG formG _ schranken _
  unfold Ziel.GabbroZielForm
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact zielAusTeilenNichtLeer P B bildG formG
  · exact zielAusTeilenVerfeinerungKern B schranken
  · exact zielAusTeilenFortschritt B
  · exact (zielNI_core_iff_vergleich P B).2 vergleichSpurenCore

end Gabbro.Core.Ziel.Korrektheit
