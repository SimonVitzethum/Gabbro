module

public import Core.Linken.Aussage
public import Core.Linken.DeckungsSchluss

@[expose] public section

namespace Gabbro.Core.Linken

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Annahme
open Gabbro.Core.Maschine

/-- The written link duties of a plan over its declared data: source origin, unique module and
    export names, a present entry, resolved imports and edges, unique definitions, covered calls
    and exports, compatible assumptions and sealed control flow. The statement names each duty;
    it does not restate the Boolean check `bauplanOk` as a whole. -/
def Linkpflichten (plan : Bauplan) : Prop :=
  plan.module.all Modul.hatQuelle = true ∧
  modulNamenEindeutig plan = true ∧
  exporteEindeutig plan = true ∧
  einstiegVorhanden plan = true ∧
  importeGedeckt plan = true ∧
  abhaengigkeitenOk plan = true ∧
  definitionenEindeutig plan = true ∧
  aufrufeGedeckt plan = true ∧
  exporteDefiniert plan = true ∧
  annahmenKompatibel plan = true ∧
  kontrollflussAbgeschottet plan = true

/-- The content of linker acceptance: a plan links to an accepted unit exactly when its written link
    duties hold, provided the linked program is frame-only, guard-free and has no secret locals.
    The pinned definition-level `LinkAkzeptanzAussage` is `Iff.rfl`; this statement constrains the
    linker through the plan's declared interface and is independent of how `linke` is defined. -/
def LinkAkzeptanzInhaltAussage : Prop :=
  ∀ plan : Bauplan,
    (∀ b ∈ (verknuepfteFragmente plan).code, b.Privat) →
    (∀ b ∈ (verknuepfteFragmente plan).code, ∀ frame, b.guard frame = none) →
    (verknuepfteFragmente plan).hatGeheimeLokale = false →
    ((∃ frag, linke plan = some frag ∧ Akzeptiert (frag.einheit plan.plattform)) ↔
      Linkpflichten plan)

/-- The premises of the content statement hold jointly at the linking example: its linked code is
    frame-only and guard-free without secret locals, the written duties hold, and the linked unit
    is accepted. -/
def LinkAkzeptanzInhaltErfuellbarAussage : Prop :=
  ∃ plan : Bauplan,
    (∀ b ∈ (verknuepfteFragmente plan).code, b.Privat) ∧
    (∀ b ∈ (verknuepfteFragmente plan).code, ∀ frame, b.guard frame = none) ∧
    (verknuepfteFragmente plan).hatGeheimeLokale = false ∧
    Linkpflichten plan ∧
    (∃ frag, linke plan = some frag ∧ Akzeptiert (frag.einheit plan.plattform))

theorem linkAkzeptanzInhalt : LinkAkzeptanzInhaltAussage := by
  intro plan hpriv hguard offen
  constructor
  · rintro ⟨_, hlink, _⟩
    obtain ⟨hok, _⟩ := linke_eq_some hlink
    simpa only [Linkpflichten, bauplanOk, Bool.and_eq_true, and_assoc] using hok
  · intro hpflichten
    have hok : bauplanOk plan = true := by
      simpa only [Linkpflichten, bauplanOk, Bool.and_eq_true, and_assoc] using hpflichten
    have hlink : linke plan = some (verknuepfteFragmente plan) := by
      unfold linke
      rw [if_pos hok]
    refine ⟨verknuepfteFragmente plan, hlink, ?_⟩
    exact linker_akzeptiert_framefrei_ohne_guard plan (verknuepfteFragmente plan)
      hlink hpriv offen hguard

theorem linkAkzeptanzInhalt_erfuellbar : LinkAkzeptanzInhaltErfuellbarAussage := by
  have hok : bauplanOk beispielPlan = true := beispielOk
  refine ⟨beispielPlan, ?_, ?_, ?_, ?_, ?_⟩
  · intro b present
    exact beispielRein b present
  · intro b present frame
    exact beispielGuard b present frame
  · change ((beispielFragment).hatGeheimeLokale = false)
    rfl
  · simpa only [Linkpflichten, bauplanOk, Bool.and_eq_true, and_assoc] using hok
  · exact ⟨beispielFragment, beispielLinke, beispielAkzeptiert⟩

end Gabbro.Core.Linken
