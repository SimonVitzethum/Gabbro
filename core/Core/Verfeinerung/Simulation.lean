module

public import Core.Verfeinerung.Speicherordnung

@[expose] public section

namespace Gabbro.Core.Maschine.I

open Gabbro.Core.Katalog

variable {L Ort Wert Raum Lok Grund Bedingung Wahl F : Type} [DecidableEq L]
variable {E : Einheit L Ort Wert Raum Lok Grund Bedingung Wahl F}

/-- Relate logical completion and every typed blocking reason of the same
    context, in addition to the protocol status and outcome. -/
def FortsetzungsBezug (E : Einheit L Ort Wert Raum Lok Grund Bedingung Wahl F)
    (s i : Zustand L Ort Wert Raum Lok Grund) : Prop :=
  ∀ c, s.status c = i.status c ∧ (E.system.fertig s c ↔ E.system.fertig i c) ∧
    (∀ b, E.system.blockiert s c b ↔ E.system.blockiert i c b)

/-- The local checks required for the whole-run simulation, including concrete
    authority on all admitted prefixes, whether or not their steps are visible. -/
structure SimPflichten (E : Einheit L Ort Wert Raum Lok Grund Bedingung Wahl F) : Prop where
  abgleich : AbgleichPflichten E
  autoritaet : ∀ h ρ, Maschine.Laeufe E h ρ → ∀ t, BerechtigungAmTakt ρ t
  fortsetzung : ∀ s i, Zustandsbezug E s i → FortsetzungsBezug E s i

/-- Whole-run state and step simulation at the M4 interface, using the
    unit's local state relation and checked stutter lengths. The same choices
    and ordered effects are replayed, and concrete authority is checked on
    private steps too. The shared SC order extension is chosen once for the
    run, with a separate order for each crash epoch. -/
def Sim (E : Einheit L Ort Wert Raum Lok Grund Bedingung Wahl F)
    (ρ : Maschine.Lauf E) (η : Lauf E) : Prop :=
  ∃ ordnung, Laufabgleich ρ η ∧ StotterSchranke η ∧
    (let z := ZustandAm E η ⟨0, Or.inl rfl⟩; start E ρ.start = (z.1, .ok z.2)) ∧
    (∀ a b : Maschine.Schnitt E ρ, a.val ≤ b.val →
      (Zeitlauf.schnittBild ρ.zeit η.zeit a).val ≤ (Zeitlauf.schnittBild ρ.zeit η.zeit b).val) ∧
    Function.Surjective (Zeitlauf.schnittBild ρ.zeit η.zeit) ∧
    (∀ t, BerechtigungAmTakt ρ t) ∧
    (∀ t s, ρ.zeit.zustand t = some s → FortsetzungsBezug E s (η.zeit.zustand t)) ∧
    (∀ t s, ρ.zeit.zustand t = some s → SpeicherWahlGleich s.graph (η.zeit.zustand t).graph) ∧
    SCOrdnung ordnung ∧
    (∀ t s, ρ.zeit.zustand t = some s →
      SCOrdnung.Erfasst ordnung s ∧ SCOrdnung.Erfasst ordnung (η.zeit.zustand t)) ∧
    (ρ.zeit.Endlich ↔ η.zeit.Endlich)

variable {h : Umgebung} {ρ : Maschine.Lauf E} {η : Lauf E}

/-- An interval that exceeds the unit's checked length refutes simulation. -/
theorem nicht_sim_bei_stotterueberlauf {c : Kontext} {f : F} {a n : Nat}
    (intervall : Stotterintervall η c f a n)
    (ueberlauf : E.stotterLaenge f < zaehle (fun t => decide (η.belegt t = some c)) a n) :
    ¬ Sim E ρ η := by
  rintro ⟨_, _, bound, _⟩
  exact (Nat.not_lt_of_ge (bound c f a n intervall)) ueberlauf

theorem Laufabgleich.sim (matched : Laufabgleich ρ η) (valid : Laeufe E η)
    (bound : StotterSchranke η) (authority : ∀ t, BerechtigungAmTakt ρ t)
    (continuation : ∀ s i, Zustandsbezug E s i → FortsetzungsBezug E s i) :
    Sim E ρ η := by
  obtain ⟨ordnung, exactOrder, idealOrder⟩ := sc_ordnung_im_lauf valid
  refine ⟨ordnung, matched, bound, matched.anfang valid, ?_, matched.schnitt_deckt, authority,
    ?_, ?_, exactOrder, ?_, matched.endlich valid⟩
  · intro a b ab
    exact η.zeit.letzterSchnitt_monoton ab
  · intro t s loaded
    obtain ⟨z, state, rel⟩ := matched.zustand t
    exact (Option.some.inj (state.symm.trans loaded)) ▸ continuation z _ rel
  · intro t s loaded
    obtain ⟨z, state, order⟩ := matched.speicherwahl t
    exact (Option.some.inj (state.symm.trans loaded)) ▸ order
  · intro t s loaded
    obtain ⟨z, atCut, related⟩ := matched.zustand t
    have eq := Option.some.inj (atCut.symm.trans loaded)
    subst s
    refine ⟨?_, idealOrder t⟩
    have shared := related.1
    change { z with lokal := (η.zeit.zustand t).lokal } = η.zeit.zustand t at shared
    have order := idealOrder t
    rw [← shared] at order
    exact order

/-- The ideal run also accounts for each typed outside arrival at its matched cut. -/
theorem sim_im_lauf_mit_antwortabgleich (pflicht : SimPflichten E) (run : Maschine.Laeufe E h ρ)
    (passt : startRegionVoll E.schranken.speicher ρ.start = false) :
    ∃ η : Lauf E, Laeufe E η ∧ Sim E ρ η ∧ Antwortabgleich ρ η := by
  obtain ⟨η, valid, matched, checked, _⟩ := laufabgleich pflicht.abgleich run passt
  exact ⟨η, valid, matched.sim valid (pflicht.abgleich.schranke h ρ η run matched checked)
    (pflicht.autoritaet h ρ run) pflicht.fortsetzung, matched.antwortabgleich valid⟩

theorem sim_im_lauf (pflicht : SimPflichten E) (run : Maschine.Laeufe E h ρ)
    (passt : startRegionVoll E.schranken.speicher ρ.start = false) :
    ∃ η : Lauf E, Laeufe E η ∧ Sim E ρ η := by
  obtain ⟨η, valid, sim, _⟩ := sim_im_lauf_mit_antwortabgleich pflicht run passt
  exact ⟨η, valid, sim⟩

/-- Refinement compares a refused start at the original hardware history and gives
    that branch no machine states or executed events. -/
def GesamtSim (E : Einheit L Ort Wert Raum Lok Grund Bedingung Wahl F) (ρ : Maschine.Lauf E) :
    Gesamtlauf E → Prop
  | .ausfuehrung η => Sim E ρ η
  | .regionVoll s h hw =>
      s = ρ.start ∧ hw = ρ.hw ∧ Maschine.Laeufe E h ρ ∧
        (start E s).2 = .error .regionVoll ∧
        (∀ t, ρ.zeit.zustand t = none ∧ ρ.zeit.spur t = none)

theorem sim_gesamt_im_lauf (pflicht : SimPflichten E) (run : Maschine.Laeufe E h ρ) :
    ∃ η : Gesamtlauf E, GesamtLaeufe E η ∧ GesamtSim E ρ η := by
  cases voll : startRegionVoll E.schranken.speicher ρ.start with
  | false =>
    obtain ⟨η, valid, sim⟩ := sim_im_lauf pflicht run voll
    exact ⟨.ausfuehrung η, valid, sim⟩
  | true =>
    have refused := start_regionVoll E voll
    have load := pflicht.abgleich.laden h ρ.start run.1 run.2.2.1
    rw [refused] at load
    have empty := ladefehler_leer E ρ (run.2.2.2.trans load)
    exact ⟨.regionVoll ρ.start h ρ.hw, ⟨run.1, run.2.1, run.2.2.1, refused⟩,
      ⟨rfl, rfl, run, refused, empty⟩⟩

end Gabbro.Core.Maschine.I
