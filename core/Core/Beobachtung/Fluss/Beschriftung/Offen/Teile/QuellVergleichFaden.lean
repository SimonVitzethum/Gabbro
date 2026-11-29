/-
  File:      core/Core/Beobachtung/Fluss/Beschriftung/Offen/Teile/QuellVergleichFaden.lean
  Subject:   THE RUN-LEVEL PRESERVATION OF ONE SOURCE THREAD-LIFECYCLE INSTRUCTION. A coupled
             left step with a lifecycle head forces the right run to take the same context step;
             the lifecycle plan records no memory event, the protocol action records no outside
             event, and the flow rule makes the post-states and the appended end observations
             agree. The acting frame is public when the fragment declares no secret local, so
             the new thread number, the joined outcome and the switched core agree on both sides.
-/
module

public import Core.Beobachtung.Fluss.Beschriftung.Offen.QuellVergleich
public import Core.Beobachtung.Fluss.Beweise.Zugriff.Hilfen
public import Core.Ast.Semantik.Runtime.Klasse.Beweise.Faden

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine
open Ast.Semantik (Fragment Befehl Zustand Plan)

/-- The lifecycle plan of a form emits no memory label, no footprint and no outside action. -/
private theorem faden_plan_leer {p : Fragment} {platform : Plattform} {z : Ast.Semantik.Fadenform}
    {c : Kontext} {s : Zustand} {w : PUnit} {plan : Plan} {u : Zustand}
    (step : FormSchritt (p.einheit platform) (Befehl.faden z) c s w plan u) :
    plan.lesen = [] ∧ plan.fuss = [] ∧ plan.aktion.Still := by
  have hk : (Befehl.form (Befehl.faden z)).Lebenszyklus := by
    cases z <;> simp only [Befehl.form, Befehl.klasse, Ast.Semantik.Fadenform.klasse,
      Ast.Semantik.Schrittform.Lebenszyklus, reduceCtorEq, or_true, true_or]
  have ideal : Ast.Semantik.Befehl.ideal (Befehl.faden z) c s w [plan] u := step.2
  obtain ⟨_, facts⟩ := Ast.Semantik.Schrittform.lebenszyklus_ideal (w := w) hk ideal
  exact ⟨facts.2.1, facts.2.2, facts.1⟩

/-- A fragment's lifecycle step records the empty machine trace. -/
private theorem faden_spur_leer {p : Fragment} {platform : Plattform} {z : Ast.Semantik.Fadenform}
    {t : Nat} {c : Kontext} {s : Zustand} {w : PUnit} {plan : Plan} {u : Zustand}
    {spur : Maschine.SchrittSpur Ast.Semantik.Zelle Int} {s' : Zustand}
    (step : FormSchritt (p.einheit platform) (Befehl.faden z) c s w plan u)
    (aus : FuehrtSchrittAus (p.einheit platform).einrichtung t c s u plan spur s') :
    spur = ⟨[], []⟩ := by
  obtain ⟨planLeer, fussLeer, still⟩ := faden_plan_leer step
  obtain ⟨_, _, sperren, _, aktion, folge, _⟩ := aus
  have facts := FuehrtAus.still_erhaelt aktion still
  have aussenLeer : spur.aussen = [] := facts.2.1
  have sperrenLeer : sperren = [] := facts.1
  have labels : sperren ++ plan.lesen ++
      schreibEreignisse plan.fuss plan.schreibt plan.modus plan.wert ++
      (plan.aktion.graphEreignisse spur.aussen).map
        (aussenEtikett (p.einheit platform).einrichtung) = [] := by
    rw [sperrenLeer, planLeer, fussLeer, aussenLeer]
    rfl
  have speicherLeer : spur.speicher = [] := by
    exact speicherfolge_nil_es (by simpa only [labels] using folge)
  cases spur with
  | mk speicher aussen =>
    simp only at speicherLeer aussenLeer
    rw [speicherLeer, aussenLeer]

/-- All non-end parts of a lifecycle observation are empty. -/
private theorem faden_kontext_beob_leer {p : Fragment} {platform : Plattform} {z : Ast.Semantik.Fadenform}
    {ρ : Lauf (p.einheit platform)} {predictor : Praediktor} {t : Nat} {c : Kontext}
    {s : Zustand} {w : PUnit} {plan : Plan} {u n : Zustand}
    {spur : Maschine.SchrittSpur Ast.Semantik.Zelle Int}
    (step : FormSchritt (p.einheit platform) (Befehl.faden z) c s w plan u)
    (aus : FuehrtSchrittAus (p.einheit platform).einrichtung t c s u plan spur n)
    (ausgabeLeer : AusgabeSicht (p.einheit platform) c s u = []) :
    kontextBeob ρ predictor t c s n spur = [] := by
  let E := p.einheit platform
  have hk : (Befehl.form (Befehl.faden z)).Lebenszyklus := by
    cases z <;> simp only [Befehl.form, Befehl.klasse, Ast.Semantik.Fadenform.klasse,
      Ast.Semantik.Schrittform.Lebenszyklus, reduceCtorEq, or_true, true_or]
  have ideal : Ast.Semantik.Befehl.ideal (Befehl.faden z) c s w [plan] u := step.2
  obtain ⟨zustandNurFaden, facts⟩ := Ast.Semantik.Schrittform.lebenszyklus_ideal (w := w) hk ideal
  have hspur := faden_spur_leer step aus
  obtain ⟨_, _, sperren, _, aktion, _, next⟩ := aus
  have stillFacts := FuehrtAus.still_erhaelt aktion facts.1
  have hbuchung : n.buchung = u.buchung := by
    rw [next]
    exact stillFacts.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have commitLeer : commitBeob (Form := Befehl) (p.einheit platform).katalog.plattform s n =
      ([] : List (NiedrigesEreignis Ast.Semantik.Zelle Int PUnit Befehl)) := by
    have wirkungen : n.buchung.wirkungen = s.buchung.wirkungen := by
      rw [hbuchung]
      exact zustandNurFaden.wirkungen
    rw [commitBeob, wirkungen, List.drop_length, List.filterMap_nil]
  have ausgabeBeobLeer : ausgabeBeob (p.einheit platform) c (s.lokal c) (n.lokal c) = [] := by
    have filtered : (AusgabeZuwachs E c s u).filter (Ausgabe.niedrig E.etiketten) = [] := by
      cases h : (AusgabeZuwachs E c s u).filter (Ausgabe.niedrig E.etiketten) with
      | nil => rfl
      | cons x xs =>
          unfold AusgabeSicht at ausgabeLeer
          rw [h] at ausgabeLeer
          simp only [List.map_cons] at ausgabeLeer
          cases ausgabeLeer
    have lokalGleich : n.lokal = u.lokal := by
      rw [next]
      exact stillFacts.2.2.1
    rw [ausgabeBeob, lokalGleich]
    change ((E.fluss.ausgabeZuwachs (s.lokal c) (u.lokal c)).filter
      (Ausgabe.niedrig E.etiketten)).map _ = []
    rw [show (E.fluss.ausgabeZuwachs (s.lokal c) (u.lokal c)).filter
      (Ausgabe.niedrig E.etiketten) = [] by simpa only [AusgabeZuwachs] using filtered]
    rfl
  have zeitLeer : zeitBeob ρ c (s.lokal c) (n.lokal c) = [] := by
    rfl
  have hSpek : (p.einheit platform).katalog.plattform.spekulationshuelle.zugriffe
      ((p.einheit platform).fluss.spekulativ (Befehl.faden z) (s.lokal c) predictor) = [] := by
    cases platform <;> rfl
  have hKonstant : (p.einheit platform).fluss.konstantzeit (Befehl.faden z) = false := by
    rfl
  rw [hspur]
  unfold kontextBeob
  dsimp only
  rw [step.1]
  simp only [hSpek, hKonstant, Bool.false_eq_true, if_false, List.map_nil,
    commitLeer, ausgabeBeobLeer, zeitLeer, List.nil_append, List.append_nil]

end Gabbro.Core.Beobachtung
