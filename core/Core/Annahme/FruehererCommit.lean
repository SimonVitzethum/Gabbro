module

public import Core.Annahme.HostedLauf

@[expose] public section

namespace Gabbro.Core.Annahme

open Katalog Maschine
open Sicherheit (AussenCommit Wirkung)
open Hosted

/-- With the selected rows, a context cannot add an unmediated outside commit whose handle
    is stale at the commit snapshot: the atomic check fails on the empty commit sight, so no
    ok reply exists under the admitted rely. No row states stability. -/
theorem unvermittelter_commit_verweigert {L Ort Wert Raum Lok Grund Bedingung Wahl Form : Type}
    [DecidableEq L] {E : Einheit L Ort Wert Raum Lok Grund Bedingung Wahl Form} {run t s c w spur s'}
    (H : Umgebung) (hw : Hardware E.katalog H) (konform : run.konform E.katalog H)
    (step : I.Schritt E.einrichtung E.system E.katalog run t s (.kontext c w, spur) s')
    (effect : AussenCommit) {neu : List Wirkung}
    (ledger : s'.buchung.wirkungen = s.buchung.wirkungen ++ neu) (mem : Wirkung.aussen effect ∈ neu)
    (hleer : H.politik.sicht t s.verlauf = AussenSicht.leer)
    (hop : E.katalog.plattform.operationAngeboten effect.frage = true)
    (hall : effect.frage.zugriffe.all (AussenSicht.leer.gueltig effect.frage.endpoint) = false) :
    ¬ Akzeptiert E := by
  intro akzeptiert
  obtain ⟨suffix, record, check⟩ := ((akzeptiert_aussen akzeptiert).1 run t s (.kontext c w) spur s' step).2
  have equal := List.append_cancel_left (ledger.symm.trans record)
  obtain ⟨reply, ⟨sel, hatom⟩, ok⟩ := (check effect (equal ▸ mem)).2.2.2 H hw konform
  rw [konform.1, hleer] at hatom
  have herr := Aussen.atomar_ungueltig (p := E.katalog.plattform) (s := AussenSicht.leer)
    (q := effect.frage) hop hall
  have heq : reply = ⟨AussenSicht.leer.herkunft effect.frage.handle.origin.object, [],
      .error .staleOrDenied⟩ := Entscheidung.antwort.inj (hatom.symm.trans herr)
  rw [heq] at ok
  exact Bool.false_ne_true ok

/-- An unmediated form uses the earlier reply as its only external evidence. -/
def fruehereEinheit : Modell :=
  let regel : Regel Zustand Plan Unit :=
    let commit := fun c (s : Zustand) (_ : Unit) (plans : List Plan) (u : Zustand) =>
      ∃ a ∈ s.antworten, a.question = frage ∧ a.reply.result.isOk = true ∧
        plans = [bindePlan] ∧
        u = { s with buchung := { s.buchung with wirkungen := s.buchung.wirkungen ++
          [.aussen ⟨c, a.question, Aussen.einzel a.reply.origin⟩] } }
    ⟨commit, commit⟩
  { einheit with system := { einheit.system with regel := fun _ => regel } }

theorem frueherer_commit_erfuellbar :
    ∃ (run : HwLauf) (vor nach : Zustand) (spur : Spur) (vorher : AntwortEreignis) (effect : AussenCommit),
      vorher ∈ vor.antworten ∧ vorher.cut < 3 ∧ vorher.reply.result.isOk = true ∧
      atomar fruehereEinheit.katalog.plattform (run.politik.sicht vorher.cut []) vorher.question =
        .antwort vorher.reply ∧
      AussengriffeEigen vor kontext effect.frage ∧ Aussen.Abgeleitet
        (Aussen.griffAus vorher.reply effect.frage.handle) vorher.reply ∧
      effect.herkunft vorher.reply.origin ∧
      ¬ Aussen.GueltigBeiCommit fruehereEinheit.katalog.plattform (run.politik.sicht 3 vor.verlauf) effect.frage ∧
      I.Schritt fruehereEinheit.einrichtung fruehereEinheit.system fruehereEinheit.katalog
        run 3 vor (.kontext kontext (), spur) nach ∧
      nach.buchung.wirkungen = vor.buchung.wirkungen ++ [.aussen effect] ∧ ¬ Akzeptiert fruehereEinheit := by
  obtain ⟨s, _⟩ := zulStart_erfuellbar (erlaubt []) Sicherheit.Laufkonstruktion.bild_gueltig
  let vorher := angekommen s []
  let gebunden := binde (startZustand s)
  let vor := (gebunden.frage (gestellt s)).antwort vorher
  let effect : AussenCommit := ⟨kontext, frage, Aussen.einzel vorher.reply.origin⟩
  let nach : Zustand := { vor with buchung := { vor.buchung with wirkungen := [.aussen effect] } }
  let sicht' : Nat → AussenVerlauf → AussenSicht :=
    fun t h => if t = 3 then .leer else sicht [] t h
  let run := Umgebung.referenzLauf fruehereEinheit.katalog 1 sicht'
  let spur : Spur := ⟨[], []⟩
  let H0 := Umgebung.referenz fruehereEinheit.katalog 1 sicht'
  have hw0 : Hardware fruehereEinheit.katalog H0 :=
    Umgebung.referenz_hardware _ _ _ (Plattform.katalog_wohlgeformt _) (by decide)
  have konform0 : run.konform fruehereEinheit.katalog H0 :=
    (Umgebung.referenz_fair _ _ _ (Plattform.katalog_wohlgeformt _) (by decide)).konform
  have form : fruehereEinheit.system.ISchritt kontext vor () [bindePlan] nach :=
    ⟨(), rfl, vorher, List.mem_cons_self, rfl, rfl, rfl, rfl⟩
  have rahmen : Zustandsrahmen vor nach := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have aus : FuehrtSchrittAus einrichtung 3 kontext vor nach bindePlan spur nach :=
    ⟨rahmen, fun _ mem => (List.not_mem_nil mem).elim, [], nach, .intern, .nil _, rfl⟩
  have step : I.Schritt fruehereEinheit.einrichtung fruehereEinheit.system fruehereEinheit.katalog
      run 3 vor (.kontext kontext (), spur) nach :=
    .kontext rfl ⟨0, rfl, rfl, rfl⟩ form aus
  have hleer : H0.politik.sicht 3 vor.verlauf = AussenSicht.leer := rfl
  have hop : fruehereEinheit.katalog.plattform.operationAngeboten effect.frage = true := rfl
  have hall : effect.frage.zugriffe.all (AussenSicht.leer.gueltig effect.frage.endpoint) = false := rfl
  refine ⟨run, vor, nach, spur, vorher, effect, List.mem_cons_self, Nat.lt_succ_self _, rfl, rfl,
    eigene_frage _, .griff _ _, rfl, ?_, step, rfl,
    unvermittelter_commit_verweigert H0 hw0 konform0 step effect rfl List.mem_cons_self
      hleer hop hall⟩
  exact issue_ungueltig [] []

end Gabbro.Core.Annahme
