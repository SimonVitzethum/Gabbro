module

public import Core.Sicherheit.Einheit
public import Core.Aussen.Bindung
public import Core.Aussen.Frage.Commit
public import Core.Aussen.Provenienz

@[expose] public section

namespace Gabbro.Core.Sicherheit

open Maschine Katalog

variable {L Ort Wert Raum Lok Grund Bedingung Wahl Form : Type} [DecidableEq L]

/-- A successful reply commits its operation. An error reply has no committed effect. -/
def ErfolgreicherCommit (e : Katalog.Ereignis) (a : AntwortEreignis) : Prop :=
  e = .antwort a ∧ a.reply.result.isOk = true

/-- Replay the previously observed answers, including errors, against the alternative total
    policy. Catalogue start data and the offered hardware schedule remain those of the run. -/
def Vorgeschichte (H : Umgebung) (verlauf : AussenVerlauf) : Prop :=
  ∀ i t q a, verlauf[i]? = some (t, .antwort q a) →
    H.politik.antwort t (verlauf.take i) q = .antwort a

def AussenHistorie (E : Einheit L Ort Wert Raum Lok Grund Bedingung Wahl Form)
    (ρ : Lauf E) (H : Umgebung) (verlauf : AussenVerlauf) : Prop :=
  Hardware E.maschine.katalog H ∧ E.maschine.ZulStart H ρ.start ∧
    (∀ t, AngebotGueltig E.maschine.katalog H (ρ.hw.angebot t)) ∧ Vorgeschichte H verlauf

/-- A raw effect must also satisfy the operation-specific precondition of the row. -/
def CommitBedingungen (p : Plattform) (s : AussenSicht) (q : Frage) : Prop :=
  ∃ a, atomar p s q = .antwort a ∧ a.result.isOk = true

def EigeneGriffe (s : Zustand L Ort Wert Raum Lok Grund) (c : Kontext) (q : Frage) : Prop :=
  ∀ z ∈ q.zugriffe, s.buchung.aussengriff c z.handle z.right

/-- A consumption step, read from the machine state: the context takes exactly its
    next arrived answer. The protocol action that performs it (`.verbrauche`) leaves
    no trace in the step's label, so the counters are the event. -/
def ConsumedAt (vor nach : Zustand L Ort Wert Raum Lok Grund) (c : Kontext)
    (a : AntwortEreignis) : Prop :=
  vor.naechsteAntwort c = some a ∧ nach.verbraucht c = vor.verbraucht c + 1 ∧
    (∀ d, d ≠ c → nach.verbraucht d = vor.verbraucht d) ∧ nach.antworten = vor.antworten

/-- The outside objects a consumption relies on: the answer's own origin and every
    object its evidence covers. -/
def CheckedObjectsOf (a : AntwortEreignis) : List Objekt :=
  a.reply.origin.object :: a.reply.checkedObjects.map Herkunft.object

/-- The outside objects an unmediated commit touches. -/
def CommitObjectsOf (e : AussenCommit) : List Objekt :=
  e.frage.handle.origin.object :: e.frage.other.map (fun z => z.handle.origin.object)

/-- Two object lists share an object. -/
def ObjectsOverlap (l₁ l₂ : List Objekt) : Prop := ∃ o, o ∈ l₁ ∧ o ∈ l₂

/-- Foreign interference with a pending answer: an overlapping foreign arrival, an
    overlapping unmediated commit of another context, or another context consuming an
    overlapping answer. -/
def ForeignTouches (vor nach : Zustand L Ort Wert Raum Lok Grund) (c : Kontext)
    (a : AntwortEreignis) (spur : SchrittSpur Ort Wert) (neu : List Wirkung) : Prop :=
  (∃ a' : AntwortEreignis, Katalog.Ereignis.antwort a' ∈ spur.aussen ∧
    ObjectsOverlap (CheckedObjectsOf a) (CheckedObjectsOf a')) ∨
  (∃ e : AussenCommit, Wirkung.aussen e ∈ neu ∧ e.kontext ≠ c ∧
    ObjectsOverlap (CheckedObjectsOf a) (CommitObjectsOf e)) ∨
  (∃ c' a', c' ≠ c ∧ vor.naechsteAntwort c' = some a' ∧
    nach.verbraucht c' = vor.verbraucht c' + 1 ∧
    ObjectsOverlap (CheckedObjectsOf a) (CheckedObjectsOf a'))

/-- **Every consumption cites a checked answer** (per run): the consumed answer
    carries the commit evidence of its question (`Antwort.commitGueltig` over the
    catalogue platform of the unit). -/
def ConsumeCheckedRun (E : Einheit L Ort Wert Raum Lok Grund Bedingung Wahl Form)
    (ρ : Lauf E) : Prop :=
  ∀ t vor spur nach, Uebergang E ρ t vor spur nach → ∀ c a, ConsumedAt vor nach c a →
    Antwort.commitGueltig E.maschine.katalog.plattform a.question a.reply

/-- **Every consumption happens after the check of the same answer.**
    The answer arrived before the consumption cut and answers an issued question
    of the consuming context (the `askProvenance` shape). The undisturbed interval
    (no foreign writer between check and consumption) is stated separately
    (`ConsumeIntervalRun`): it has no counterpart in the trusted base and stays a
    model-side finding (PERFECT-MODEL §4, Befund Trusted). -/
def ConsumeOrderedRun (E : Einheit L Ort Wert Raum Lok Grund Bedingung Wahl Form)
    (ρ : Lauf E) : Prop :=
  ∀ t vor spur nach, Uebergang E ρ t vor spur nach → ∀ c a, ConsumedAt vor nach c a →
    a ∈ vor.antworten ∧ a.cut < t ∧
    ∃ q, q ∈ vor.fragen ∧ a.zu q ∧ q.context = c.nummer

/-- **No foreign writer touches the checked data between check and consumption.**
    No transition strictly between the arrival cut and the consumption cut touches
    the consumed answer's checked objects (no overlapping foreign arrival, commit
    or consumption). Model-side finding: the trusted base has no consume event
    and no such interval conjunct. -/
def ConsumeIntervalRun (E : Einheit L Ort Wert Raum Lok Grund Bedingung Wahl Form)
    (ρ : Lauf E) : Prop :=
  ∀ t vor spur nach, Uebergang E ρ t vor spur nach → ∀ c a, ConsumedAt vor nach c a →
    ∀ t' (vor' nach' : Zustand L Ort Wert Raum Lok Grund) (spur' : SchrittSpur Ort Wert),
      a.cut < t' → t' < t → Uebergang E ρ t' vor' spur' nach' →
      ∀ neu, NeueWirkungen vor' nach' spur' neu →
        ¬ ForeignTouches vor' nach' c a spur' neu

/-- Each committed operation holds the handles it uses and validates in its own commit view.
    A mediated arrival through a fixing row revalidates through the row: its answer equals the
    atomic row answer, so it is valid at commit under every admissible policy that reproduces
    it. Arrivals from other outside software (firmware, foreign callers) are unbounded outside
    events: their answers need not equal the atomic row answer, so no snapshot revalidation
    follows from the row for them — their evidence is checked at consumption instead.
    An unmediated commit has no such atomic failure branch, so its authorisation must survive
    every admissible view through its own atomic witness. -/
def CommitImSchritt (E : Einheit L Ort Wert Raum Lok Grund Bedingung Wahl Form)
    (H : Umgebung) (ρ : Lauf E) (t : Nat) (vor : Zustand L Ort Wert Raum Lok Grund)
    (spur : SchrittSpur Ort Wert) (nach : Zustand L Ort Wert Raum Lok Grund) : Prop :=
    (∀ e ∈ spur.aussen, ∀ a, ErfolgreicherCommit e a →
      (∃ c, c.nummer = a.context ∧ EigeneGriffe vor c a.question) ∧
      (wirdFixiert E.maschine.katalog a.question →
        Aussen.GueltigBeiCommit E.maschine.katalog.plattform (H.politik.sicht t vor.verlauf) a.question ∧
        ∀ H', AussenHistorie E ρ H' vor.verlauf →
          H'.politik.antwort t vor.verlauf a.question = .antwort a.reply →
          Aussen.GueltigBeiCommit E.maschine.katalog.plattform
            (H'.politik.sicht t vor.verlauf) a.question)) ∧
    ∃ neu, NeueWirkungen vor nach spur neu ∧
      ∀ e, Wirkung.aussen e ∈ neu →
        KannSchreiten ρ.hw t e.kontext vor ∧ EigeneGriffe vor e.kontext e.frage ∧
        E.maschine.katalog.enthaelt (.endpoint e.frage.endpoint) ∧
        Aussen.GueltigBeiCommit E.maschine.katalog.plattform (H.politik.sicht t vor.verlauf) e.frage ∧
        CommitBedingungen E.maschine.katalog.plattform (H.politik.sicht t vor.verlauf) e.frage ∧
        ∀ H', AussenHistorie E ρ H' vor.verlauf →
          Aussen.GueltigBeiCommit E.maschine.katalog.plattform (H'.politik.sicht t vor.verlauf) e.frage ∧
          CommitBedingungen E.maschine.katalog.plattform (H'.politik.sicht t vor.verlauf) e.frage

/-- Check commits in every implementation transition, including unmediated effects.
    Every consumption of a foreign answer cites a checked answer
    (`ConsumeCheckedRun`) and happens after the check of the same answer, with no
    foreign writer touching the checked data in between (`ConsumeOrderedRun`). -/
def ToctouFrei (E : Einheit L Ort Wert Raum Lok Grund Bedingung Wahl Form)
    (H : Umgebung) (ρ : Lauf E) : Prop :=
  (∀ s, ρ.zeit.zustand 0 = some s → s.buchung.wirkungen = []) ∧
  (∀ t vor spur nach, Uebergang E ρ t vor spur nach → CommitImSchritt E H ρ t vor spur nach) ∧
  ConsumeCheckedRun E ρ ∧ ConsumeOrderedRun E ρ

end Gabbro.Core.Sicherheit
