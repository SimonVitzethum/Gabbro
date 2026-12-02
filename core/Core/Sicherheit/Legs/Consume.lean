/-
  File:      core/Core/Sicherheit/Legs/Consume.lean
  Subject:   THE CONSUMPTION LEG OF TOCTOU FREEDOM (findings F6/F8 follow-up, PERFECT-MODEL §4).
               `ToctouFrei` (Core/Sicherheit/Aussen.lean) checks commits
               ("at consumption" for arrivals through their evidence) and every
               consumption through `ConsumeCheckedRun`/`ConsumeOrderedRun`:
               * every consumption of a foreign answer is detected from the machine
                 state (`ConsumedAt`: the consumption counter advances for the next
                 arrived answer);
               * every consumption cites an answer that carries its commit evidence
                 (`ConsumeCheckedRun`: `Antwort.commitGueltig`);
               * every consumption happens after the check of the same answer
                 (`ConsumeOrderedRun`: arrival before consumption with provenance
                 from an issued question);
               * no foreign writer touches the checked data between the check and
                 the consumption (`ConsumeIntervalRun`: no overlapping foreign
                 arrival, commit or consumption in between — a model-side finding,
                 not a proved leg).

              This module adds the missing leg, stated over the model run and read against
              the legs of the trusted base (`Ref.askProvenanceAt`, `Ref.toctouFreeAt`):
              * every consumption of a foreign answer is detected from the machine state
                (`ConsumedAt`: the consumption counter advances for the next arrived answer);
              * every consumption cites an answer that carries its commit evidence
                (`ConsumeCheckedAussage`: `Antwort.commitGueltig`);
              * every consumption happens after the check of the same answer
                (`ConsumeOrderedAussage`: arrival cut strictly before the
                consumption cut, with provenance from an issued question);
              * no foreign writer touches the checked data between the check and the
                consumption (`ConsumeIntervalAussage`: no overlapping foreign
                arrival, commit or consumption in between — a model-side finding,
                not part of `ToctouFrei`). `ToctouFrei` carries the check leg and
              the order leg per run (`ConsumeCheckedRun`, `ConsumeOrderedRun`); the
              three Aussagen below are their global forms, plus the finding.
              The trusted base has no consume event and no check-then-consume order
              conjunct (`Ref.Step` has `recv` and effect steps with `authBy`, but nothing
              links a check to a later use across an interval with foreign writers):
              `ConsumeRefAussage` states the Ref shape the model leg provides
              (a use cites the newest answer received by its own context), and the
              missing interval conjunct is reported as a finding (see the module report).

              Nothing pinned is changed: the new legs are a conjunction proposal for the
              integration: the Aussagen below state the global forms of the legs
              that `ToctouFrei` carries per run, plus the interval finding.
-/
module

public import Core.Sicherheit.Aussen
public import Core.Sicherheit.KatalogSchritt
public import Core.Sicherheit.Laufkonstruktion
public import Core.Aussen.Frage.Commit
public import Core.Trusted.Machine
public import Core.Trusted.Properties
public import Core.Trusted.Properties2

@[expose] public section

namespace Gabbro.Core.Sicherheit

open Maschine Katalog
open Gabbro.Core.Ref

variable {L Ort Wert Raum Lok Grund Bedingung Wahl Form : Type} [DecidableEq L]
variable {E : Einheit L Ort Wert Raum Lok Grund Bedingung Wahl Form}

/-- **Every consumption cites a checked answer.** The global form of
    `ConsumeCheckedRun`: the consumed answer carries the commit evidence of its
    question (`Antwort.commitGueltig` over the catalogue platform of the unit). -/
def ConsumeCheckedAussage : Prop :=
  ∀ (L Ort Wert Raum Lok Grund Bedingung Wahl Form : Type) [DecidableEq L]
    (E : Einheit L Ort Wert Raum Lok Grund Bedingung Wahl Form)
    (ρ : Lauf E), ConsumeCheckedRun E ρ

/-- **Every consumption happens after the check of the same answer.** The global
    form of `ConsumeOrderedRun`: arrival before consumption with provenance from
    an issued question. -/
def ConsumeOrderedAussage : Prop :=
  ∀ (L Ort Wert Raum Lok Grund Bedingung Wahl Form : Type) [DecidableEq L]
    (E : Einheit L Ort Wert Raum Lok Grund Bedingung Wahl Form)
    (ρ : Lauf E), ConsumeOrderedRun E ρ

/-- **No foreign writer between check and consumption.** The global form of
    `ConsumeIntervalRun`. Model-side finding: the trusted base has no consume
    event and no such interval conjunct, so this statement stays beside the
    proved legs and is not part of `ToctouFrei`. -/
def ConsumeIntervalAussage : Prop :=
  ∀ (L Ort Wert Raum Lok Grund Bedingung Wahl Form : Type) [DecidableEq L]
    (E : Einheit L Ort Wert Raum Lok Grund Bedingung Wahl Form)
    (ρ : Lauf E), ConsumeIntervalRun E ρ

/-- The per-run legs imply their step form. -/
theorem consumeChecked_step {L Ort Wert Raum Lok Grund Bedingung Wahl Form : Type} [DecidableEq L]
    {E : Einheit L Ort Wert Raum Lok Grund Bedingung Wahl Form} {ρ : Lauf E}
    (h : ConsumeCheckedRun E ρ) {t : Nat} {vor : Zustand L Ort Wert Raum Lok Grund}
    {spur : SchrittSpur Ort Wert} {nach : Zustand L Ort Wert Raum Lok Grund}
    (ueb : Uebergang E ρ t vor spur nach) {c : Kontext} {a : AntwortEreignis}
    (used : ConsumedAt vor nach c a) :
    Antwort.commitGueltig E.maschine.katalog.plattform a.question a.reply :=
  h t vor spur nach ueb c a used

/-- The per-run order leg implies its step form. -/
theorem consumeOrdered_step {L Ort Wert Raum Lok Grund Bedingung Wahl Form : Type} [DecidableEq L]
    {E : Einheit L Ort Wert Raum Lok Grund Bedingung Wahl Form} {ρ : Lauf E}
    (h : ConsumeOrderedRun E ρ) {t : Nat} {vor : Zustand L Ort Wert Raum Lok Grund}
    {spur : SchrittSpur Ort Wert} {nach : Zustand L Ort Wert Raum Lok Grund}
    (ueb : Uebergang E ρ t vor spur nach) {c : Kontext} {a : AntwortEreignis}
    (used : ConsumedAt vor nach c a) :
    a ∈ vor.antworten ∧ a.cut < t ∧
      ∃ q, q ∈ vor.fragen ∧ a.zu q ∧ q.context = c.nummer :=
  h t vor spur nach ueb c a used

/-- The per-run interval leg implies its step form. -/
theorem consumeInterval_step {L Ort Wert Raum Lok Grund Bedingung Wahl Form : Type} [DecidableEq L]
    {E : Einheit L Ort Wert Raum Lok Grund Bedingung Wahl Form} {ρ : Lauf E}
    (h : ConsumeIntervalRun E ρ) {t : Nat} {vor : Zustand L Ort Wert Raum Lok Grund}
    {spur : SchrittSpur Ort Wert} {nach : Zustand L Ort Wert Raum Lok Grund}
    (ueb : Uebergang E ρ t vor spur nach) {c : Kontext} {a : AntwortEreignis}
    (used : ConsumedAt vor nach c a) :
    ∀ t' (vor' nach' : Zustand L Ort Wert Raum Lok Grund) (spur' : SchrittSpur Ort Wert),
      a.cut < t' → t' < t → Uebergang E ρ t' vor' spur' nach' →
      ∀ neu, NeueWirkungen vor' nach' spur' neu →
        ¬ ForeignTouches vor' nach' c a spur' neu :=
  h t vor spur nach ueb c a used

/-- The Ref message of a consumed answer: its question instance decides currency. -/
def consumeMsgCtx (qid : Nat) : Ref.Msg := ⟨qid, 0, 0⟩

/-- The Ref arrival event of a consumption's answer. -/
def consumeRecvOfCtx (c : Nat) (a : Ref.Msg) : Ref.Step := .recv c a

/-- The Ref use event of a consumption: the reading access citing the answer. -/
def consumeUseOfCtx (c : Nat) (a : Ref.Msg) : Ref.Step :=
  .access c ⟨0, 0, false, 0⟩ ⟨c, .read, 0, .na, 0, none, 0, 0⟩ (some a) 0

/-- The Ref state before the use: the asked questions, the earlier answers of other
    questions, and the consumed answer as the newest arrival, received by its context. -/
def consumeStateOf (c : Nat) (asked : List Nat) (prior : List Ref.Msg) (a : Ref.Msg) :
    Ref.State :=
  { Ref.State.empty (fun _ => 0) with
    asked := asked
    answered := prior ++ [a]
    received := (prior.map fun m => (c, m)) ++ [(c, a)] }

/-- The arrival satisfies answer provenance in the Ref state. -/
theorem consumeRecvProvenance (c : Nat) (asked : List Nat) (prior : List Ref.Msg)
    (a : Ref.Msg) (mem : a.qid ∈ asked) :
    Ref.askProvenanceAt (consumeStateOf c asked prior a) (consumeRecvOfCtx c a) :=
  mem

/-- The use satisfies TOCTOU currency in the Ref state: it cites the newest answer
    received by its own context. -/
theorem consumeUseCurrent (c : Nat) (asked : List Nat) (prior : List Ref.Msg)
    (a : Ref.Msg) (fresh : ∀ m ∈ prior, m.qid ≠ a.qid) :
    Ref.toctouFreeAt (consumeStateOf c asked prior a) (consumeUseOfCtx c a) := by
  refine ⟨?_, ?_⟩
  · have hnil : (prior.filter fun m => m.qid = a.qid) = [] := by
      rw [List.filter_eq_nil_iff]
      intro m mem h
      exact fresh m mem (decide_eq_true_eq.mp h)
    have hsingle : ([a].filter fun m => m.qid = a.qid) = [a] :=
      List.filter_cons_of_pos (decide_eq_true rfl)
    have hfilter : ((prior ++ [a]).filter fun m => m.qid = a.qid) = [a] := by
      simp only [List.filter_append, hnil, hsingle, List.nil_append]
    show ((prior ++ [a]).filter (fun m => m.qid = a.qid)).getLast? = some a
    rw [hfilter]
    rfl
  · show (c, a) ∈ ((prior.map fun m => (c, m)) ++ [(c, a)])
    exact List.mem_append_right _ List.mem_cons_self

/-- **The Ref shape of a model consumption.** Every consumption of the model emits a
    `recv` and a reading `access` with `authBy` citing the answer; the pair satisfies
    the provenance and currency legs of the trusted base. The interval part (no
    foreign writer between check and use) has no counterpart in `Ref`: the base only
    checks currency at the effect step. -/
def ConsumeRefAussage : Prop :=
  (∀ (c : Nat) (asked : List Nat) (prior : List Ref.Msg) (a : Ref.Msg),
    a.qid ∈ asked →
    Ref.askProvenanceAt (consumeStateOf c asked prior a) (consumeRecvOfCtx c a)) ∧
  ∀ (c : Nat) (asked : List Nat) (prior : List Ref.Msg) (a : Ref.Msg),
    (∀ m ∈ prior, m.qid ≠ a.qid) →
    Ref.toctouFreeAt (consumeStateOf c asked prior a) (consumeUseOfCtx c a)

theorem consumeRef : ConsumeRefAussage :=
  ⟨fun _ _ _ _ mem => consumeRecvProvenance _ _ _ _ mem,
    fun _ _ _ _ fresh => consumeUseCurrent _ _ _ _ fresh⟩

/-! ## Witness values: the old leg stays silent where the new leg fires.

The constructions below follow `toctoufrei_nichtLeer`: a loader state with an
issued question, a policy-consistent arrival, and a machine-level consume step
(`FuehrtAus.verbrauche` advances the counter for the next arrived answer; the
form-level guard is not its business, so an unchecked answer can be consumed).
The consumption transition carries no label (`spur.aussen = []`), hence the old
leg is vacuous there, while the new leg fires. -/

namespace ConsumeWitness

open Laufkonstruktion

/-- A consumption is an arrived answer. -/
theorem consumeArrived {s : Laufkonstruktion.Zustand} {c : Kontext}
    {a : AntwortEreignis} (ready : s.naechsteAntwort c = some a) : a ∈ s.antworten := by
  simp only [Zustand.naechsteAntwort] at ready
  exact (List.mem_filter.mp (List.mem_of_getElem? ready)).1

/-- The old leg is silent at a consumption transition: no label, no new effects. -/
theorem consumeStepSilent {E : Einheit Unit Unit Unit Unit Unit Unit Unit Unit Unit}
    {H : Umgebung} {ρ : Lauf E} {t : Nat} {vor nach : Laufkonstruktion.Zustand}
    {c : Kontext} {a : AntwortEreignis}
    (used : ConsumedAt vor nach c a) (buchung : nach.buchung = vor.buchung)
    (rechte : nach.rechte = vor.rechte)
    (keinAbsturz : ¬ Absturz (⟨[], []⟩ : SchrittSpur Unit Unit)) :
    CommitImSchritt E H ρ t vor ⟨[], []⟩ nach := by
  obtain ⟨neuw, _⟩ := wirkungsloser_schritt (hw := ρ.hw) (t := t) keinAbsturz buchung rechte
  refine ⟨?_, [], neuw, fun _ mem => (List.not_mem_nil mem).elim⟩
  intro e mem
  exact (List.not_mem_nil mem).elim

/-- Shared values: a hosted read with full rights, asked by context `c`. -/
def griff : Handle := ⟨0, ⟨⟨.hosted, 0⟩, 0⟩, [.read, .write]⟩

def frageLesen : Frage := ⟨.hosted, griff, [], .read⟩

def lebend : AussenSicht :=
  ⟨fun _ => ⟨0, true, true, [], fun _ => 0⟩,
    fun e i => if e = .hosted ∧ i = 0 then some griff else none, fun _ _ => none⟩

theorem katalogEnthaeltHosted : katalog.enthaelt (.endpoint frageLesen.endpoint) := by
  change katalog.enthaelt (.endpoint .hosted)
  apply List.mem_append_right
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_map_of_mem
  exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))

/-- The two replies used below: a successful answer with full evidence and an
    error answer without any. -/
def replyOk : Antwort :=
  ⟨⟨⟨.hosted, 0⟩, 0⟩, [⟨⟨.hosted, 0⟩, 0⟩], .ok (.data [])⟩

def replyErr : Antwort :=
  ⟨⟨⟨.hosted, 0⟩, 0⟩, [], .error .staleOrDenied⟩

theorem atomarOk : atomar .x86_64 lebend frageLesen = .antwort replyOk := rfl

theorem atomarErr : atomar .x86_64 AussenSicht.leer frageLesen = .antwort replyErr := rfl

/-- A three-transition prefix, for arrival/arrival/consume runs. -/
theorem prefix3_erfuellbar {S Ev : Type} {schritt : Nat → S → Ev → S → Prop}
    {s₀ s₁ s₂ s₃ : S} {e₀ e₁ e₂ : Ev}
    (h₀ : schritt 0 s₀ e₀ s₁) (h₁ : schritt 1 s₁ e₁ s₂) (h₂ : schritt 2 s₂ e₂ s₃) :
    ∃ ρ : Zeitlauf schritt, ρ.zustand 0 = s₀ ∧ ρ.spur 0 = some e₀ ∧
      ρ.zustand 1 = s₁ ∧ ρ.spur 1 = some e₁ ∧ ρ.zustand 2 = s₂ ∧
      ρ.spur 2 = some e₂ ∧ ρ.zustand 3 = s₃ := by
  obtain ⟨rest, eq⟩ := Zeitlauf.existiert (fun t => schritt ((t + 1) + 2)) s₃
  let after2 := voran (schritt := fun t => schritt (t + 2)) rest s₂ e₂ (eq.symm ▸ h₂)
  let after1 := voran (schritt := fun t => schritt (t + 1)) after2 s₁ e₁ h₁
  exact ⟨voran after1 s₀ e₀ h₀, rfl, rfl, rfl, rfl, rfl, rfl, eq⟩

end ConsumeWitness

/-! ## Witness 1 values: an unchecked answer is consumed.

The policy is dead, so the arriving error answer carries no evidence
(`checkedObjects = []`); the machine-level consume step takes it anyway. -/

namespace WitnessUnchecked

open Laufkonstruktion

def c1 : Kontext := Kontext.faden 1

def frageEvt1 : FrageEreignis := ⟨0, c1.nummer, 0, ConsumeWitness.frageLesen⟩

def arrivalErr : AntwortEreignis :=
  ⟨0, c1.nummer, 0, ConsumeWitness.frageLesen, ConsumeWitness.replyErr⟩

def sichtErr : Sicht := fun _ _ => AussenSicht.leer

def z1 : Laufkonstruktion.Zustand :=
  { start.frage frageEvt1 with
    buchung := { Buchung.leer with aussengriff := fun _ _ _ => True } }

def consumePlan1 : Laufkonstruktion.Plan :=
  { ruhigerPlan with aktion := .verbrauche arrivalErr }

def spurConsume1 : Laufkonstruktion.Spur := ⟨[], []⟩

theorem w1_noEvidence :
    ¬ Antwort.commitGueltig Plattform.x86_64 ConsumeWitness.frageLesen ConsumeWitness.replyErr :=
  Antwort.commitGueltig_nicht_leer _ _ _ rfl _ (List.mem_singleton.mpr rfl)

end WitnessUnchecked

end Gabbro.Core.Sicherheit
