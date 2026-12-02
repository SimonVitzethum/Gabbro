/-
  File:      core/Core/Sicherheit/Legs/ConsumeGap.lean
  Subject:   THE OLD LEG STAYS SILENT WHERE THE NEW LEG FIRES (findings F6/F8
              follow-up, PERFECT-MODEL §4). Each gap theorem exhibits a run, a
              transition consuming a foreign answer, the vacuous old-leg check at
              that transition, and the violated new-leg conjunct. The checker must
              refuse every program with such a transition: the old leg cannot see
              it. The check gap targets the proved check leg; the order gap targets
              the proved order head together with the interval finding
              (`ConsumeIntervalRun`): a newer arrival on the checked object slips
              between check and use. The good case (a checked, undisturbed
              consumption) is jointly satisfiable.
-/
module

public import Core.Sicherheit.Legs.Consume

@[expose] public section

namespace Gabbro.Core.Sicherheit

open Maschine Katalog

namespace ConsumeGap

open Laufkonstruktion ConsumeWitness WitnessUnchecked

/-- **Rejected counter-program for the check leg.** The consumed error answer
    carries no evidence, yet the old leg holds vacuously at the consumption
    transition (no label, no new effects). -/
def ConsumeCheckedRejectedAussage : Prop :=
  ∃ (E : Modell) (H : Umgebung) (ρ : Lauf E) (t : Nat)
    (vor nach : Laufkonstruktion.Zustand) (spur : Spur) (c : Kontext) (a : AntwortEreignis),
    Maschine.Laeufe E.maschine H ρ ∧ Uebergang E ρ t vor spur nach ∧
    ConsumedAt vor nach c a ∧ CommitImSchritt E H ρ t vor spur nach ∧
    ¬ Antwort.commitGueltig E.maschine.katalog.plattform a.question a.reply

/-- **Non-triviality of the check leg.** The violation above is reachable. -/
def ConsumeCheckedNichtTrivialAussage : Prop :=
  ∃ (E : Modell) (H : Umgebung) (ρ : Lauf E) (t : Nat)
    (vor nach : Laufkonstruktion.Zustand) (spur : Spur) (c : Kontext) (a : AntwortEreignis),
    Maschine.Laeufe E.maschine H ρ ∧ Uebergang E ρ t vor spur nach ∧
    ConsumedAt vor nach c a ∧
    ¬ Antwort.commitGueltig E.maschine.katalog.plattform a.question a.reply

theorem consumeChecked_gap : ConsumeCheckedRejectedAussage := by
  let label := aussenEtikett einrichtung (.antwort arrivalErr)
  obtain ⟨g, append⟩ := Speicher.Zustand.schritt_ohne_lesen
    Speicher.Zustand.leer_konsistent Speicher.Zustand.leer_vollstaendig
    (.aussen : SpeicherAkteur Unit) label id
  have hdel : ((hardware sichtErr).angebot 0).delivery frageLesen.endpoint = true :=
    decide_eq_true (Or.inl katalogEnthaeltHosted)
  have hpol : (hardware sichtErr).politik.antwort 0 z1.verlauf frageLesen
      = .antwort replyErr := by
    change atomar .x86_64 (sichtErr 0 z1.verlauf) frageLesen = .antwort replyErr
    simpa only [sichtErr] using atomarErr
  have hmem : frageEvt1 ∈ z1.fragen := List.Mem.head _
  have heple : z1.epoche ≤ frageEvt1.cut := Nat.le_refl _
  have hcut : frageEvt1.cut ≤ arrivalErr.cut := Nat.le_refl _
  have hctx : frageEvt1.context = arrivalErr.context := rfl
  have hqi : frageEvt1.questionInstance = arrivalErr.questionInstance := rfl
  have hqq : frageEvt1.question = arrivalErr.question := rfl
  have hwit : ∃ q ∈ z1.fragen, z1.epoche ≤ q.cut ∧ arrivalErr.zu q :=
    ⟨frageEvt1, hmem, heple, ⟨hcut, hctx, hqi, hqq⟩⟩
  have huniq : ∀ e ∈ z1.antworten, e.questionInstance ≠ arrivalErr.questionInstance := by
    intro e absent
    exact (List.not_mem_nil absent).elim
  have offered : z1.AntwortAngeboten katalog (hardware sichtErr) 0 arrivalErr :=
    ⟨rfl, ⟨hdel, hpol⟩, katalogEnthaeltHosted, hwit, huniq⟩
  let middle1 : Laufkonstruktion.Zustand := { z1.antwort arrivalErr with graph := g }
  let last1 : Laufkonstruktion.Zustand := middle1.verbrauche c1
  let form1 : Laufkonstruktion.Formular :=
    fun d s plans u => d = c1 ∧ s = middle1 ∧ plans = [consumePlan1] ∧ u = middle1
  let E1 : Laufkonstruktion.Modell := einheit z1 form1 []
  have w1_ready : middle1.naechsteAntwort c1 = some arrivalErr := by
    have harr : middle1.antworten = [arrivalErr] := rfl
    have hvw : middle1.verworfen c1 = 0 := rfl
    have hvb : middle1.verbraucht c1 = 0 := rfl
    have hctx : arrivalErr.context = c1.nummer := rfl
    have hpos : (fun e : AntwortEreignis => e.context == c1.nummer) arrivalErr = true := by
      simp only [hctx, beq_self_eq_true]
    simp only [Zustand.naechsteAntwort, Zustand.angekommen, harr, hvw, hvb, Nat.add_zero]
    rw [List.filter_cons_of_pos (p := fun e : AntwortEreignis => e.context == c1.nummer) (a := arrivalErr) (l := []) hpos, List.filter_nil, List.getElem?_cons_zero]
  have w1_used : ConsumedAt middle1 last1 c1 arrivalErr :=
    ⟨w1_ready, (Zustand.verbrauch_lokal middle1 c1).2.1,
      fun d h => (Zustand.verbrauch_lokal middle1 c1).2.2 d h, rfl⟩
  let spurA : Spur := ⟨[(.aussen, label)], [.antwort arrivalErr]⟩
  have first : Lauffolge E1.maschine (hardware sichtErr) 0 (some z1)
      (.antwort arrivalErr, spurA) (some middle1) :=
    .schritt (.antwort rfl ⟨offered, rfl, .cons (.ohne (Or.inl rfl)) append (.nil _), rfl⟩)
  have execute : FuehrtSchrittAus einrichtung 1 c1 middle1 middle1 consumePlan1
      spurConsume1 last1 := by
    refine ⟨rahmen middle1 middle1.buchung,
      fun _ absent => (List.not_mem_nil absent).elim, [], last1,
      .verbrauche w1_ready, .nil _, rfl⟩
  have second : Lauffolge E1.maschine (hardware sichtErr) 1 (some middle1)
      (.kontext c1 (), spurConsume1) (some last1) :=
    ausfuehren (c := c1) (plan := consumePlan1) ⟨1, rfl, rfl, rfl⟩
      (show form1 c1 middle1 [consumePlan1] middle1 from ⟨rfl, rfl, rfl, rfl⟩) execute
  obtain ⟨zeit, boot, _, between, lab, after⟩ := praefix_erfuellbar first second
  obtain ⟨_, run⟩ := laeuft zeit boot
  refine ⟨E1, _, _, 1, middle1, last1, spurConsume1, c1, arrivalErr, run,
    ⟨between, ⟨_, lab⟩, after⟩, w1_used, ?_, w1_noEvidence⟩
  exact consumeStepSilent w1_used rfl rfl (fun h => List.not_mem_nil h)

theorem consumeChecked_nichtTrivial : ConsumeCheckedNichtTrivialAussage := by
  obtain ⟨E, H, ρ, t, vor, nach, spur, c, a, lauf, ueb, used, _, noEv⟩ :=
    consumeChecked_gap
  exact ⟨E, H, ρ, t, vor, nach, spur, c, a, lauf, ueb, used, noEv⟩

end ConsumeGap

/-! ## Witness 2: a newer arrival on the same object slips between check and use.

Both arrivals carry evidence, so the check leg holds; the second arrival is a
foreign writer on the checked data. The old leg stays silent (no commits). -/

namespace WitnessStale

open Laufkonstruktion ConsumeWitness

def c0 : Kontext := Kontext.faden 0

def frageEvtA : FrageEreignis := ⟨0, c0.nummer, 0, frageLesen⟩

def frageEvtB : FrageEreignis := ⟨0, c0.nummer, 1, frageLesen⟩

def arrivalA : AntwortEreignis := ⟨0, c0.nummer, 0, frageLesen, replyOk⟩

def arrivalB : AntwortEreignis := ⟨1, c0.nummer, 1, frageLesen, replyOk⟩

def sichtOk : Sicht := fun _ _ => lebend

def z2 : Laufkonstruktion.Zustand :=
  { ((start.frage frageEvtA).frage frageEvtB) with
    buchung := { Buchung.leer with aussengriff := fun _ _ _ => True } }

def consumePlan2 : Laufkonstruktion.Plan :=
  { ruhigerPlan with aktion := .verbrauche arrivalA }

/-- The second arrival touches the checked objects of the first. -/
theorem w2_overlap :
    ObjectsOverlap (CheckedObjectsOf arrivalA) (CheckedObjectsOf arrivalB) :=
  ⟨⟨.hosted, 0⟩, List.mem_cons_self, List.mem_cons_self⟩

end WitnessStale

namespace OrderedGap

open Laufkonstruktion ConsumeWitness WitnessStale

/-- **Rejected counter-program for the order leg.** A newer answer for the same
    object arrives between the check and the consumption; the old leg holds
    vacuously at the consumption transition. -/
def ConsumeOrderedRejectedAussage : Prop :=
  ∃ (E : Modell) (H : Umgebung) (ρ : Lauf E) (t : Nat)
    (vor nach : Laufkonstruktion.Zustand) (spur : Spur) (c : Kontext) (a : AntwortEreignis)
    (t' : Nat) (vor' nach' : Laufkonstruktion.Zustand) (spur' : Spur) (neu : List Wirkung),
    Maschine.Laeufe E.maschine H ρ ∧ Uebergang E ρ t vor spur nach ∧
    ConsumedAt vor nach c a ∧ CommitImSchritt E H ρ t vor spur nach ∧
    a.cut < t' ∧ t' < t ∧ Uebergang E ρ t' vor' spur' nach' ∧
    NeueWirkungen vor' nach' spur' neu ∧ ForeignTouches vor' nach' c a spur' neu

/-- **Non-triviality of the order leg.** The undisturbed-interval violation above
    is reachable. -/
def ConsumeOrderedNichtTrivialAussage : Prop :=
  ∃ (E : Modell) (H : Umgebung) (ρ : Lauf E) (t : Nat)
    (vor nach : Laufkonstruktion.Zustand) (spur : Spur) (c : Kontext) (a : AntwortEreignis)
    (t' : Nat) (vor' nach' : Laufkonstruktion.Zustand) (spur' : Spur) (neu : List Wirkung),
    Maschine.Laeufe E.maschine H ρ ∧ Uebergang E ρ t vor spur nach ∧
    ConsumedAt vor nach c a ∧
    a.cut < t' ∧ t' < t ∧ Uebergang E ρ t' vor' spur' nach' ∧
    NeueWirkungen vor' nach' spur' neu ∧ ForeignTouches vor' nach' c a spur' neu

theorem consumeOrdered_gap : ConsumeOrderedRejectedAussage := by
  let labelA := aussenEtikett einrichtung (.antwort arrivalA)
  let labelB := aussenEtikett einrichtung (.antwort arrivalB)
  obtain ⟨gA, appendA⟩ := Speicher.Zustand.schritt_ohne_lesen
    Speicher.Zustand.leer_konsistent Speicher.Zustand.leer_vollstaendig
    (.aussen : SpeicherAkteur Unit) labelA id
  let midA : Laufkonstruktion.Zustand := { z2.antwort arrivalA with graph := gA }
  let spurA : Spur := ⟨[(.aussen, labelA)], [.antwort arrivalA]⟩
  have folgeA : Speicherfolge z2.initial (.aussen : SpeicherAkteur Unit) z2.graph
      [labelA] spurA.speicher midA.graph :=
    .cons (.ohne (Or.inl rfl)) appendA (.nil _)
  have gutA := folgeA.viele.gut Speicher.Zustand.leer_konsistent
    Speicher.Zustand.leer_vollstaendig
  obtain ⟨gB, appendB⟩ := Speicher.Zustand.schritt_ohne_lesen gutA.1 gutA.2
    (.aussen : SpeicherAkteur Unit) labelB id
  let midB : Laufkonstruktion.Zustand := { midA.antwort arrivalB with graph := gB }
  let last2 : Laufkonstruktion.Zustand := midB.verbrauche c0
  let form2 : Laufkonstruktion.Formular :=
    fun d s plans u => d = c0 ∧ s = midB ∧ plans = [consumePlan2] ∧ u = midB
  let E2 : Laufkonstruktion.Modell := einheit z2 form2 []
  have w2_ready : midB.naechsteAntwort c0 = some arrivalA := by
    have harr : midB.antworten = [arrivalA, arrivalB] := rfl
    have hvw : midB.verworfen c0 = 0 := rfl
    have hvb : midB.verbraucht c0 = 0 := rfl
    have hctxA : arrivalA.context = c0.nummer := rfl
    have hctxB : arrivalB.context = c0.nummer := rfl
    have hA : (fun e : AntwortEreignis => e.context == c0.nummer) arrivalA = true := by
      simp only [hctxA, beq_self_eq_true]
    have hB : (fun e : AntwortEreignis => e.context == c0.nummer) arrivalB = true := by
      simp only [hctxB, beq_self_eq_true]
    simp only [Zustand.naechsteAntwort, Zustand.angekommen, harr, hvw, hvb, Nat.add_zero]
    rw [List.filter_cons_of_pos (p := fun e : AntwortEreignis => e.context == c0.nummer) (a := arrivalA) (l := [arrivalB]) hA, List.filter_cons_of_pos (p := fun e : AntwortEreignis => e.context == c0.nummer) (a := arrivalB) (l := []) hB, List.filter_nil, List.getElem?_cons_zero]
  have w2_used : ConsumedAt midB last2 c0 arrivalA :=
    ⟨w2_ready, (Zustand.verbrauch_lokal midB c0).2.1,
      fun d h => (Zustand.verbrauch_lokal midB c0).2.2 d h, rfl⟩
  have hdelA : ((hardware sichtOk).angebot 0).delivery frageLesen.endpoint = true :=
    decide_eq_true (Or.inl katalogEnthaeltHosted)
  have hpolA : (hardware sichtOk).politik.antwort 0 z2.verlauf frageLesen
      = .antwort replyOk := by
    change atomar .x86_64 (sichtOk 0 z2.verlauf) frageLesen = .antwort replyOk
    simpa only [sichtOk] using atomarOk
  have hmemA : frageEvtA ∈ z2.fragen := List.Mem.head _
  have hepleA : z2.epoche ≤ frageEvtA.cut := Nat.le_refl _
  have hcutA : frageEvtA.cut ≤ arrivalA.cut := Nat.le_refl _
  have hctxA : frageEvtA.context = arrivalA.context := rfl
  have hqiA : frageEvtA.questionInstance = arrivalA.questionInstance := rfl
  have hqqA : frageEvtA.question = arrivalA.question := rfl
  have hwitA : ∃ q ∈ z2.fragen, z2.epoche ≤ q.cut ∧ arrivalA.zu q :=
    ⟨frageEvtA, hmemA, hepleA, ⟨hcutA, hctxA, hqiA, hqqA⟩⟩
  have huniqA : ∀ e ∈ z2.antworten, e.questionInstance ≠ arrivalA.questionInstance := by
    intro e absent
    exact (List.not_mem_nil absent).elim
  have offeredA : z2.AntwortAngeboten katalog (hardware sichtOk) 0 arrivalA :=
    ⟨rfl, ⟨hdelA, hpolA⟩, katalogEnthaeltHosted, hwitA, huniqA⟩
  have hdelB : ((hardware sichtOk).angebot 1).delivery frageLesen.endpoint = true :=
    decide_eq_true (Or.inl katalogEnthaeltHosted)
  have hpolB : (hardware sichtOk).politik.antwort 1 midA.verlauf frageLesen
      = .antwort replyOk := by
    change atomar .x86_64 (sichtOk 1 midA.verlauf) frageLesen = .antwort replyOk
    simpa only [sichtOk] using atomarOk
  have hmemB : frageEvtB ∈ midA.fragen := List.Mem.tail _ (List.Mem.head _)
  have hepleB : midA.epoche ≤ frageEvtB.cut := Nat.le_refl _
  have hcutB : frageEvtB.cut ≤ arrivalB.cut := Nat.zero_le 1
  have hctxB : frageEvtB.context = arrivalB.context := rfl
  have hqiB : frageEvtB.questionInstance = arrivalB.questionInstance := rfl
  have hqqB : frageEvtB.question = arrivalB.question := rfl
  have hwitB : ∃ q ∈ midA.fragen, midA.epoche ≤ q.cut ∧ arrivalB.zu q :=
    ⟨frageEvtB, hmemB, hepleB, ⟨hcutB, hctxB, hqiB, hqqB⟩⟩
  have huniqB : ∀ e ∈ midA.antworten, e.questionInstance ≠ arrivalB.questionInstance := by
    intro e mem
    have harr : midA.antworten = [arrivalA] := rfl
    rw [harr] at mem
    have heq : e = arrivalA := List.mem_singleton.mp mem
    subst heq
    decide
  have offeredB : midA.AntwortAngeboten katalog (hardware sichtOk) 1 arrivalB :=
    ⟨rfl, ⟨hdelB, hpolB⟩, katalogEnthaeltHosted, hwitB, huniqB⟩
  let spurB : Spur := ⟨[(.aussen, labelB)], [.antwort arrivalB]⟩
  have first : Lauffolge E2.maschine (hardware sichtOk) 0 (some z2)
      (.antwort arrivalA, spurA) (some midA) :=
    .schritt (.antwort rfl ⟨offeredA, rfl, folgeA, rfl⟩)
  have secondF : Lauffolge E2.maschine (hardware sichtOk) 1 (some midA)
      (.antwort arrivalB, spurB) (some midB) :=
    .schritt (.antwort rfl ⟨offeredB, rfl,
      .cons (.ohne (Or.inl rfl)) appendB (.nil _), rfl⟩)
  have execute : FuehrtSchrittAus einrichtung 2 c0 midB midB consumePlan2
      WitnessUnchecked.spurConsume1 last2 := by
    refine ⟨rahmen midB midB.buchung,
      fun _ absent => (List.not_mem_nil absent).elim, [], last2,
      .verbrauche w2_ready, .nil _, rfl⟩
  have third : Lauffolge E2.maschine (hardware sichtOk) 2 (some midB)
      (.kontext c0 (), WitnessUnchecked.spurConsume1) (some last2) :=
    ausfuehren (c := c0) (plan := consumePlan2) ⟨0, rfl, rfl, rfl⟩
      (show form2 c0 midB [consumePlan2] midB from ⟨rfl, rfl, rfl, rfl⟩) execute
  obtain ⟨zeit, boot, _, betweenA, labA, betweenB, labB, after⟩ :=
    prefix3_erfuellbar first secondF third
  obtain ⟨_, run⟩ := laeuft zeit boot
  have keinAbsturzB : ¬ Absturz spurB := by
    intro h
    have heq := List.mem_singleton.mp h
    cases heq
  have hwirkB : midB.buchung.wirkungen = midA.buchung.wirkungen := rfl
  have neuB : NeueWirkungen midA midB spurB [] :=
    Or.inr ⟨keinAbsturzB, by rw [hwirkB, List.append_nil]⟩
  have touchB : ForeignTouches midA midB c0 arrivalA spurB [] :=
    Or.inl ⟨arrivalB, List.mem_singleton.mpr rfl, w2_overlap⟩
  refine ⟨E2, _, _, 2, midB, last2, WitnessUnchecked.spurConsume1, c0, arrivalA,
    1, midA, midB, spurB, [], run, ⟨betweenB, ⟨_, labB⟩, after⟩, w2_used, ?_, ?_, ?_,
    ⟨betweenA, ⟨_, labA⟩, betweenB⟩, neuB, touchB⟩
  · exact consumeStepSilent w2_used rfl rfl (fun h => List.not_mem_nil h)
  · decide
  · decide

theorem consumeOrdered_nichtTrivial : ConsumeOrderedNichtTrivialAussage := by
  obtain ⟨E, H, ρ, t, vor, nach, spur, c, a, t', vor', nach', spur', neu,
    lauf, ueb, used, _, h1, h2, ueb', neuw, touch⟩ := consumeOrdered_gap
  exact ⟨E, H, ρ, t, vor, nach, spur, c, a, t', vor', nach', spur', neu,
    lauf, ueb, used, h1, h2, ueb', neuw, touch⟩

end OrderedGap

/-! ## The good case: a checked, undisturbed consumption is jointly reachable. -/

namespace ConsumeGood

open Laufkonstruktion ConsumeWitness WitnessUnchecked WitnessStale

/-- **Joint satisfiability.** The premises of the two legs hold together: an
    evidenced answer is consumed immediately, with nothing in between. -/
def ConsumeJointlySatisfiableAussage : Prop :=
  ∃ (E : Modell) (H : Umgebung) (ρ : Lauf E) (t : Nat)
    (vor nach : Laufkonstruktion.Zustand) (spur : Spur) (c : Kontext) (a : AntwortEreignis),
    Maschine.Laeufe E.maschine H ρ ∧ Uebergang E ρ t vor spur nach ∧
    ConsumedAt vor nach c a ∧
    Antwort.commitGueltig E.maschine.katalog.plattform a.question a.reply ∧
    a ∈ vor.antworten ∧ a.cut < t ∧
    (∃ q, q ∈ vor.fragen ∧ a.zu q ∧ q.context = c.nummer) ∧
    (∀ t' (vor' nach' : Laufkonstruktion.Zustand) (spur' : Spur),
      a.cut < t' → t' < t → Uebergang E ρ t' vor' spur' nach' →
      ∀ neu, NeueWirkungen vor' nach' spur' neu →
        ¬ ForeignTouches vor' nach' c a spur' neu)

theorem consume_jointlySatisfiable : ConsumeJointlySatisfiableAussage := by
  let arrivalOk1 : AntwortEreignis := ⟨0, c1.nummer, 0, frageLesen, replyOk⟩
  let z3 : Laufkonstruktion.Zustand :=
    { start.frage frageEvt1 with
      buchung := { Buchung.leer with aussengriff := fun _ _ _ => True } }
  let consumePlan3 : Laufkonstruktion.Plan :=
    { ruhigerPlan with aktion := .verbrauche arrivalOk1 }
  let label := aussenEtikett einrichtung (.antwort arrivalOk1)
  obtain ⟨g, append⟩ := Speicher.Zustand.schritt_ohne_lesen
    Speicher.Zustand.leer_konsistent Speicher.Zustand.leer_vollstaendig
    (.aussen : SpeicherAkteur Unit) label id
  let middle3 : Laufkonstruktion.Zustand := { z3.antwort arrivalOk1 with graph := g }
  let last3 : Laufkonstruktion.Zustand := middle3.verbrauche c1
  let form3 : Laufkonstruktion.Formular :=
    fun d s plans u => d = c1 ∧ s = middle3 ∧ plans = [consumePlan3] ∧ u = middle3
  let E3 : Laufkonstruktion.Modell := einheit z3 form3 []
  have ready3 : middle3.naechsteAntwort c1 = some arrivalOk1 := by
    have harr : middle3.antworten = [arrivalOk1] := rfl
    have hvw : middle3.verworfen c1 = 0 := rfl
    have hvb : middle3.verbraucht c1 = 0 := rfl
    have hctxOk : arrivalOk1.context = c1.nummer := rfl
    have hpos : (fun e : AntwortEreignis => e.context == c1.nummer) arrivalOk1 = true := by
      simp only [hctxOk, beq_self_eq_true]
    simp only [Zustand.naechsteAntwort, Zustand.angekommen, harr, hvw, hvb, Nat.add_zero]
    rw [List.filter_cons_of_pos (p := fun e : AntwortEreignis => e.context == c1.nummer) (a := arrivalOk1) (l := []) hpos, List.filter_nil, List.getElem?_cons_zero]
  have used3 : ConsumedAt middle3 last3 c1 arrivalOk1 :=
    ⟨ready3, (Zustand.verbrauch_lokal middle3 c1).2.1,
      fun d h => (Zustand.verbrauch_lokal middle3 c1).2.2 d h, rfl⟩
  have hdelG : ((hardware sichtOk).angebot 0).delivery frageLesen.endpoint = true :=
    decide_eq_true (Or.inl katalogEnthaeltHosted)
  have hpolG : (hardware sichtOk).politik.antwort 0 z3.verlauf frageLesen
      = .antwort replyOk := by
    change atomar .x86_64 (sichtOk 0 z3.verlauf) frageLesen = .antwort replyOk
    simpa only [sichtOk] using atomarOk
  have hmemG : frageEvt1 ∈ z3.fragen := List.Mem.head _
  have hepleG : z3.epoche ≤ frageEvt1.cut := Nat.le_refl _
  have hcutG : frageEvt1.cut ≤ arrivalOk1.cut := Nat.le_refl _
  have hctxG : frageEvt1.context = arrivalOk1.context := rfl
  have hqiG : frageEvt1.questionInstance = arrivalOk1.questionInstance := rfl
  have hqqG : frageEvt1.question = arrivalOk1.question := rfl
  have hwitG : ∃ q ∈ z3.fragen, z3.epoche ≤ q.cut ∧ arrivalOk1.zu q :=
    ⟨frageEvt1, hmemG, hepleG, ⟨hcutG, hctxG, hqiG, hqqG⟩⟩
  have huniqG : ∀ e ∈ z3.antworten, e.questionInstance ≠ arrivalOk1.questionInstance := by
    intro e absent
    exact (List.not_mem_nil absent).elim
  have offered : z3.AntwortAngeboten katalog (hardware sichtOk) 0 arrivalOk1 :=
    ⟨rfl, ⟨hdelG, hpolG⟩, katalogEnthaeltHosted, hwitG, huniqG⟩
  let spurA : Spur := ⟨[(.aussen, label)], [.antwort arrivalOk1]⟩
  have first : Lauffolge E3.maschine (hardware sichtOk) 0 (some z3)
      (.antwort arrivalOk1, spurA) (some middle3) :=
    .schritt (.antwort rfl ⟨offered, rfl, .cons (.ohne (Or.inl rfl)) append (.nil _), rfl⟩)
  have execute : FuehrtSchrittAus einrichtung 1 c1 middle3 middle3 consumePlan3
      spurConsume1 last3 := by
    refine ⟨rahmen middle3 middle3.buchung,
      fun _ absent => (List.not_mem_nil absent).elim, [], last3,
      .verbrauche ready3, .nil _, rfl⟩
  have second : Lauffolge E3.maschine (hardware sichtOk) 1 (some middle3)
      (.kontext c1 (), spurConsume1) (some last3) :=
    ausfuehren (c := c1) (plan := consumePlan3) ⟨1, rfl, rfl, rfl⟩
      (show form3 c1 middle3 [consumePlan3] middle3 from ⟨rfl, rfl, rfl, rfl⟩) execute
  obtain ⟨zeit, boot, _, between, lab, after⟩ := praefix_erfuellbar first second
  obtain ⟨_, run⟩ := laeuft zeit boot
  have guard3 : Antwort.commitGueltig E3.maschine.katalog.plattform
      arrivalOk1.question arrivalOk1.reply :=
    Antwort.commitGueltig_von_atomar atomarOk rfl
  refine ⟨E3, _, _, 1, middle3, last3, spurConsume1, c1, arrivalOk1, run,
    ⟨between, ⟨_, lab⟩, after⟩, used3, guard3, consumeArrived ready3, ?_, ?_, ?_⟩
  · exact Nat.lt_succ_self _
  · have hmemP : frageEvt1 ∈ middle3.fragen := List.Mem.head _
    have hcutP : frageEvt1.cut ≤ arrivalOk1.cut := Nat.le_refl _
    have hctxP : frageEvt1.context = arrivalOk1.context := rfl
    have hqiP : frageEvt1.questionInstance = arrivalOk1.questionInstance := rfl
    have hqqP : frageEvt1.question = arrivalOk1.question := rfl
    have hctxP2 : frageEvt1.context = c1.nummer := rfl
    exact ⟨frageEvt1, hmemP, ⟨hcutP, hctxP, hqiP, hqqP⟩, hctxP2⟩
  · intro t' vor' nach' spur' h1 h2 _ _ _
    have impossible : False := by omega
    exact impossible.elim

end ConsumeGood

end Gabbro.Core.Sicherheit
