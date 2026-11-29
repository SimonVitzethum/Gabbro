module

public import Core.Maschine.Zeitlauf
public import Core.Maschine.Quelltabellen
public import Core.Maschine.Messdaten

@[expose] public section

namespace Gabbro.Core.Maschine

open Gabbro.Core.Katalog

variable {L Ort Wert Raum Lok Grund Bedingung Wahl ι : Type}

/-- The unit supplies its rules, image declaration, canonical source initialisation,
    implementation loader and refinement data. M6 unit constructors derive the
    local relation from the source forms and supply their checked length bounds.
    Loader failure is represented by an empty implementation state. -/
structure Einheit (L Ort Wert Raum Lok Grund Bedingung Wahl ι : Type) where
  katalog : Katalog.Katalog
  bild : Bild
  einrichtung : Einrichtung L Ort Wert Raum Lok Grund Bedingung
  system : MaschinenSystem L Ort Wert Raum Lok Grund Bedingung Wahl ι
  startdaten : AussenStart → Startdaten Wert Raum Lok Grund
  startmedium : AussenStart → Nat → UInt8
  laden : AussenStart → Ladung → Option (Zustand L Ort Wert Raum Lok Grund)
  lokalerBezug : (Kontext → Lok) → (Kontext → Lok) → Prop
  stotterLaenge : ι → Nat
  quelltabellen : Quelltabellen (Zustand L Ort Wert Raum Lok Grund)
  /-- The unit's declared domain table (MK-17d): the finite assignment of contexts, memory
      objects and device objects to domains with the declared channels. The checker row
      decides exactly this table; elaboration stores the source declaration here
      (the default is the single-domain table with no entries). -/
  domaenen : DomaenenTabelle := eineTabelle
  schranken : Beobachtung.Schrankendaten L Lok := .leer
  etiketten : Beobachtung.Etiketten Ort := .leer
  fluss : Beobachtung.Flussdaten ι Lok Ort Wert := .leer
  /-- Canonical initial booking, computed from the start handed to both machines. -/
  startbuchung : AussenStart → Sicherheit.Buchung Ort := fun _ => .leer
  /-- Names of all function definitions in the unit, retaining declaration order and duplicates. -/
  funktionsnamen : List (List Char) := []
  startIommu : Startdaten Wert Raum Lok Grund → Option (IoTransport Wert) := fun _ => none

variable (E : Einheit L Ort Wert Raum Lok Grund Bedingung Wahl ι)

/-- The catalogue judges starts before either machine initialises, independently of loader success. -/
def Einheit.ZulStart (h : Umgebung) (s : AussenStart) : Prop :=
  Katalog.ZulStart E.katalog h E.bild s

namespace I

/-- The initial cut installed on a successful start. -/
def startzustand (s : AussenStart) : AussenStart × Zustand L Ort Wert Raum Lok Grund :=
  let d := E.startdaten s
  (s, { Zustand.start d.lokal d.status d.kerne d.rechte E.einrichtung.initial
    (.leer (E.startmedium s)) with buchung := E.startbuchung s, iommu := E.startIommu d })

inductive Startfehler where
  | regionVoll

/-- Canonical initialisation retains the supplied start and publishes a machine
    state only if its complete physical grant fits the declared ceiling. -/
def start (s : AussenStart) : AussenStart × Except Startfehler (Zustand L Ort Wert Raum Lok Grund) :=
  (s, if startRegionVoll E.schranken.speicher s then .error .regionVoll
    else .ok (startzustand E s).2)

theorem start_ok {s : AussenStart} (passt : startRegionVoll E.schranken.speicher s = false) :
    (start E s).2 = .ok (startzustand E s).2 := by
  simp only [start, passt, Bool.false_eq_true, if_false]

theorem start_regionVoll {s : AussenStart} (voll : startRegionVoll E.schranken.speicher s = true) :
    (start E s).2 = .error .regionVoll := by
  simp only [start, voll, if_true]

theorem start_grenze (s : AussenStart) :
    (start E s).1.inputBytes = s.inputBytes ∧ (start E s).1.assignment = s.assignment ∧
      (start E s).1.outside = s.outside :=
  ⟨rfl, rfl, rfl⟩

end I

variable [DecidableEq L]

/-- Implementation failure is terminal. A working state follows the concrete step relation. -/
inductive Lauffolge (hw : HwLauf) (t : Nat) :
    Option (Zustand L Ort Wert Raum Lok Grund) → (SchrittWahl Wahl × SchrittSpur Ort Wert) →
      Option (Zustand L Ort Wert Raum Lok Grund) → Prop where
  | schritt {s s' spur} (h : ImplSchritt E.einrichtung E.system E.katalog hw t s spur s') :
      Lauffolge hw t (some s) spur (some s')

structure Lauf where
  start : AussenStart
  hw : HwLauf
  zeit : Zeitlauf (Lauffolge E hw)

theorem Lauf.ohneIommu (run : Lauf E) (disabled : E.system.iommuAktiv = false)
    {tick offer read trace} :
    run.zeit.spur tick ≠ some (.iommu offer read, trace) := by
  intro present
  have transition := run.zeit.takt tick
  rw [present] at transition
  generalize run.zeit.zustand tick = before at transition
  generalize run.zeit.zustand (tick + 1) = after at transition
  cases transition with
  | wartet noLabel _ _ => cases noLabel
  | schritt label actual =>
    cases Option.some.inj label
    cases actual with
    | schritt step =>
      cases step with
      | iommu dma =>
        have enabled : E.system.iommuAktiv = true := by assumption
        exact Bool.false_ne_true (disabled.symm.trans enabled)

def Schnitt (ρ : Lauf E) : Type := ρ.zeit.Schnitt

/-- Maximal implementation runs with the recorded hardware schedule. A grant
    that exceeds the declared ceiling is refused at the load boundary. -/
def Laeufe (h : Umgebung) (ρ : Lauf E) : Prop :=
  Hardware E.katalog h ∧ ρ.hw.konform E.katalog h ∧ E.ZulStart h ρ.start ∧
    ρ.zeit.zustand 0 = E.laden ρ.start (h.lade E.bild) ∧
    startRegionVoll E.schranken.speicher ρ.start = false

variable {E} in
theorem Laeufe.anfang {h : Umgebung} {ρ : Lauf E} (lauf : Laeufe E h ρ) :
    ρ.zeit.zustand 0 = E.laden ρ.start (h.lade E.bild) :=
  lauf.2.2.2.1

variable {E} in
theorem Laeufe.start_erlaubt {h : Umgebung} {ρ : Lauf E} (lauf : Laeufe E h ρ) :
    startRegionVoll E.schranken.speicher ρ.start = false :=
  lauf.2.2.2.2

theorem kein_lauf_bei_regionVoll {h : Umgebung} {s : AussenStart}
    (voll : startRegionVoll E.schranken.speicher s = true) :
    ¬ ∃ ρ, Laeufe E h ρ ∧ ρ.start = s := by
  rintro ⟨ρ, lauf, startEq⟩
  exact Bool.noConfusion (voll.symm.trans (startEq ▸ lauf.start_erlaubt))

theorem lauf_mit_hw {h : Umgebung} {s : AussenStart} {hw : HwLauf}
    (hardware : Hardware E.katalog h) (start : E.ZulStart h s) (konform : hw.konform E.katalog h)
    (passt : startRegionVoll E.schranken.speicher s = false) :
    ∃ ρ, Laeufe E h ρ ∧ ρ.start = s ∧ ρ.hw = hw := by
  obtain ⟨zeit, init⟩ := Zeitlauf.existiert (Lauffolge E hw) (E.laden s (h.lade E.bild))
  exact ⟨⟨s, hw, zeit⟩, ⟨hardware, konform, start, init, passt⟩, rfl, rfl⟩

/-- The fair-history lift with the exact start and hardware projection of the seventh conjunct. -/
theorem fairer_lauf {h : Umgebung} {s : AussenStart} {hw : HwLauf}
    (start : E.ZulStart h s) (fair : FairLaeufe E.katalog h hw)
    (passt : startRegionVoll E.schranken.speicher s = false) :
    ∃ ρ, Laeufe E h ρ ∧ ρ.start = s ∧ ρ.hw = hw :=
  lauf_mit_hw E fair.hardware start fair.konform passt

theorem lauf_ab_start {h : Umgebung} {s : AussenStart}
    (hardware : Hardware E.katalog h) (start : E.ZulStart h s)
    (passt : startRegionVoll E.schranken.speicher s = false) :
    ∃ ρ, Laeufe E h ρ ∧ ρ.start = s := by
  let hw : HwLauf := ⟨fun _ => ⟨none, fun _ => false, [], fun _ => false, false, false, 0⟩, h.politik, (fun _ => false)⟩
  have konform : hw.konform E.katalog h := by
    refine ⟨rfl, fun _ => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · exact fun _ h => nomatch h
    · exact fun _ h => nomatch h
    · exact fun _ h => (List.not_mem_nil h).elim
    · exact fun _ h => nomatch h
    · exact fun h => h.elim (fun h => nomatch h) (fun h => nomatch h)
  obtain ⟨ρ, run, sameStart, _⟩ := lauf_mit_hw E hardware start konform passt
  exact ⟨ρ, run, sameStart⟩

theorem lauf_erfuellbar (katalog : KatalogWohlgeformt E.katalog) (bild : E.bild.gueltig E.katalog.plattform.ziel) :
    ∃ h s hw ρ, E.ZulStart h s ∧ FairLaeufe E.katalog h hw ∧
      Laeufe E h ρ ∧ ρ.start = s ∧ ρ.hw = hw := by
  obtain ⟨h, hw, hardware, fair⟩ := katalog_nichtLeer E.katalog katalog
  obtain ⟨s, start, leer⟩ := zulStart_leer_erfuellbar hardware bild
  obtain ⟨ρ, run, sameStart, sameHw⟩ := fairer_lauf E start fair (startRegionVoll_leer _ leer)
  exact ⟨h, s, hw, ρ, start, fair, run, sameStart, sameHw⟩

/-- Every offered crash is taken at a cut with a loaded implementation state. -/
theorem absturz_am_schnitt {E : Einheit L Ort Wert Raum Lok Grund Bedingung Wahl ι}
    {ρ : Lauf E} {t : Nat} {s : Zustand L Ort Wert Raum Lok Grund}
    (atCut : ρ.zeit.zustand t = some s) (offer : AbsturzAngeboten E.katalog ρ.hw t) :
    ∃ next, ρ.zeit.spur t = some (.absturz, absturzSpur) ∧ ρ.zeit.zustand (t + 1) = some next ∧
      AbsturzSchritt E.einrichtung.persistenzRegion E.einrichtung.wiederanlauf E.katalog ρ.hw t s absturzSpur next := by
  have tick := ρ.zeit.takt t
  rw [atCut] at tick
  cases tick with
  | schritt label step =>
    cases transition : ρ.zeit.zustand (t + 1) with
    | none =>
      rw [transition] at step
      cases step
    | some next =>
      rw [transition] at step
      cases step with
      | schritt h =>
        obtain ⟨wahl, crash⟩ := h.absturzfall _ _ offer
        exact ⟨next, label.trans (congrArg some (Prod.ext wahl crash.genau.1)), rfl, crash.genau.1 ▸ crash⟩
  | wartet _ _ pause =>
    exact (pause _ _ (.schritt (.absturz (absturz_schritt_erfuellbar _ _ offer s)))).elim

/-- A crash can be placed at any chosen cut of a fair hardware history selecting the row. -/
theorem fairer_absturz_erfuellbar {k h hw} (fair : FairLaeufe k h hw)
    (selected : k.enthaelt .persistence) (crashCut : Nat) :
    ∃ next, FairLaeufe k h next ∧ AbsturzAngeboten k next crashCut := by
  let next : HwLauf := { hw with
    angebot := fun t => { hw.angebot t with crash := if t = crashCut then true else (hw.angebot t).crash } }
  refine ⟨next, ⟨fair.hardware, fair.politik, ?_, fair.kerne, fair.interrupts,
    fair.auslieferung, fair.medium, fair.cycles, fair.zeit⟩, selected, ?_⟩
  · intro t
    have valid := fair.gueltig t
    exact ⟨valid.1, valid.2.1, valid.2.2.1, valid.2.2.2.1, fun _ => selected⟩
  · simp only [next, ↓reduceIte]

theorem ladefehler_leer (ρ : Lauf E) (failure : ρ.zeit.zustand 0 = none) :
    ∀ t, ρ.zeit.zustand t = none ∧ ρ.zeit.spur t = none := by
  have idle (t : Nat) (absent : ρ.zeit.zustand t = none) :
      ρ.zeit.spur t = none ∧ ρ.zeit.zustand (t + 1) = none := by
    cases ρ.zeit.takt t with
    | schritt _label step =>
      rw [absent] at step
      cases step
    | wartet label eq _pause => exact ⟨label, eq.trans absent⟩
  have absent (t : Nat) : ρ.zeit.zustand t = none := by
    induction t with
    | zero => exact failure
    | succ t ih => exact (idle t ih).2
  exact fun t => ⟨absent t, (idle t (absent t)).1⟩

theorem ladefehler_endlich (ρ : Lauf E) (failure : ρ.zeit.zustand 0 = none) :
    ρ.zeit.Endlich :=
  ⟨⟨0, Or.inl rfl⟩, fun t _ => (ladefehler_leer E ρ failure t).2⟩

namespace I

structure Lauf where
  start : AussenStart
  umgebung : Umgebung
  hw : HwLauf
  zeit : Zeitlauf (Schritt E.einrichtung E.system E.katalog hw) (fun t _ => ¬ AbsturzAngeboten E.katalog hw t)
  /-- The context using a core opportunity for a private implementation step. -/
  belegt : Nat → Option Kontext

abbrev Schnitt (ρ : Lauf E) : Type := ρ.zeit.Schnitt

def ZustandAm (ρ : Lauf E) (t : Schnitt E ρ) : AussenStart × Zustand L Ort Wert Raum Lok Grund :=
  (ρ.start, ρ.zeit.zustand t.val)

/-- Maximal ideal executions start after a successful grant check and use the same
    hardware opportunities. A private core step
    occupies its tick without adding an ideal transition. Unoccupied ticks must
    still take a step whenever one is possible. -/
def Laeufe (ρ : Lauf E) : Prop :=
  Hardware E.katalog ρ.umgebung ∧ ρ.hw.konform E.katalog ρ.umgebung ∧
    E.ZulStart ρ.umgebung ρ.start ∧ ρ.zeit.zustand 0 = (startzustand E ρ.start).2 ∧
    ρ.zeit.Maximal (fun t => ρ.belegt t = none) ∧
    (∀ t c, ρ.belegt t = some c → ρ.zeit.spur t = none ∧ KannSchreiten ρ.hw t c (ρ.zeit.zustand t)) ∧
    startRegionVoll E.schranken.speicher ρ.start = false

/-- A crash offer is mandatory even at an ideal cut where a private step could normally pause. -/
theorem absturz_am_schnitt (ρ : Lauf E) {t : Nat} (offer : AbsturzAngeboten E.katalog ρ.hw t) :
    ρ.zeit.spur t = some (.absturz, absturzSpur) ∧
      AbsturzSchritt E.einrichtung.persistenzRegion E.einrichtung.wiederanlauf E.katalog ρ.hw t
        (ρ.zeit.zustand t) absturzSpur (ρ.zeit.zustand (t + 1)) := by
  cases ρ.zeit.takt t with
  | schritt label step =>
    obtain ⟨wahl, crash⟩ := step.absturzfall _ _ offer
    exact ⟨label.trans (congrArg some (Prod.ext wahl crash.genau.1)), crash.genau.1 ▸ crash⟩
  | wartet _ _ pause => exact (pause offer).elim

theorem anfang (ρ : Lauf E) (h : Laeufe E ρ) :
    ZustandAm E ρ ⟨0, Or.inl rfl⟩ = startzustand E ρ.start :=
  Prod.ext rfl h.2.2.2.1

theorem Laeufe.start_erlaubt {ρ : Lauf E} (h : Laeufe E ρ) :
    startRegionVoll E.schranken.speicher ρ.start = false :=
  h.2.2.2.2.2.2

theorem lauf_mit_hw {h : Umgebung} {s : AussenStart} {hw : HwLauf}
    (hardware : Hardware E.katalog h) (start : E.ZulStart h s) (konform : hw.konform E.katalog h)
    (passt : startRegionVoll E.schranken.speicher s = false) :
    ∃ ρ, Laeufe E ρ ∧ ρ.start = s ∧ ρ.hw = hw := by
  obtain ⟨zeit, init⟩ := Zeitlauf.existiert (Schritt E.einrichtung E.system E.katalog hw) (I.startzustand E s).2
  have pause t z (stuck : KeinSchritt (Schritt E.einrichtung E.system E.katalog hw) t z) :
      ¬ AbsturzAngeboten E.katalog hw t :=
    fun offer => stuck _ _ (.absturz (absturz_schritt_erfuellbar _ _ offer z))
  exact ⟨⟨s, h, hw, zeit.erlaubePausen pause, fun _ => none⟩,
    ⟨hardware, konform, start, init, zeit.erlaubePausen_maximal pause _ (fun _ => rfl),
      (fun _ _ h => nomatch h), passt⟩, rfl, rfl⟩

/-- A whole ideal run is an execution or a terminal start outcome without a machine state. -/
inductive Gesamtlauf where
  | ausfuehrung (lauf : Lauf E)
  | regionVoll (start : AussenStart) (umgebung : Umgebung) (hw : HwLauf)

def GesamtLaeufe : Gesamtlauf E → Prop
  | .ausfuehrung lauf => Laeufe E lauf
  | .regionVoll s h hw =>
      Hardware E.katalog h ∧ hw.konform E.katalog h ∧ E.ZulStart h s ∧
        (start E s).2 = .error .regionVoll

end I

/-- An admissible fair history can exercise the crash boundary in both machines. The
    implementation premise records an actual successful load, as for the generic cut lemma. -/
theorem absturz_laeufe_erfuellbar {h : Umgebung} {s : AussenStart} {hw : HwLauf}
    {z : Zustand L Ort Wert Raum Lok Grund}
    (start : E.ZulStart h s) (fair : FairLaeufe E.katalog h hw)
    (selected : E.katalog.enthaelt .persistence) (loaded : E.laden s (h.lade E.bild) = some z)
    (passt : startRegionVoll E.schranken.speicher s = false) :
    ∃ ρ : Lauf E, ∃ η : I.Lauf E, Laeufe E h ρ ∧ I.Laeufe E η ∧
      ρ.start = s ∧ η.start = s ∧ ρ.hw = η.hw ∧ FairLaeufe E.katalog h ρ.hw ∧
      ρ.zeit.spur 0 = some (.absturz, absturzSpur) ∧ η.zeit.spur 0 = some (.absturz, absturzSpur) := by
  obtain ⟨crashHw, fairCrash, offer⟩ := fairer_absturz_erfuellbar fair selected 0
  obtain ⟨ρ, run, startEq, hwEq⟩ := fairer_lauf E start fairCrash passt
  obtain ⟨η, ideal, startEq', hwEq'⟩ := I.lauf_mit_hw E fairCrash.hardware start fairCrash.konform passt
  have load : ρ.zeit.zustand 0 = some z := by
    rw [run.anfang, startEq, loaded]
  obtain ⟨_, label, _, _⟩ := absturz_am_schnitt load (hwEq.symm ▸ offer)
  obtain ⟨label', _⟩ := I.absturz_am_schnitt E η (hwEq'.symm ▸ offer)
  exact ⟨ρ, η, run, ideal, startEq, startEq', hwEq.trans hwEq'.symm, hwEq.symm ▸ fairCrash,
    label, label'⟩


end Gabbro.Core.Maschine
