/-
  File:      core/Core/Ast/Expression/XKind/Laeufe.lean
  Subject:   SOUNDNESS and COMPLETENESS of the extended predicates over runs.

  `XInvariantSoundAussage`: a unit accepted by `pruefeEinheitX` keeps every
  one of its extended predicates at every state of every ideal run and every
  implementation run of the elaborated unit, at every cut — including after a
  crash with restart. The proof follows `klauselnWahr_aus_pruefeEinheit`
  (`Core/Ziel/Korrektheit/PrueferKlauseln.lean`): induction over the run, the
  start cut carries the memory plan, pauses keep the state, command steps of
  private heads go through the footprint rule (`pruefeEinheitX_befehl` with
  `XPraedikat.gilt_nachX`), every other non-crash step keeps the memory plan
  by the machine framing, and a crash resets it to the restart content. The
  implementation induction uses `Befehl.impl_privat` for private heads.

  `XInvariantCompleteAussage`: a refused unit either violates a predicate at
  the start cut (or the post-crash cut) of a constructed ideal run, or one of
  its commands may write a cell the predicate observes — the step-level
  counterexample, constructed rather than evaluated.

  The fifteen accepted programs of `Anschluss` are the `…SoundErfuellbar`
  witnesses of the soundness sentence and the fifteen refused programs of
  `Gegenprogramme` the `…CompleteNichtTrivial` witnesses of the completeness
  sentence.
-/
module

public import Core.Ast.Expression.XKind.Pruefer
public import Core.Ast.Semantik.Elaborierung
public import Core.Maschine.Start
public import Core.Katalog.Start
public import Core.Katalog.Erfuellbar
public import Core.Ast.Semantik.Runtime.Mehrkontext.System

@[expose] public section

namespace Gabbro.Core.Ast.Semantik

open Gabbro.Core

/-- The extended predicates hold at every run state: at every ideal cut and
    at every loaded implementation state. -/
def XLaeufeWahr (E : Einheit) (e : XUmgebung) (qs : List XPraedikat) : Prop :=
  (∀ ρ : Maschine.I.Lauf E, Maschine.I.Laeufe E ρ → ∀ t : Maschine.I.Schnitt E ρ,
    ∀ q ∈ qs, q.gilt (ρ.zeit.zustand t.val) e) ∧
  (∀ (h : Katalog.Umgebung) (ρ : Maschine.Lauf E), Maschine.Laeufe E h ρ →
    ∀ (t : Nat) (s : Zustand), ρ.zeit.zustand t = some s → ∀ q ∈ qs, q.gilt s e)

/-- SOUNDNESS over runs: a checker-accepted fragment keeps every declared
    extended predicate at every state of every ideal and implementation run
    of its elaborated unit, at every cut, including after a crash. -/
def XInvariantSoundAussage : Prop :=
  ∀ (p : Fragment) (e : XUmgebung) (qs : List XPraedikat),
    pruefeEinheitX p e qs = true →
    ∀ (P : Katalog.Plattform), XLaeufeWahr (p.einheit P) e qs

/-- COMPLETENESS over runs: a refused fragment either violates a predicate at
    a cut of a constructed ideal run (start or post-crash), or one of its
    commands may write an observed cell. -/
def XInvariantCompleteAussage : Prop :=
  ∀ (p : Fragment) (e : XUmgebung) (qs : List XPraedikat) (P : Katalog.Plattform),
    pruefeEinheitX p e qs = false →
    (∃ ρ : Maschine.I.Lauf (p.einheit P), Maschine.I.Laeufe _ ρ ∧
      ∃ t : Maschine.I.Schnitt _ ρ, ∃ q ∈ qs, ¬ q.gilt (ρ.zeit.zustand t.val) e)
    ∨ (∃ b ∈ p.code, ∃ q ∈ qs, ∃ z ∈ q.beobachtet e, b.schreibtMoeglich z = true)

/-- The machine framing keeps the memory plan across a `FuehrtAus` step. -/
theorem xFuehrtAus_initial {L Ort Wert Raum Lok Grund Bedingung : Type} [DecidableEq L]
    {e : Maschine.Einrichtung L Ort Wert Raum Lok Grund Bedingung} {t : Nat}
    {c : Maschine.Kontext} {s u v : Maschine.Zustand L Ort Wert Raum Lok Grund}
    {akt : Maschine.Aktion L Bedingung} {ls : List (Speicher.Etikett Ort Wert)}
    {sp : List Katalog.Ereignis}
    (rahmen : Maschine.Zustandsrahmen s u) (h : Maschine.FuehrtAus e t c s u akt ls sp v) :
    v.initial = s.initial := by
  cases h with
  | intern => exact rahmen.initial
  | warte _ => exact rahmen.initial
  | sperre _ _ => exact rahmen.initial
  | frage _ => exact rahmen.initial
  | verbrauche _ => exact rahmen.initial
  | rueckkehr _ _ => exact rahmen.initial
  | starte _ => exact rahmen.initial
  | verbinde _ _ => exact rahmen.initial
  | beende _ => exact rahmen.initial
  | wechsle _ _ _ _ => exact rahmen.initial
  | maskiere _ _ => exact rahmen.initial
  | prioritaet _ => exact rahmen.initial
  | sende _ _ _ => exact rahmen.initial
  | leite _ _ _ => exact rahmen.initial
  | ruecknahmeAbschliessen _ => exact rahmen.initial

/-- A command step of the elaborated unit carries every declared extended
    predicate to the cut state: private heads go through the footprint rule
    the checker decides, every other head through the machine framing. -/
theorem xKontextSchritt_erhaelt (p : Fragment) (e : XUmgebung) (qs : List XPraedikat)
    (ok : pruefeEinheitX p e qs = true) (P : Katalog.Plattform)
    {c : Maschine.Kontext} {s si s' : Zustand}
    {w : PUnit.{1}} {plan : Maschine.SchrittPlan Nat Zelle Int PUnit.{1}}
    {spur : Maschine.SchrittSpur Zelle Int} {t : Nat} {b : Befehl}
    (hb : (p.einheit P).system.kopf s c = some b)
    (hideal : ((p.einheit P).system.regel b).ideal c s w [plan] si)
    (haus : Maschine.FuehrtSchrittAus (p.einheit P).einrichtung t c s si plan spur s')
    (q : XPraedikat) (hmem : q ∈ qs) (hq : q.gilt s e) : q.gilt s' e := by
  have hcode : b ∈ p.code := kopf_mem hb
  have hbef : pruefeBefehlErhaltX qs e b.schreibtMoeglich = true :=
    pruefeEinheitX_befehl p e qs b hcode ok
  have hideal' : b.ideal c s w [plan] si := hideal
  obtain ⟨rahmen, _, _, _, _, hfa, _, heq⟩ := haus
  rw [heq]
  have hvu : _ := xFuehrtAus_initial rahmen hfa
  rcases Classical.em b.Privat with hpriv | hpriv
  · have hu : si = b.nach c s := ((b.ideal_privat hpriv c s w [plan] si).mp hideal').2
    have hfoot : ∀ z ∈ q.beobachtet e, b.schreibtMoeglich z = false :=
      fun z hz => pruefeBefehlErhaltX_richtig qs e _ q hmem hbef z hz
    have hnach : q.gilt (b.nach c s) e := XPraedikat.gilt_nachX q e b c s hfoot hq
    rw [← hu] at hnach
    exact q.gilt_of_initial _ _ (rahmen.initial.trans hvu.symm) hnach
  · exact q.gilt_of_initial _ _ hvu.symm hq

/-- The implementation step of a private head is its frame transfer. -/
theorem xKontextSchrittImpl_erhaelt (p : Fragment) (e : XUmgebung) (qs : List XPraedikat)
    (ok : pruefeEinheitX p e qs = true) (P : Katalog.Plattform)
    {c : Maschine.Kontext} {s si s' : Zustand}
    {w : PUnit.{1}} {plan : Maschine.SchrittPlan Nat Zelle Int PUnit.{1}}
    {spur : Maschine.SchrittSpur Zelle Int} {t : Nat} {b : Befehl}
    (hb : (p.einheit P).system.kopf s c = some b)
    (himpl : ((p.einheit P).system.regel b).impl c s w [plan] si)
    (haus : Maschine.FuehrtSchrittAus (p.einheit P).einrichtung t c s si plan spur s')
    (q : XPraedikat) (hmem : q ∈ qs) (hq : q.gilt s e) : q.gilt s' e := by
  have hcode : b ∈ p.code := kopf_mem hb
  have hbef : pruefeBefehlErhaltX qs e b.schreibtMoeglich = true :=
    pruefeEinheitX_befehl p e qs b hcode ok
  have himpl' : b.impl c s w [plan] si := himpl
  obtain ⟨rahmen, _, _, _, _, hfa, _, heq⟩ := haus
  rw [heq]
  have hvu : _ := xFuehrtAus_initial rahmen hfa
  rcases Classical.em b.Privat with hpriv | hpriv
  · have hu : si = b.nach c s := ((b.impl_privat hpriv c s w [plan] si).mp himpl').2
    have hfoot : ∀ z ∈ q.beobachtet e, b.schreibtMoeglich z = false :=
      fun z hz => pruefeBefehlErhaltX_richtig qs e _ q hmem hbef z hz
    have hnach : q.gilt (b.nach c s) e := XPraedikat.gilt_nachX q e b c s hfoot hq
    rw [← hu] at hnach
    exact q.gilt_of_initial _ _ (rahmen.initial.trans hvu.symm) hnach
  · exact q.gilt_of_initial _ _ hvu.symm hq

/-- An arriving answer keeps the memory plan, hence every declared predicate. -/
theorem xAntwortSchritt_erhaelt
    {e : Maschine.Einrichtung Nat Zelle Int Nat Rahmen PUnit.{1} PUnit.{1}}
    {k : Katalog.Katalog} {run : Katalog.HwLauf} {t : Nat}
    {a : Katalog.AntwortEreignis}
    {s s' : Zustand}
    {spur : Maschine.SchrittSpur Zelle Int}
    (h : Maschine.AntwortSchritt e k run t a s spur s')
    (q : XPraedikat) (env : XUmgebung) (hq : q.gilt s env) : q.gilt s' env := by
  obtain ⟨_, _, _, heq⟩ := h
  rw [heq]
  exact q.gilt_of_initial s _ rfl hq

/-- An interrupt delivery keeps the memory plan, hence every declared predicate. -/
theorem xInterruptSchritt_erhaelt
    {e : Maschine.Einrichtung Nat Zelle Int Nat Rahmen PUnit.{1} PUnit.{1}}
    {run : Katalog.HwLauf} {t : Nat} {id : Nat × Nat}
    {s s' : Zustand}
    {spur : Maschine.SchrittSpur Zelle Int}
    (h : Maschine.UnterbrechungsSchritt e run t id s spur s')
    (q : XPraedikat) (env : XUmgebung) (hq : q.gilt s env) : q.gilt s' env := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, heq⟩ := h
  rw [heq]
  exact q.gilt_of_initial s _ rfl hq

/-- A crash resets the memory plan to the restart content, which the checker decided. -/
theorem xAbsturzSchritt_startet (p : Fragment) (e : XUmgebung) (qs : List XPraedikat)
    (ok : pruefeEinheitX p e qs = true) (P : Katalog.Plattform)
    {k : Katalog.Katalog} {run : Katalog.HwLauf} {t : Nat}
    {s s' : Zustand}
    {spur : Maschine.SchrittSpur Zelle Int}
    (h : Maschine.AbsturzSchritt (p.einheit P).einrichtung.persistenzRegion
      (p.einheit P).einrichtung.wiederanlauf k run t s spur s')
    (hw0 : (p.einheit P).einrichtung.wiederanlauf.initial = fun _ _ => 0)
    (q : XPraedikat) (hmem : q ∈ qs) : q.gilt s' e := by
  have hns := h.neustart
  have hfun : s'.initial = (fun _ => 0) := by
    have h1 := hns.2.2.2.1
    rw [hw0] at h1
    exact h1
  have hq0 := pruefeEinheitX_neustart p e qs ok q hmem
  simp only [XPraedikat.gilt] at hq0 ⊢
  rw [← hfun] at hq0
  exact hq0

/-- The loader publishes the memory plan as the initial content. -/
theorem xLadenInitial (p : Fragment) (P : Katalog.Plattform)
    {a : Katalog.AussenStart} {image : Katalog.Ladung} {s : Zustand}
    (h : (p.einheit P).laden a image = some s) : s.initial = p.speicher.initial := by
  have h2 := Fragment.laden_start p P .leer h
  rw [h2.1]
  rfl

/-- Every platform selects the persistence row. Crash runs exist everywhere. -/
theorem xPlattformEnthaeltPersistence (P : Katalog.Plattform) :
    P.katalog.enthaelt .persistence := by
  cases P <;>
    change .persistence ∈ (Katalog.ZielZeilen ++ .persistence :: _ : List Katalog.Zeile)
  all_goals exact List.mem_append.mpr (Or.inr (List.Mem.head _))

/-- The elaborated image is the fixed loader image on the selected target, hence valid. -/
theorem xBildGueltig (p : Fragment) (P : Katalog.Plattform) :
    (p.einheit P).bild.gueltig (p.einheit P).katalog.plattform.ziel := by
  change Ast.Semantik.bild.gueltig P.ziel
  rcases Katalog.ziele_gut P with ⟨_, _, _, _, _, _, _, _, _, helf⟩
  refine ⟨helf, ?_, ?_⟩
  · intro a byte present
    change (if a = 0 then some 0 else none) = some byte at present
    split at present
    · subst a
      exact Nat.pow_pos (Nat.zero_lt_succ _)
    · cases present
  · intro entry mem
    have entryZero : entry = 0 := List.mem_singleton.mp mem
    subst entry
    exact ⟨0, rfl⟩

/-- Every elaborated fragment has an ideal run. -/
theorem xIdealLauf (p : Fragment) (P : Katalog.Plattform) :
    ∃ ρ : Maschine.I.Lauf (p.einheit P), Maschine.I.Laeufe _ ρ := by
  obtain ⟨_, _, _, fair⟩ := Katalog.katalog_nichtLeer _ (Katalog.Plattform.katalog_wohlgeformt P)
  have hbild : (p.einheit P).bild.gueltig (p.einheit P).katalog.plattform.ziel :=
    xBildGueltig p P
  obtain ⟨s, hstart⟩ := Katalog.zulStart_erfuellbar fair.hardware hbild
  obtain ⟨ρ, hρ, _, _⟩ := Maschine.I.lauf_mit_hw (E := p.einheit P)
    fair.hardware hstart fair.konform rfl
  exact ⟨ρ, hρ⟩

/-- Every elaborated fragment has an ideal run that crashes at the first cut. -/
theorem xAbsturzLauf (p : Fragment) (P : Katalog.Plattform) :
    ∃ ρ : Maschine.I.Lauf (p.einheit P),
      Maschine.I.Laeufe _ ρ ∧ ρ.zeit.spur 0 = some (.absturz, Maschine.absturzSpur) ∧
        Maschine.AbsturzSchritt (p.einheit P).einrichtung.persistenzRegion
          (p.einheit P).einrichtung.wiederanlauf
          (p.einheit P).katalog ρ.hw 0 (ρ.zeit.zustand 0)
          Maschine.absturzSpur (ρ.zeit.zustand 1) := by
  obtain ⟨_, _, _, fair⟩ := Katalog.katalog_nichtLeer _ (Katalog.Plattform.katalog_wohlgeformt P)
  have hbild : (p.einheit P).bild.gueltig (p.einheit P).katalog.plattform.ziel :=
    xBildGueltig p P
  obtain ⟨s, hstart⟩ := Katalog.zulStart_erfuellbar fair.hardware hbild
  obtain ⟨crashHw, fairCrash, offer⟩ :=
    Maschine.fairer_absturz_erfuellbar fair (xPlattformEnthaeltPersistence P) 0
  obtain ⟨ρ, hρ, _, hwEq⟩ := Maschine.I.lauf_mit_hw (E := p.einheit P)
    fairCrash.hardware hstart fairCrash.konform rfl
  have offer' : Maschine.AbsturzAngeboten P.katalog ρ.hw 0 := by
    rw [hwEq]
    exact offer
  obtain ⟨hspur, hstep⟩ := Maschine.I.absturz_am_schnitt _ ρ offer'
  exact ⟨ρ, hρ, hspur, hstep⟩

/-- Every declared predicate holds at every time of every ideal run of a
    checker-accepted elaborated fragment. -/
theorem xGiltImmer (p : Fragment) (e : XUmgebung) (qs : List XPraedikat)
    (ok : pruefeEinheitX p e qs = true) (P : Katalog.Plattform)
    (ρ : Maschine.I.Lauf (p.einheit P))
    (hρ : Maschine.I.Laeufe _ ρ) (t : Nat) (q : XPraedikat)
    (hmem : q ∈ qs) : q.gilt (ρ.zeit.zustand t) e := by
  induction t with
  | zero =>
    rw [hρ.2.2.2.1]
    show q.haelt p.speicher.initial e
    exact pruefeEinheitX_start _ _ _ ok q hmem
  | succ t ih =>
    cases ρ.zeit.takt t with
    | wartet label _ _ =>
      rw [(ρ.zeit.wartet label).1]
      exact ih
    | schritt _ step =>
      cases step with
      | kontext _ _ hregel haus =>
        obtain ⟨b, hb_head, hb_ideal⟩ := hregel
        exact xKontextSchritt_erhaelt _ _ _ ok _ hb_head hb_ideal haus q hmem ih
      | antwort _ h =>
        exact xAntwortSchritt_erhaelt h q e ih
      | interrupt _ h =>
        exact xInterruptSchritt_erhaelt h q e ih
      | absturz h =>
        exact xAbsturzSchritt_startet _ _ _ ok _ h rfl q hmem
      | iommu => exact (Bool.false_ne_true (by assumption)).elim

/-- Every declared predicate holds at every loaded state of every
    implementation run of a checker-accepted elaborated fragment. -/
theorem xImplGiltImmer (p : Fragment) (e : XUmgebung) (qs : List XPraedikat)
    (ok : pruefeEinheitX p e qs = true) (P : Katalog.Plattform)
    (h : Katalog.Umgebung) (ρ : Maschine.Lauf (p.einheit P))
    (hρ : Maschine.Laeufe _ h ρ) (t : Nat) (s : Zustand)
    (hs : ρ.zeit.zustand t = some s) (q : XPraedikat)
    (hmem : q ∈ qs) : q.gilt s e := by
  induction t generalizing s with
  | zero =>
    intro s hs
    have hload : ρ.zeit.zustand 0 = (p.einheit P).laden ρ.start (h.lade (p.einheit P).bild) :=
      hρ.2.2.2.1
    rw [hload] at hs
    have hinit : s.initial = p.speicher.initial := xLadenInitial p P hs
    have hq0 := pruefeEinheitX_start p e qs ok q hmem
    simp only [XPraedikat.gilt]
    rw [hinit]
    exact hq0
  | succ t ih =>
    intro s' hs'
    cases hzt : ρ.zeit.zustand t with
    | none =>
      have hnone : ρ.zeit.zustand (t + 1) = none := by
        cases htakt : ρ.zeit.takt t with
        | wartet _ heq _ => rw [heq, hzt]
        | schritt _ h =>
          rw [hzt] at h
          cases h
      cases hnone.symm.trans hs'
    | some s =>
      cases htakt : ρ.zeit.takt t with
      | wartet _ heq _ =>
        rw [heq, hzt] at hs'
        have hss : s = s' := by cases hs'; rfl
        subst hss
        exact ih s hzt q hmem
      | schritt _ h =>
        rw [hzt, hs'] at h
        cases h with
        | schritt hstep =>
          cases hstep with
          | kontext _ _ hregel haus =>
            obtain ⟨b, hb_head, hb_impl⟩ := hregel
            exact xKontextSchrittImpl_erhaelt _ _ _ ok _ hb_head hb_impl haus q hmem
              (ih s hzt q hmem)
          | antwort _ h =>
            exact xAntwortSchritt_erhaelt h q e (ih s hzt q hmem)
          | interrupt _ h =>
            exact xInterruptSchritt_erhaelt h q e (ih s hzt q hmem)
          | absturz h =>
            exact xAbsturzSchritt_startet _ _ _ ok _ h rfl q hmem
          | iommu => exact (Bool.false_ne_true (by assumption)).elim

/-- SOUNDNESS: a checker-accepted fragment keeps its extended predicates over
    ideal and implementation runs. -/
theorem xInvariantSound (p : Fragment) (e : XUmgebung) (qs : List XPraedikat)
    (ok : pruefeEinheitX p e qs = true) (P : Katalog.Plattform) :
    XLaeufeWahr (p.einheit P) e qs := by
  refine ⟨?_, ?_⟩
  · intro ρ hρ t q hq
    exact xGiltImmer p e qs ok P ρ hρ t.val q hq
  · intro h ρ hρ t s hs q hq
    exact xImplGiltImmer p e qs ok P h ρ hρ t s hs q hq

/-- The soundness sentence holds. -/
theorem xInvariantSound_beweist : XInvariantSoundAussage :=
  fun p e qs ok P => xInvariantSound p e qs ok P

/-- A refused loader premise exhibits a violated predicate on its content. -/
theorem xStartVerletzt (inhalt : Zelle → Int) (e : XUmgebung) (qs : List XPraedikat)
    (h : pruefeStartX inhalt e qs = false) : ∃ q ∈ qs, ¬ q.haelt inhalt e := by
  induction qs with
  | nil =>
    simp only [pruefeStartX, List.all_nil] at h
    exact (Bool.false_ne_true h.symm).elim
  | cons q qs ih =>
    have hcons : (q.werteAus inhalt e && pruefeStartX inhalt e qs) = false := h
    by_cases hA : q.werteAus inhalt e = true
    · have hB : pruefeStartX inhalt e qs = false := by
        cases hBv : pruefeStartX inhalt e qs with
        | true => rw [hA, hBv] at hcons; exact (Bool.false_ne_true hcons.symm).elim
        | false => rfl
      obtain ⟨r, hr, hviol⟩ := ih hB
      exact ⟨r, List.mem_cons.mpr (Or.inr hr), hviol⟩
    · refine ⟨q, List.mem_cons.mpr (Or.inl rfl), fun hh => hA ?_⟩
      exact (XPraedikat.werteAus_richtig q inhalt e).mpr hh

/-- A refused footprint exhibits a written observed cell. -/
theorem xZelleSchreibt (zs : List Zelle) (schreibt : Zelle → Bool)
    (h : (zs.all fun z => decide (schreibt z = false)) = false) :
    ∃ z ∈ zs, schreibt z = true := by
  induction zs with
  | nil =>
    simp only [List.all_nil] at h
    exact (Bool.false_ne_true h.symm).elim
  | cons z zs ih =>
    have hcons : (decide (schreibt z = false) &&
      (zs.all fun z => decide (schreibt z = false))) = false := h
    by_cases hd : decide (schreibt z = false) = true
    · have hrest : (zs.all fun z => decide (schreibt z = false)) = false := by
        cases hr : (zs.all fun z => decide (schreibt z = false)) with
        | true => rw [hd, hr] at hcons; exact (Bool.false_ne_true hcons.symm).elim
        | false => rfl
      obtain ⟨w, hw, htrue⟩ := ih hrest
      exact ⟨w, List.mem_cons.mpr (Or.inr hw), htrue⟩
    · cases hsz : schreibt z with
      | true => exact ⟨z, List.mem_cons.mpr (Or.inl rfl), hsz⟩
      | false => exact absurd hsz (fun heq => hd (decide_eq_true_eq.mpr heq))

/-- A refused command premise exhibits a command writing an observed cell. -/
theorem xSchreibtVerletzt (qs : List XPraedikat) (e : XUmgebung)
    (schreibt : Zelle → Bool)
    (h : pruefeBefehlErhaltX qs e schreibt = false) :
    ∃ q ∈ qs, ∃ z ∈ q.beobachtet e, schreibt z = true := by
  induction qs with
  | nil =>
    simp only [pruefeBefehlErhaltX, List.all_nil] at h
    exact (Bool.false_ne_true h.symm).elim
  | cons q qs ih =>
    have hcons : (((q.beobachtet e).all fun z => decide (schreibt z = false)) &&
      pruefeBefehlErhaltX qs e schreibt) = false := h
    by_cases hA : ((q.beobachtet e).all fun z => decide (schreibt z = false)) = true
    · have hB : pruefeBefehlErhaltX qs e schreibt = false := by
        cases hBv : pruefeBefehlErhaltX qs e schreibt with
        | true => rw [hA, hBv] at hcons; exact (Bool.false_ne_true hcons.symm).elim
        | false => rfl
      obtain ⟨r, hr, z, hz, htrue⟩ := ih hB
      exact ⟨r, List.mem_cons.mpr (Or.inr hr), z, hz, htrue⟩
    · have hA' : ((q.beobachtet e).all fun z => decide (schreibt z = false)) = false := by
        cases hv : ((q.beobachtet e).all fun z => decide (schreibt z = false)) with
        | true => exact (hA hv).elim
        | false => rfl
      obtain ⟨z, hz, htrue⟩ := xZelleSchreibt _ _ hA'
      exact ⟨q, List.mem_cons.mpr (Or.inl rfl), z, hz, htrue⟩

/-- A refused code premise exhibits a command writing an observed cell. -/
theorem xCodeVerletzt (p : Fragment) (e : XUmgebung) (qs : List XPraedikat)
    (h : p.code.all (fun b => pruefeBefehlErhaltX qs e b.schreibtMoeglich) = false) :
    ∃ b ∈ p.code, ∃ q ∈ qs, ∃ z ∈ q.beobachtet e, b.schreibtMoeglich z = true := by
  suffices aux : ∀ bs : List Befehl,
      bs.all (fun b => pruefeBefehlErhaltX qs e b.schreibtMoeglich) = false →
      ∃ b ∈ bs, ∃ q ∈ qs, ∃ z ∈ q.beobachtet e, b.schreibtMoeglich z = true from
    aux p.code h
  intro bs hbs
  induction bs with
  | nil =>
    simp only [List.all_nil] at hbs
    exact (Bool.false_ne_true hbs.symm).elim
  | cons b bs ih =>
    have hcons : (pruefeBefehlErhaltX qs e b.schreibtMoeglich &&
      bs.all (fun b => pruefeBefehlErhaltX qs e b.schreibtMoeglich)) = false := hbs
    by_cases hA : pruefeBefehlErhaltX qs e b.schreibtMoeglich = true
    · have hB : bs.all (fun b => pruefeBefehlErhaltX qs e b.schreibtMoeglich) = false := by
        have hne : ¬ bs.all (fun b => pruefeBefehlErhaltX qs e b.schreibtMoeglich) = true := by
          intro hT
          rw [hA, hT] at hcons
          exact Bool.false_ne_true hcons.symm
        cases heq : bs.all (fun b => pruefeBefehlErhaltX qs e b.schreibtMoeglich) with
        | true => exact (hne heq).elim
        | false => rfl
      obtain ⟨c, hc, q, hq, z, hz, htrue⟩ := ih hB
      exact ⟨c, List.mem_cons.mpr (Or.inr hc), q, hq, z, hz, htrue⟩
    · have hA' : pruefeBefehlErhaltX qs e b.schreibtMoeglich = false := by
        cases heq : pruefeBefehlErhaltX qs e b.schreibtMoeglich with
        | true => exact (hA heq).elim
        | false => rfl
      obtain ⟨q, hq, z, hz, htrue⟩ := xSchreibtVerletzt qs e _ hA'
      exact ⟨b, List.mem_cons.mpr (Or.inl rfl), q, hq, z, hz, htrue⟩

/-- COMPLETENESS: a refused fragment violates a predicate at a constructed
    cut or writes an observed cell. -/
theorem xInvariantComplete (p : Fragment) (e : XUmgebung) (qs : List XPraedikat)
    (P : Katalog.Plattform) (h : pruefeEinheitX p e qs = false) :
    (∃ ρ : Maschine.I.Lauf (p.einheit P), Maschine.I.Laeufe _ ρ ∧
      ∃ t : Maschine.I.Schnitt _ ρ, ∃ q ∈ qs, ¬ q.gilt (ρ.zeit.zustand t.val) e)
    ∨ (∃ b ∈ p.code, ∃ q ∈ qs, ∃ z ∈ q.beobachtet e, b.schreibtMoeglich z = true) := by
  by_cases hstart : pruefeStartX p.speicher.initial e qs = true
  · by_cases hrestart : pruefeNeustartX qs e = true
    · have hcode : p.code.all (fun b => pruefeBefehlErhaltX qs e b.schreibtMoeglich) = false := by
        have hunfold : (pruefeStartX p.speicher.initial e qs &&
            pruefeNeustartX qs e &&
            p.code.all (fun b => pruefeBefehlErhaltX qs e b.schreibtMoeglich)) = false := h
        rw [hstart, hrestart] at hunfold
        simp only [Bool.true_and] at hunfold
        exact hunfold
      exact Or.inr (xCodeVerletzt p e qs hcode)
    · have hrestartF : pruefeNeustartX qs e = false := by
        cases hv : pruefeNeustartX qs e with
        | true => exact (hrestart hv).elim
        | false => rfl
      have hneustart : pruefeStartX (fun _ => 0) e qs = false := hrestartF
      obtain ⟨q, hq, hviol⟩ := xStartVerletzt _ _ _ hneustart
      obtain ⟨ρ, hρ, hspur, hstep⟩ := xAbsturzLauf p P
      have hw0 : (p.einheit P).einrichtung.wiederanlauf.initial = fun _ _ => 0 := rfl
      have h1 : (ρ.zeit.zustand 1).initial = (fun _ => 0) := by
        have hns := hstep.neustart.2.2.2.1
        rw [hw0] at hns
        exact hns
      refine Or.inl ⟨ρ, hρ, ⟨1, Or.inr ⟨0, (_, _), rfl, hspur⟩⟩, q, hq, ?_⟩
      intro hg
      apply hviol
      simp only [XPraedikat.gilt] at hg
      rw [h1] at hg
      exact hg
  · have hstartF : pruefeStartX p.speicher.initial e qs = false := by
      cases hv : pruefeStartX p.speicher.initial e qs with
      | true => exact (hstart hv).elim
      | false => rfl
    obtain ⟨q, hq, hviol⟩ := xStartVerletzt _ _ _ hstartF
    obtain ⟨ρ, hρ⟩ := xIdealLauf p P
    have hinit : (ρ.zeit.zustand 0).initial = p.speicher.initial := by
      rw [hρ.2.2.2.1]
      rfl
    refine Or.inl ⟨ρ, hρ, ⟨0, Or.inl rfl⟩, q, hq, ?_⟩
    intro hg
    apply hviol
    simp only [XPraedikat.gilt] at hg
    rw [hinit] at hg
    exact hg

/-- The completeness sentence holds. -/
theorem xInvariantComplete_beweist : XInvariantCompleteAussage :=
  fun p e qs P h => xInvariantComplete p e qs P h

end Gabbro.Core.Ast.Semantik
