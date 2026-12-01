/-
  File:      core/Core/Ast/Expression/XKind/Laeufe.lean
  Subject:   SOUNDNESS of the extended predicates over runs.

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
  Completeness lives in `Core/Ast/Expression/XKind/LaeufeVollstaendig`.

  The fifteen accepted programs of `Anschluss` are the `…SoundErfuellbar`
  witnesses of the soundness sentence.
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
  obtain ⟨rahmen, _, _, _, hfa, _, heq⟩ := haus
  rw [heq]
  have hvu : _ := xFuehrtAus_initial rahmen hfa
  rcases Classical.em b.Privat with hpriv | hpriv
  · have hu : si = b.nach c s := ((b.ideal_privat hpriv c s w [plan] si).mp hideal').2
    have hfoot : ∀ z ∈ q.beobachtet e, b.schreibtMoeglich z = false :=
      fun z hz => pruefeBefehlErhaltX_richtig qs e _ q hmem hbef z hz
    have hnach : q.gilt (b.nach c s) e := XPraedikat.gilt_nachX q e b c s hfoot hq
    rw [← hu] at hnach
    exact q.gilt_of_initial _ _ _ (rahmen.initial.trans hvu.symm) hnach
  · exact q.gilt_of_initial _ _ _ hvu.symm hq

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
  obtain ⟨rahmen, _, _, _, hfa, _, heq⟩ := haus
  rw [heq]
  have hvu : _ := xFuehrtAus_initial rahmen hfa
  rcases Classical.em b.Privat with hpriv | hpriv
  · have hu : si = b.nach c s := ((b.impl_privat hpriv c s w [plan] si).mp himpl').2
    have hfoot : ∀ z ∈ q.beobachtet e, b.schreibtMoeglich z = false :=
      fun z hz => pruefeBefehlErhaltX_richtig qs e _ q hmem hbef z hz
    have hnach : q.gilt (b.nach c s) e := XPraedikat.gilt_nachX q e b c s hfoot hq
    rw [← hu] at hnach
    exact q.gilt_of_initial _ _ _ (rahmen.initial.trans hvu.symm) hnach
  · exact q.gilt_of_initial _ _ _ hvu.symm hq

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
  exact q.gilt_of_initial _ s _ rfl hq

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
  exact q.gilt_of_initial _ s _ rfl hq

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
  revert s hs
  induction t with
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
        exact ih s hzt
      | schritt _ h =>
        rw [hzt, hs'] at h
        cases h with
        | schritt hstep =>
          cases hstep with
          | kontext _ _ hregel haus =>
            obtain ⟨b, hb_head, hb_impl⟩ := hregel
            exact xKontextSchrittImpl_erhaelt _ _ _ ok _ hb_head hb_impl haus q hmem
              (ih s hzt)
          | antwort _ h =>
            exact xAntwortSchritt_erhaelt h q e (ih s hzt)
          | interrupt _ h =>
            exact xInterruptSchritt_erhaelt h q e (ih s hzt)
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

end Gabbro.Core.Ast.Semantik
