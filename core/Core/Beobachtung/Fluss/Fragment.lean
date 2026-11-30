module

public import Core.Beobachtung.Satz
public import Core.Katalog.Rows.HardwareCore.Proofs
public import Core.Beobachtung.Fluss.Quellfragment
public import Core.Beobachtung.Fluss.Beschriftung.Beweise.Ausgabe
public import Core.Verfeinerung.Formen.Familie

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine
open Ast.Semantik (Fragment Befehl LokalFamilie)

def FamilienNI (familie : LokalFamilie) : Prop :=
  ∀ (p : Fragment) (plattform : Plattform) (f : Befehl), f.familie = familie →
    RegelFluss (p.einheit plattform) f → RegelNIPflichtCore (E := p.einheit plattform) f

/-- **Information flow of the access instructions** (MK-04, open): a load, a store and an atomic update keep the
    coupling of two runs when the unit's flow rule holds for them. The flow rule of the labelled unit refuses an
    access instruction (`Befehl.FlussRegel`: the label rule of a memory event is MK-13), so this statement is
    about the unit that labels nothing; a load whose cell label the observer sees is covered only through that
    premise. Difficulty: schwer. Sketch: the step of a store records its written cell in the plan, which
    `PlanSicht` shows for a public cell, and the successor frame is `uebertrag` of publicly equal frames; a load
    puts the value of its reads-from source into the frame, which the coupled runs choose equal for a public
    cell (the graph-level coupling of MK-13). -/
def ZugriffNIAussage : Prop :=
  FamilienNI .zugriff

def ProtokollwahlNI (form : SchrittWahl PUnit → Prop) : Prop :=
  ∀ (p : Fragment) (plattform : Plattform),
    let E := p.einheit plattform
    ∀ {h₁ h₂ ρ₁ ρ₂}, VergleichCore E h₁ h₂ ρ₁ ρ₂ → ∀ predictor t w spur,
      ρ₁.zeit.spur t = some (w, spur) → form w →
      Kopplung E ρ₁ ρ₂ predictor t t → Kopplung E ρ₁ ρ₂ predictor (t + 1) (t + 1)

/-- The selected loader hardware row yields the canonical initial state of this fragment. Only the target and
    the loader row are used, so the environment rows are not a premise (§2.4). -/
theorem fragment_geladen (p : Fragment) (plattform : Plattform) {h : Umgebung}
    {s : AussenStart} (hardware : HardwareCore (p.einheit plattform).katalog h)
    (zul : (p.einheit plattform).ZulStart h s) :
    (p.einheit plattform).laden s (h.lade (p.einheit plattform).bild) =
      some (I.startzustand (p.einheit plattform) s).2 := by
  have gueltig : Ast.Semantik.bild.gueltig h.ziel := hardware.ziel.symm ▸ zul.1
  have zeile := hardware.lader Ast.Semantik.bild gueltig
  have start : (h.lade Ast.Semantik.bild).starts 0 = some 0 := lader_start zeile 0
  have byte : (h.lade Ast.Semantik.bild).bytes 0 = some 0 := (zeile.2.1 0 0 rfl).2
  change Ast.Semantik.laden p.eingang p.eintritte p.speicher plattform s (h.lade Ast.Semantik.bild)
    none (p.oeffentlicheKanaele s) = _
  rw [Ast.Semantik.laden_offen (kanaele := p.oeffentlicheKanaele s), if_pos ⟨start, byte⟩]
  rfl

/-- Hardware-core fragment runs always have a state: the loader row is already a `HardwareCore`
    row and steps preserve definedness. Supplies the right-hand state for coupling proofs. -/
theorem fragment_zustand_some_core {p : Fragment} {plattform : Plattform}
    {h : Umgebung} {ρ : Lauf (p.einheit plattform)} (lauf : LaeufeCore (p.einheit plattform) h ρ) (t : Nat) :
    ∃ s, ρ.zeit.zustand t = some s := by
  induction t with
  | zero =>
    refine ⟨(I.startzustand (p.einheit plattform) ρ.start).2, ?_⟩
    rw [lauf.anfang]
    exact fragment_geladen p plattform lauf.1 lauf.2.2.1
  | succ t ih =>
    obtain ⟨s, hs⟩ := ih
    have ht := ρ.zeit.takt t
    rw [hs] at ht
    cases ht with
    | schritt _ step =>
      cases hn : ρ.zeit.zustand (t + 1) with
      | none =>
        rw [hn] at step
        cases step
      | some n =>
        rw [hn] at step
        cases step with
        | schritt _ => exact ⟨n, rfl⟩
    | wartet _ gleich _ =>
      exact ⟨s, gleich⟩

/-- Full fragment runs are hardware-core runs, so they inherit definedness. -/
theorem fragment_zustand_some {p : Fragment} {plattform : Plattform}
    {h : Umgebung} {ρ : Lauf (p.einheit plattform)} (lauf : Laeufe (p.einheit plattform) h ρ) (t : Nat) :
    ∃ s, ρ.zeit.zustand t = some s :=
  fragment_zustand_some_core lauf.core t

/-- The head a run steps at time `t` is frame-only, when the head of the stepping state is. -/
theorem privat_am_kopf {p : Fragment} {plattform : Plattform} {ρ : Lauf (p.einheit plattform)} {t : Nat}
    {c : Kontext} {s : Ast.Semantik.Zustand} {f : Befehl}
    (zustand : ρ.zeit.zustand t = some s) (kopf : (p.einheit plattform).system.kopf s c = some f)
    (privat : f.Privat) :
    ∀ s b, ρ.zeit.zustand t = some s → (p.einheit plattform).system.kopf s c = some b → b.Privat := by
  intro s b hs hb
  rw [zustand] at hs
  have gleich := Option.some.inj hs
  subst gleich
  rw [kopf] at hb
  exact (Option.some.inj hb) ▸ privat

/-- A frame-only context step contributes exactly the journal observations. -/
theorem fragment_kontext_schritt_ausgabe
    (p : Fragment) (plattform : Plattform)
    {ρ : Lauf (p.einheit plattform)} {predictor t c w spur} {s n : Ast.Semantik.Zustand}
    (privat : ∀ s b, ρ.zeit.zustand t = some s → (p.einheit plattform).system.kopf s c = some b → b.Privat)
    (tick : ρ.zeit.spur t = some (.kontext c w, spur))
    (hS : ρ.zeit.zustand t = some s) (hN : ρ.zeit.zustand (t + 1) = some n) :
    schrittBeob ρ predictor t = ausgabeBeob (p.einheit plattform) c (s.lokal c) (n.lokal c) := by
  classical
  cases spur with
  | mk speicher aussen =>
    have recorded := ρ.zeit.takt t
    rw [hS, hN] at recorded
    cases recorded with
    | wartet label _ _ =>
      cases label.symm.trans tick
    | schritt label transition =>
      rw [tick] at label
      injection label with evEq
      subst evEq
      cases transition with
      | schritt impl =>
        cases impl with
        | kontext _ _ regel aus =>
          unfold System.ImplSchritt at regel
          rcases regel with ⟨b, kopfB, implB⟩
          change Befehl.impl b c s w _ _ at implB
          obtain ⟨hspur, _, hstatus, _, _, _, _, _, hgraph, hbuchung, _, _, _, _, _, _⟩ :=
            b.vollzug_genau_privat (privat s b hS kopfB) (w := w) implB aus
          cases hspur
          obtain ⟨_, hnach⟩ := (b.impl_privat (privat s b hS kopfB) c s w _ _).1 implB
          have nBuchung : n.buchung = s.buchung := by
            rw [hbuchung, hnach]; rfl
          have hStatus : ∀ d, n.status d = s.status d := by
            intro d
            rw [hstatus, hnach]; rfl
          have hCommit : commitBeob (Form := Befehl) (p.einheit plattform).katalog.plattform s n = [] := by
            rw [commitBeob, nBuchung, List.drop_length, List.filterMap_nil]
          have hZeit : zeitBeob ρ c (s.lokal c) (n.lokal c) = [] := by
            rfl
          have hKontext : kontextBeob ρ predictor t c s n ⟨[], []⟩ =
              ausgabeBeob (p.einheit plattform) c (s.lokal c) (n.lokal c) := by
            rw [kontextBeob]
            dsimp only
            rw [hCommit, hZeit, kopfB]
            have hSpek : (p.einheit plattform).katalog.plattform.spekulationshuelle.zugriffe
                ((p.einheit plattform).fluss.spekulativ b (s.lokal c) predictor) = [] := by
              cases plattform <;> rfl
            have hKonstant : (p.einheit plattform).fluss.konstantzeit b = false := by
              rfl
            simp only [hSpek, hKonstant, Bool.false_eq_true, if_false, List.map_nil,
              List.nil_append, List.append_nil]
          have hEnde : ∀ d, (neuBeendet s n (p.einheit plattform).etiketten d).isSome = false := by
            intro d
            rw [neuBeendet, hStatus d]
            cases hst : s.status d <;> rfl
          have hKeinEnde : ¬ ∃ d, (neuBeendet s n (p.einheit plattform).etiketten d).isSome = true := by
            rintro ⟨d, hd⟩
            rw [hEnde d] at hd
            cases hd
          rw [schrittBeob, tick, hS, hN]
          simp only [List.filterMap_nil, List.flatMap_nil, List.nil_append, hKontext,
            hKeinEnde, if_false, List.append_nil]

/-- Same-cut offers select matching frame-only steps and append equivalent public events. -/
theorem rahmenschritt_koppelt
    {p : Fragment} {plattform : Plattform} {h₁ h₂ : Umgebung} {ρ₁ ρ₂ : Lauf (p.einheit plattform)}
    (vergleich : VergleichCore (p.einheit plattform) h₁ h₂ ρ₁ ρ₂)
    {f : Befehl} {predictor : Praediktor} {t : Nat} {c : Kontext} {w : PUnit}
    {spur : SchrittSpur Ast.Semantik.Zelle Int} {vor : Ast.Semantik.Zustand}
    (zustand : ρ₁.zeit.zustand t = some vor)
    (kopf : (p.einheit plattform).system.kopf vor c = some f)
    (spurGlied : ρ₁.zeit.spur t = some (.kontext c w, spur))
    (keineAntwort₂ : ∀ a sp, ρ₂.zeit.spur t ≠ some (.antwort a, sp))
    (privat : f.Privat)
    (fluss : RegelFluss (p.einheit plattform) f)
    (kopplung : Kopplung (p.einheit plattform) ρ₁ ρ₂ predictor t t) :
    Kopplung (p.einheit plattform) ρ₁ ρ₂ predictor (t + 1) (t + 1) := by
  classical
  obtain ⟨cov, st, len⟩ := kopplung
  obtain ⟨w₂, zustand₂⟩ := fragment_zustand_some_core vergleich.rechts t
  have quellGleich := (st vor w₂ zustand zustand₂).1
  obtain ⟨⟨lokGleich, _, initialGleich, rechteGleich, leihenGleich, antwortGleich⟩,
    epocheEq, geliefertEq, kerneEq, statusEq, softwareEq⟩ := st vor w₂ zustand zustand₂
  have kopf₂ : (p.einheit plattform).system.kopf w₂ c = some f := by
    exact (Fragment.kopf_aus_sicht p plattform lokGleich statusEq c).symm.trans kopf
  -- left step analysis
  have takt₁ := ρ₁.zeit.takt t
  rw [spurGlied, zustand] at takt₁
  generalize nachEq₁ : ρ₁.zeit.zustand (t + 1) = nach₁ at takt₁
  cases takt₁ with
  | wartet label _ _ => cases label
  | schritt label step =>
    cases label
    cases step with
    | schritt impl =>
      cases impl with
      | kontext keinAbsturz₁ bereit₁ regel₁ aus₁ =>
        rename_i left_u left_plan
        obtain ⟨f₁, kopf₁, impl₁rule⟩ := regel₁
        have ff : f = f₁ := Option.some.inj (kopf.symm.trans kopf₁)
        subst ff
        obtain ⟨hspur₁, hlokal₁, hstatus₁, _, hantworten₁, hverbraucht₁, _, hinitial₁, _,
          hbuchung₁, hrechte₁, hgeliefert₁, hleihen₁, hepoche₁, hverworfen₁, _⟩ :=
          f.vollzug_genau_privat privat (w := w) impl₁rule aus₁
        have transfer₁ := (f.impl_privat privat c vor w _ _).1 impl₁rule
        obtain ⟨hplan₁, hnach₁⟩ := transfer₁
        subst hnach₁
        -- same-index offers
        have crashEq : (ρ₁.hw.angebot t).crash = (ρ₂.hw.angebot t).crash :=
          congrArg (fun p => (p.1 t).2.2.2.2.2.1) vergleich.politik
        have coreEq : (ρ₁.hw.angebot t).core = (ρ₂.hw.angebot t).core :=
          congrArg (fun p => (p.1 t).1) vergleich.politik
        have auswahlEq : (ρ₁.hw.angebot t).zustellAuswahl = (ρ₂.hw.angebot t).zustellAuswahl := by
          have signale : (ρ₁.hw.angebot t).interrupts = (ρ₂.hw.angebot t).interrupts :=
            congrArg (fun p => (p.1 t).2.2.1) vergleich.politik
          simp only [Gelegenheit.zustellAuswahl, Gelegenheit.interruptAuswahl, Gelegenheit.zustellSignal, signale]
        have crash₂ : (ρ₂.hw.angebot t).crash = false := by
          rw [← crashEq]; exact keinAbsturz₁
        have bereit₂ : KannSchreiten ρ₂.hw t c w₂ := by
          obtain ⟨k, geleg₁, kern₁, stat₁⟩ := bereit₁
          refine ⟨k, ?_, ?_, ?_⟩
          · show (ρ₂.hw.angebot t).core = some k
            rw [← coreEq]; exact geleg₁
          · show (w₂.kerne k).laeuft = some c
            rw [← kerneEq]; exact kern₁
          · show w₂.status c = .laeuft
            rw [← statusEq]; exact stat₁
        have aus₂ : FuehrtSchrittAus (p.einheit plattform).einrichtung t c w₂ (f.nach c w₂)
            (f.plan (w₂.lokal c) 0) ⟨[], []⟩ (f.maschinennach t c w₂ (f.nach c w₂)) :=
          f.vollzug _ t c w₂ privat
        have regel₂ : (p.einheit plattform).system.ImplSchritt c w₂ w [f.plan (w₂.lokal c) 0]
            (f.nach c w₂) :=
          ⟨f, kopf₂, (f.impl_privat privat c w₂ w [f.plan (w₂.lokal c) 0] (f.nach c w₂)).2 ⟨rfl, rfl⟩⟩
        have step₂ : ImplSchritt (p.einheit plattform).einrichtung (p.einheit plattform).system
            (p.einheit plattform).katalog ρ₂.hw t w₂
            (.kontext c w, ⟨[], []⟩) (f.maschinennach t c w₂ (f.nach c w₂)) :=
          .kontext crash₂ bereit₂ regel₂ aus₂
        -- no interrupt offer on either side: a core opportunity is present
        have auswahl₁none : (ρ₁.hw.angebot t).zustellAuswahl = none := by
          obtain ⟨k, geleg₁, _, _⟩ := bereit₁
          have core₁ : (ρ₁.hw.angebot t).core = some k := geleg₁
          cases haus : (ρ₁.hw.angebot t).zustellAuswahl with
          | some _ =>
            have res := (vergleich.links.2.1.2 t).interrupt_reserviert haus
            rw [res.1] at core₁
            cases core₁
          | none => rfl
        have auswahl₂none : (ρ₂.hw.angebot t).zustellAuswahl = none := by
          rw [← auswahlEq]; exact auswahl₁none
        -- right tick: pause is impossible, kinds other than context are ruled out
        have takt₂ := ρ₂.zeit.takt t
        rw [zustand₂] at takt₂
        generalize nachEq₂ : ρ₂.zeit.zustand (t + 1) = nach₂ at takt₂
        cases takt₂ with
        | wartet _ _ hp =>
          exact (hp _ _ (Lauffolge.schritt step₂)).elim
        | schritt label₂ step₂' =>
          rename_i ev₂
          cases ev₂ with
          | mk wahl₂ sp₂ =>
            cases wahl₂ with
            | kontext c₂ w₂' =>
              cases step₂' with
              | schritt impl₂' =>
                cases impl₂' with
                | kontext _ bereit₂' regel₂' aus₂' =>
                  obtain ⟨f₂, kopf₂', impl₂'rule⟩ := regel₂'
                  -- both sides run the context the same core runs: the opportunities and the cores coincide
                  have c_eq : c₂ = c := by
                    obtain ⟨k₁, geleg₁, kern₁, _⟩ := bereit₁
                    obtain ⟨k₂, geleg₂, kern₂, _⟩ := bereit₂'
                    have core₁ : (ρ₁.hw.angebot t).core = some k₁ := geleg₁
                    have core₂ : (ρ₂.hw.angebot t).core = some k₂ := geleg₂
                    have kk : k₁ = k₂ := Option.some.inj (core₁.symm.trans (coreEq.trans core₂))
                    have gleich : (w₂.kerne k₂).laeuft = some c := by
                      rw [← kk, ← kerneEq]
                      exact kern₁
                    exact Option.some.inj (kern₂.symm.trans gleich)
                  rw [c_eq] at kopf₂' impl₂'rule aus₂'
                  have ff₂ : f = f₂ := Option.some.inj (kopf₂.symm.trans kopf₂')
                  subst ff₂
                  obtain ⟨hspur₂, hlokal₂, hstatus₂, _, hantworten₂, hverbraucht₂, _, hinitial₂, _,
                  hbuchung₂, hrechte₂, hgeliefert₂, hleihen₂, hepoche₂, hverworfen₂, _⟩ :=
                  f.vollzug_genau_privat privat (w := w₂') impl₂'rule aus₂'
                  have htrans₂ := (f.impl_privat privat c w₂ w₂' _ _).1 impl₂'rule
                  obtain ⟨hplan₂, hnach₂⟩ := htrans₂
                  subst hnach₂
                  have formuliert₁ : FormSchritt (p.einheit plattform) f c vor w
                      (f.plan (vor.lokal c) 0) (f.nach c vor) :=
                    ⟨kopf, (f.ideal_privat privat c vor w _ _).2 ⟨rfl, rfl⟩⟩
                  have formuliert₂ : FormSchritt (p.einheit plattform) f c w₂ w₂'
                      (f.plan (w₂.lokal c) 0) (f.nach c w₂) :=
                    ⟨kopf₂, (f.ideal_privat privat c w₂ w₂' _ _).2 ⟨rfl, rfl⟩⟩
                  obtain ⟨lokPost, _, journalEq⟩ := fluss.2 rfl c vor w _ _ w₂ w₂' _ _
                    quellGleich formuliert₁ formuliert₂
                  have tick₂ : ρ₂.zeit.spur t = some (.kontext c w₂', sp₂) := by
                    simpa only [c_eq] using label₂
                  have obs₁ := fragment_kontext_schritt_ausgabe p plattform (predictor := predictor)
                    (privat_am_kopf zustand kopf privat) spurGlied zustand nachEq₁
                  have obs₂ := fragment_kontext_schritt_ausgabe p plattform (predictor := predictor)
                    (privat_am_kopf zustand₂ kopf₂ privat) tick₂ zustand₂ nachEq₂
                  have same : List.Forall₂ (EreignisAequiv (p.einheit plattform).fluss.freigabe)
                      (schrittBeob ρ₁ predictor t) (schrittBeob ρ₂ predictor t) := by
                    rw [obs₁, obs₂, hlokal₁, hlokal₂]
                    exact ausgabeBeob_ausgabeSicht (p.einheit plattform) (fluss.1 _ _ _ _ _ formuliert₁).1
                      (fluss.1 _ _ _ _ _ formuliert₂).1 journalEq
                  apply kopplung_nach_beob ⟨cov, st, len⟩ same
                  · -- state: publicly equal post-states, preserved machine fields
                    intro a b ha hb
                    rw [nachEq₁] at ha
                    rw [nachEq₂] at hb
                    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
                    · rw [(Option.some.inj ha).symm, (Option.some.inj hb).symm, hlokal₁, hlokal₂]
                      exact lokPost.1
                    · intro d
                      have s1 : a.status d = vor.status d := by rw [(Option.some.inj ha).symm, hstatus₁]; rfl
                      have s2 : b.status d = w₂.status d := by rw [(Option.some.inj hb).symm, hstatus₂]; rfl
                      simp only [s1, s2, statusEq]
                    · intro x
                      have i1 : a.initial = vor.initial := by rw [(Option.some.inj ha).symm, hinitial₁]; rfl
                      have i2 : b.initial = w₂.initial := by rw [(Option.some.inj hb).symm, hinitial₂]; rfl
                      simp only [i1, i2]
                      exact initialGleich x
                    · have r1 : a.rechte = vor.rechte := by rw [(Option.some.inj ha).symm, hrechte₁]; rfl
                      have r2 : b.rechte = w₂.rechte := by rw [(Option.some.inj hb).symm, hrechte₂]; rfl
                      simp only [r1, r2]
                      exact rechteGleich
                    · have l1 : a.leihen = vor.leihen := by rw [(Option.some.inj ha).symm, hleihen₁]; rfl
                      have l2 : b.leihen = w₂.leihen := by rw [(Option.some.inj hb).symm, hleihen₂]; rfl
                      simp only [l1, l2]
                      exact leihenGleich
                    · intro d
                      simp only [AntwortSicht]
                      have q1 : a.naechsteAntwort d = vor.naechsteAntwort d := by
                        have e1 : a.antworten = vor.antworten := by rw [(Option.some.inj ha).symm, hantworten₁]; rfl
                        have e2 : a.verworfen = vor.verworfen := by rw [(Option.some.inj ha).symm, hverworfen₁]; rfl
                        have e3 : a.verbraucht = vor.verbraucht := by rw [(Option.some.inj ha).symm, hverbraucht₁]; rfl
                        simp only [Zustand.naechsteAntwort, Zustand.angekommen, e1, e2, e3]
                      have q2 : b.naechsteAntwort d = w₂.naechsteAntwort d := by
                        have e1 : b.antworten = w₂.antworten := by rw [(Option.some.inj hb).symm, hantworten₂]; rfl
                        have e2 : b.verworfen = w₂.verworfen := by rw [(Option.some.inj hb).symm, hverworfen₂]; rfl
                        have e3 : b.verbraucht = w₂.verbraucht := by rw [(Option.some.inj hb).symm, hverbraucht₂]; rfl
                        simp only [Zustand.naechsteAntwort, Zustand.angekommen, e1, e2, e3]
                      rw [q1, q2]
                      exact antwortGleich d
                    · have e1 : a.epoche = vor.epoche := by rw [(Option.some.inj ha).symm, hepoche₁]; rfl
                      have e2 : b.epoche = w₂.epoche := by rw [(Option.some.inj hb).symm, hepoche₂]; rfl
                      simp only [e1, e2, epocheEq]
                    · have g1 : a.geliefert = vor.geliefert := by rw [(Option.some.inj ha).symm, hgeliefert₁]; rfl
                      have g2 : b.geliefert = w₂.geliefert := by rw [(Option.some.inj hb).symm, hgeliefert₂]; rfl
                      simp only [g1, g2, geliefertEq]
                    · have haktEq : (f.plan (vor.lokal c) 0).aktion = (f.plan (w₂.lokal c) 0).aktion := by
                        exact congrArg SchrittPlan.aktion (f.plan_privat_unabhaengig privat _ _ _)
                      obtain ⟨_, _, _, v₁, aktion₁, _, stateEq₁⟩ := aus₁
                      obtain ⟨_, _, _, v₂, aktion₂, _, stateEq₂⟩ := aus₂'
                      subst hspur₁
                      subst hspur₂
                      rcases f.plan_privat_aktion privat (vor.lokal c) with hL | ⟨v1, a1, hL⟩ | ⟨g1, hL⟩ |
                        ⟨v2, k2, hL⟩ | ⟨l3, k3, p3, hL⟩
                      · rw [(List.cons.inj hplan₁).1, hL] at aktion₁
                        have hR : (f.plan (w₂.lokal c) 0).aktion = .intern := haktEq.symm.trans hL
                        rw [(List.cons.inj hplan₂).1, hR] at aktion₂
                        cases aktion₁
                        cases aktion₂
                        rw [(Option.some.inj ha).symm, (Option.some.inj hb).symm, stateEq₁, stateEq₂]
                        exact kerneEq
                      · rw [(List.cons.inj hplan₁).1, hL] at aktion₁
                        have hR : (f.plan (w₂.lokal c) 0).aktion = .maskiere v1 a1 := haktEq.symm.trans hL
                        rw [(List.cons.inj hplan₂).1, hR] at aktion₂
                        cases aktion₁
                        cases aktion₂
                        rw [(Option.some.inj ha).symm, (Option.some.inj hb).symm, stateEq₁, stateEq₂]
                        funext k
                        simp only [Befehl.nach]
                        rw [kerneEq]
                      · rw [(List.cons.inj hplan₁).1, hL] at aktion₁
                        have hR : (f.plan (w₂.lokal c) 0).aktion = .prioritaet g1 := haktEq.symm.trans hL
                        rw [(List.cons.inj hplan₂).1, hR] at aktion₂
                        cases aktion₁
                        cases aktion₂
                        rw [(Option.some.inj ha).symm, (Option.some.inj hb).symm, stateEq₁, stateEq₂]
                        funext k
                        simp only [Befehl.nach]
                        rw [kerneEq]
                      · rw [(List.cons.inj hplan₁).1, hL] at aktion₁
                        have hR : (f.plan (w₂.lokal c) 0).aktion = .sende v2 k2 := haktEq.symm.trans hL
                        rw [(List.cons.inj hplan₂).1, hR] at aktion₂
                        cases aktion₁
                        cases aktion₂
                        rw [(Option.some.inj ha).symm, (Option.some.inj hb).symm, stateEq₁, stateEq₂]
                        exact kerneEq
                      · rw [(List.cons.inj hplan₁).1, hL] at aktion₁
                        have hR : (f.plan (w₂.lokal c) 0).aktion = .leite l3 k3 p3 := haktEq.symm.trans hL
                        rw [(List.cons.inj hplan₂).1, hR] at aktion₂
                        cases aktion₁
                        cases aktion₂
                        rw [(Option.some.inj ha).symm, (Option.some.inj hb).symm, stateEq₁, stateEq₂]
                        exact kerneEq
                    · have s1 : a.status = vor.status := by rw [(Option.some.inj ha).symm, hstatus₁]; rfl
                      have s2 : b.status = w₂.status := by rw [(Option.some.inj hb).symm, hstatus₂]; rfl
                      simp only [s1, s2, statusEq]
                    · have sameAction := congrArg SchrittPlan.aktion
                        (f.plan_privat_unabhaengig privat (vor.lokal c) (w₂.lokal c) 0)
                      rw [(Option.some.inj ha).symm, (Option.some.inj hb).symm,
                        aus₁.software, aus₂'.software, (List.cons.inj hplan₁).1,
                        (List.cons.inj hplan₂).1, sameAction, softwareEq]
            | antwort a =>
              exact (keineAntwort₂ a sp₂ label₂).elim
            | iommu _ _ =>
              exact (Lauf.ohneIommu (p.einheit plattform) ρ₂ rfl label₂).elim
            | interrupt id =>
              cases step₂' with
              | schritt impl₂' =>
                cases impl₂' with
                | interrupt _ h₂' =>
                  obtain ⟨_, _, _, _, _, pending₂, _, _, _, _, _⟩ := h₂'
                  have contra := pending₂.2.2.2.2
                  rw [auswahl₂none] at contra
                  cases contra
            | absturz =>
              cases step₂' with
              | schritt impl₂' =>
                cases impl₂' with
                | absturz h₂' =>
                  obtain ⟨offer₂, _, _⟩ := h₂'
                  have crash₂true : (ρ₂.hw.angebot t).crash = true := offer₂.2
                  rw [crash₂true] at crash₂
                  cases crash₂

/-- Pauses coincide under the coupling: lockstep through step kinds forces the right
    run to idle along. Stated for frame-only fragments: the argument has the left run take the very step the right
    run takes, which a frame-only form always has; the step of an access instruction exists only when the memory
    model accepts its read (`ZugriffKomponierbarAussage`), and the information flow of such a fragment is
    `ZugriffNIAussage` (MK-13). -/
def PauseNIAussage : Prop :=
  ∀ (p : Fragment) (plattform : Plattform), (∀ b ∈ p.code, b.Privat) → ∀ {h₁ h₂ ρ₁ ρ₂},
    VergleichCore (p.einheit plattform) h₁ h₂ ρ₁ ρ₂ → ∀ predictor t,
      ρ₁.zeit.spur t = none →
      Kopplung (p.einheit plattform) ρ₁ ρ₂ predictor t t →
      Kopplung (p.einheit plattform) ρ₁ ρ₂ predictor (t + 1) (t + 1)

/-- The coupling starts: loader states are canonical, source states publicly equal,
    machine fields agree, and both initial observations are singletons. -/
theorem fragment_start_ni (p : Fragment) (plattform : Plattform) :
    StartFlussLokal (p.einheit plattform) → StartNIPflicht (p.einheit plattform) := by
  intro quelle h₁ h₂ ρ₁ ρ₂ vergleich predictor
  have lad₁ := fragment_geladen p plattform (hardware_to_core vergleich.links.1) vergleich.links.2.2.1
  have lad₂ := fragment_geladen p plattform (hardware_to_core vergleich.rechts.1) vergleich.rechts.2.2.1
  have z₁ : ρ₁.zeit.zustand 0 = some (I.startzustand (p.einheit plattform) ρ₁.start).2 := by
    rw [vergleich.links.anfang, lad₁]
  have z₂ : ρ₂.zeit.zustand 0 = some (I.startzustand (p.einheit plattform) ρ₂.start).2 := by
    rw [vergleich.rechts.anfang, lad₂]
  have q := quelle ρ₁.start ρ₂.start vergleich.start
  have assignEq : ρ₁.start.assignment = ρ₂.start.assignment :=
    congrArg (fun proj => proj.2.1) vergleich.start
  have regionsEq : ρ₁.start.regions = ρ₂.start.regions :=
    congrArg (fun proj => proj.2.2.1) vergleich.start
  have kanaeleEq : p.oeffentlicheKanaele ρ₁.start = p.oeffentlicheKanaele ρ₂.start :=
    congrArg (fun view => view.2.1) (congrArg (fun proj => proj.2.2.2.2) vergleich.start)
  have startdatenEq : (p.einheit plattform).startdaten ρ₁.start =
      (p.einheit plattform).startdaten ρ₂.start := by
    simp only [Fragment.einheit]
    rw [congrFun assignEq 0, regionsEq, kanaeleEq]
  have laderEq : LaderSicht (p.einheit plattform) h₁ ρ₁.start =
      LaderSicht (p.einheit plattform) h₂ ρ₂.start := by
    rw [LaderSicht, LaderSicht, lad₁, lad₂]
    exact congrArg some (funext fun x => q.2.2.1 x)
  have anf₁ := anfangsbeob (p.einheit plattform) ρ₁ h₁ vergleich.links predictor
  have anf₂ := anfangsbeob (p.einheit plattform) ρ₂ h₂ vergleich.rechts predictor
  have fehler := ladefehlerBeob_niedrig vergleich.start
  refine ⟨?_, ?_, ?_⟩
  · rw [anf₁, anf₂, laderEq, fehler, List.take_length]
    exact .cons (.gleich _) .nil
  · intro v w hv hw
    rw [z₁] at hv
    rw [z₂] at hw
    obtain rfl := Option.some.inj hv
    obtain rfl := Option.some.inj hw
    have kerneEq : (I.startzustand (p.einheit plattform) ρ₁.start).2.kerne =
        (I.startzustand (p.einheit plattform) ρ₂.start).2.kerne := by
      show ((p.einheit plattform).startdaten ρ₁.start).kerne =
        ((p.einheit plattform).startdaten ρ₂.start).kerne
      rw [startdatenEq]
    refine ⟨q, rfl, rfl, kerneEq, rfl, rfl⟩
  · rw [anf₁, anf₂, laderEq, fehler]

end Gabbro.Core.Beobachtung
