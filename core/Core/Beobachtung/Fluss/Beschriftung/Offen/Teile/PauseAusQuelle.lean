/-
  File:      core/Core/Beobachtung/Fluss/Beschriftung/Offen/Teile/PauseAusQuelle.lean
  Subject:   THE PINNED PAUSE OBLIGATION FOR SOURCE-ACCEPTED FRAGMENTS
             (`QuellVergleichPauseAussage`). The frame-only pause proof `pauseNI` transports a right
             context step back to the left using the frame-only step template. Source acceptance binds
             the unit to a source fragment, so a form standing at a head of that unit is frame-only or
             an access instruction: the same transport then uses the memory model's liveness
             (`zugriffSchrittExistiert`) and the access composability (`zugriffKomponierbar`).
             The remaining step kinds are shared with the frame-only proof. No pinned statement changes.
-/
module

public import Core.Beobachtung.Fluss.Beschriftung.Offen.QuellVergleich
public import Core.Beobachtung.Fluss.Beweise.Gesamt
public import Core.Beobachtung.Fluss.Beweise.ZugriffSchritt
public import Core.Ast.Semantik.Runtime.Atom.Beweise.Komponierbar
public import Core.Ziel.Korrektheit.Beweise2.ZugriffSchrittExistiert
public import Core.Annahme.Quellbindung
public import Core.Linken.Aussage

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine
open Ast.Semantik (Fragment Befehl)
open Annahme

/-- Source acceptance binds the unit to a source fragment. Every form that stands at a head of that
    unit is therefore frame-only or an access instruction: the head is an element of the bound
    fragment's code, and each source origin of that fragment satisfies the class obligation. -/
theorem quellkopfKlassengut {p : Fragment} {platform : Plattform}
    (accepted : Quelle.Akzeptiert (p.einheit platform))
    {s : Ast.Semantik.Zustand} {c : Kontext} {f : Befehl}
    (kopfS : (p.einheit platform).system.kopf s c = some f) : f.Klassengut := by
  obtain ⟨P, p', herkunft, _, bindung⟩ := accepted.1.2
  have kopf' : Ast.Semantik.kopf p'.code s c = some f := by
    rw [bindung] at kopfS
    change Ast.Semantik.kopf p'.code s c = some f at kopfS
    exact kopfS
  have mem : f ∈ p'.code := Ast.Semantik.kopf_mem kopf'
  have kr : p'.KlassenRein := by
    cases herkunft with
    | quelle _ t => exact Ast.Semantik.fragment_klassenrein .unit t
    | mitInvarianten _ u =>
        change (Ast.Semantik.programm u.baum).KlassenRein
        exact Ast.Semantik.programm_klassenrein u.baum
    | verlinkt plan _ h => exact Linken.linke_klassenrein h
  exact kr f mem

/-- Every state along an admitted fragment run has a consistent complete graph. Reproduced from
    the private lemma of `PauseBeweis` for the source-accepted pause proof. -/
private theorem quellFragmentSpeicherGut {p : Fragment} {plattform : Plattform}
    {h : Umgebung} {ρ : Lauf (p.einheit plattform)}
    (lauf : Laeufe (p.einheit plattform) h ρ) (t : Nat) :
    ∃ z, ρ.zeit.zustand t = some z ∧ z.SpeicherGut := by
  induction t with
  | zero =>
    refine ⟨(I.startzustand (p.einheit plattform) ρ.start).2, ?_, ?_⟩
    rw [lauf.anfang]
    exact fragment_geladen p plattform (Katalog.hardware_to_core lauf.1) lauf.2.2.1
    change Speicher.Zustand.leer.graph.Konsistent ∧ Speicher.Zustand.leer.graph.Vollstaendig
    exact ⟨Speicher.Zustand.leer_konsistent, Speicher.Zustand.leer_vollstaendig⟩
  | succ t ih =>
    obtain ⟨z, atZ, gut⟩ := ih
    cases tick : ρ.zeit.takt t with
    | schritt label step =>
      rw [atZ] at step
      cases nach : ρ.zeit.zustand (t + 1) with
      | none =>
        rw [nach] at step
        cases step
      | some next =>
        rw [nach] at step
        cases step with
        | schritt impl => exact ⟨next, rfl, impl_speicher_gut _ _ impl gut⟩
    | wartet label gleich _ =>
      refine ⟨z, ?_, gut⟩
      exact gleich.trans atZ

/-- **The pinned source pause obligation is proved.** An idle left cut keeps the coupling: each
    kind of right step is transported back to a left step, contradicting the left run's
    `KeinSchritt`; answers are impossible on canonical fragment runs. A right context step whose
    head is an access instruction is transported with the memory model's liveness and the access
    composability, using the class dichotomy supplied by source acceptance. The only remaining
    right tick is a pause, and both sides keep their states and traces. -/
theorem quellVergleichPause_beweis : QuellVergleichPauseAussage := by
  intro p plattform rein h₁ h₂ ρ₁ ρ₂ vergleich predictor t idle₁ kopplung
  classical
  let E := p.einheit plattform
  have warte₁ := ρ₁.zeit.wartet idle₁
  have keinSchritt₁ : KeinSchritt (Lauffolge E ρ₁.hw) t (ρ₁.zeit.zustand t) := warte₁.2
  have zustandGleich₁ : ρ₁.zeit.zustand (t + 1) = ρ₁.zeit.zustand t := warte₁.1
  obtain ⟨v₁, zustand₁⟩ := fragment_zustand_some vergleich.links t
  obtain ⟨v₂, zustand₂⟩ := fragment_zustand_some vergleich.rechts t
  obtain ⟨cov, st, len⟩ := kopplung
  obtain ⟨⟨lokGleich, _, initialGleich, rechteGleich, leihenGleich, antwortGleich⟩,
    epocheEq, geliefertEq, kerneEq, statusEq, softwareEq⟩ := st v₁ v₂ zustand₁ zustand₂
  have crashEq : (ρ₁.hw.angebot t).crash = (ρ₂.hw.angebot t).crash :=
    congrArg (fun pr => (pr.1 t).2.2.2.2.2.1) vergleich.politik
  have coreEq : (ρ₁.hw.angebot t).core = (ρ₂.hw.angebot t).core :=
    congrArg (fun pr => (pr.1 t).1) vergleich.politik
  have interruptEq : (ρ₁.hw.angebot t).interrupt = (ρ₂.hw.angebot t).interrupt :=
    congrArg (fun pr => (pr.1 t).2.1) vergleich.politik
  have signaleEq : (ρ₁.hw.angebot t).interrupts = (ρ₂.hw.angebot t).interrupts :=
    congrArg (fun pr => (pr.1 t).2.2.1) vergleich.politik
  obtain ⟨wGut, atWGut, gutWGut⟩ := quellFragmentSpeicherGut vergleich.links t
  have zustandGut₁ : v₁.SpeicherGut := by
    rw [Option.some.inj (zustand₁.symm.trans atWGut)]
    exact gutWGut
  have takt₂ := ρ₂.zeit.takt t
  rw [zustand₂] at takt₂
  generalize nachEq₂ : ρ₂.zeit.zustand (t + 1) = nach₂ at takt₂
  cases takt₂ with
  | wartet label₂ gleich₂ _ =>
    have idle₂ : ρ₂.zeit.spur t = none := label₂
    have zustandGleich₂ : ρ₂.zeit.zustand (t + 1) = ρ₂.zeit.zustand t :=
      nachEq₂.trans (gleich₂.trans zustand₂.symm)
    refine ⟨?_, ?_, ?_⟩
    · rw [beob_pause ρ₁ predictor t idle₁, beob_pause ρ₂ predictor t idle₂]
      exact cov
    · intro a b ha hb
      apply st a b
      · rw [zustandGleich₁] at ha
        exact ha
      · rw [zustandGleich₂] at hb
        exact hb
    · rw [beob_pause ρ₁ predictor t idle₁, beob_pause ρ₂ predictor t idle₂]
      exact len
  | schritt label₂ step₂ =>
    have someEv : ∃ wahl spur', ρ₂.zeit.spur t = some (wahl, spur') := by
      cases hlab : ρ₂.zeit.spur t with
      | none =>
        rw [hlab] at label₂
        cases label₂
      | some ev =>
        refine ⟨ev.1, ev.2, ?_⟩
        cases ev
        rfl
    obtain ⟨wahl, spur', label'⟩ := someEv
    have evEq := Option.some.inj (label₂.symm.trans label')
    rw [evEq] at step₂
    cases step₂ with
    | schritt impl₂ =>
      cases wahl with
      | iommu _ _ => exact (Lauf.ohneIommu E ρ₂ rfl label').elim
      | kontext c₂ w₂ =>
        cases impl₂ with
        | kontext keinAbsturz₂ bereit₂ regel₂ aus₂ =>
          obtain ⟨f₂, kopf₂, _⟩ := regel₂
          obtain ⟨k, geleg₂, kern₂, stat₂⟩ := bereit₂
          have kopf₁_gleich : E.system.kopf v₁ c₂ = E.system.kopf v₂ c₂ :=
            Fragment.kopf_aus_sicht p plattform lokGleich statusEq c₂
          have crash₁ : (ρ₁.hw.angebot t).crash = false := by
            rw [crashEq]
            exact keinAbsturz₂
          have bereit₁ : KannSchreiten ρ₁.hw t c₂ v₁ := by
            refine ⟨k, ?_, ?_, ?_⟩
            · show (ρ₁.hw.angebot t).core = some k
              rw [coreEq]
              exact geleg₂
            · rw [kerneEq]
              exact kern₂
            · rw [statusEq]
              exact stat₂
          have stepData : ∃ (plan : Ast.Semantik.Plan) (u : Ast.Semantik.Zustand)
              (spur : SchrittSpur Ast.Semantik.Zelle Int) (s' : Ast.Semantik.Zustand),
              E.system.ImplSchritt c₂ v₁ w₂ [plan] u ∧
                FuehrtSchrittAus E.einrichtung t c₂ v₁ u plan spur s' := by
            by_cases hpriv : f₂.Privat
            · refine ⟨f₂.plan (v₁.lokal c₂) 0, f₂.nach c₂ v₁, ⟨[], []⟩,
                f₂.maschinennach t c₂ v₁ (f₂.nach c₂ v₁), ?_, ?_⟩
              · exact ⟨f₂, by rw [kopf₁_gleich]; exact kopf₂,
                  (f₂.impl_privat hpriv c₂ v₁ w₂ _ _).2 ⟨rfl, rfl⟩⟩
              · exact f₂.vollzug _ t c₂ v₁ hpriv
            · rcases quellkopfKlassengut rein kopf₂ with hpriv' | ⟨z, hz⟩
              · exact (hpriv hpriv').elim
              · subst f₂
                have kopf₁ : E.system.kopf v₁ c₂ = some (Ast.Semantik.Befehl.zugriff z) := by
                  rw [kopf₁_gleich]
                  exact kopf₂
                obtain ⟨wu, plan, u, es, g, step, folge⟩ :=
                  Ziel.Korrektheit.zugriffSchrittExistiert p plattform z v₁ c₂ kopf₁ zustandGut₁
                obtain ⟨spur₁, s', run₁⟩ :=
                  Ast.Semantik.zugriffKomponierbar p plattform z t v₁ c₂ wu plan u es g kopf₁ step folge
                refine ⟨plan, u, spur₁, s', ?_, run₁⟩
                exact ⟨Ast.Semantik.Befehl.zugriff z, kopf₁, step⟩
          obtain ⟨plan, u, spur₁, s', regel₁, aus₁⟩ := stepData
          have step₁ : ImplSchritt E.einrichtung E.system E.katalog ρ₁.hw t v₁
              (.kontext c₂ w₂, spur₁) s' :=
            .kontext crash₁ bereit₁ regel₁ aus₁
          exact (keinSchritt₁ (.kontext c₂ w₂, spur₁) (some s')
            (by rw [zustand₁]; exact Lauffolge.schritt step₁)).elim
      | antwort a =>
        exact (antwortNI p plattform h₂ ρ₂ vergleich.rechts t a spur' label').elim
      | interrupt irqId =>
        cases impl₂ with
        | interrupt keinAbsturz₂ enters₂ =>
          obtain ⟨k, irq, c₂, nmi, intOffer₂, pending₂, nimmt₂, ruht₂, _, _, _⟩ := enters₂
          have crash₁ : (ρ₁.hw.angebot t).crash = false := by
            rw [crashEq]
            exact keinAbsturz₂
          have intOffer₁ : (ρ₁.hw.angebot t).interrupt k = true := by
            rw [interruptEq]
            exact intOffer₂
          have signaleEqId : (ρ₁.hw.angebot irqId.1).interrupts =
              (ρ₂.hw.angebot irqId.1).interrupts :=
            congrArg (fun pr => (pr.1 irqId.1).2.2.1) vergleich.politik
          have pending₁ := pending₂.transport epocheEq.symm geliefertEq.symm softwareEq.symm
            signaleEq.symm signaleEqId.symm
          have nimmt₁ : NimmtUnterbrechung (v₁.kerne k) k (Nat.pair irqId.1 irqId.2) irq c₂ nmi := by
            rw [kerneEq]
            exact nimmt₂
          have ruht₁ : v₁.status c₂ = .ruht := by
            rw [statusEq]
            exact ruht₂
          let label : Speicher.Etikett Ast.Semantik.Zelle Int :=
            aussenEtikett E.einrichtung (.interrupt k irq .handler)
          have labelNicht : ¬ label.art.liest := by
            simp only [label, aussenEtikett, Speicher.Art.liest]
            intro h
            cases h
          obtain ⟨graph', stepGraph⟩ :=
            Speicher.Zustand.schritt_ohne_lesen (Z := v₁.graph) zustandGut₁.1 zustandGut₁.2
              .aussen label labelNicht
          have folge₁ : Speicherfolge v₁.initial .aussen v₁.graph [label]
              [(.aussen, label)] graph' :=
            .cons (.ohne (Or.inl (by simp only [label, aussenEtikett]))) stepGraph (.nil _)
          let spur₁ : SchrittSpur Ast.Semantik.Zelle Int := ⟨[(.aussen, label)], [.interrupt k irq .handler]⟩
          let nach₁ := { Zustellzustand v₁ (ρ₁.hw.angebot t) k irqId irq c₂ nmi with graph := graph' }
          have enters₁ : UnterbrechungsSchritt E.einrichtung ρ₁.hw t irqId v₁ spur₁ nach₁ := by
            refine ⟨k, irq, c₂, nmi, intOffer₁, pending₁, nimmt₁, ruht₁, ?_, ?_, rfl⟩
            · rfl
            · exact folge₁
          have step₁ : ImplSchritt E.einrichtung E.system E.katalog ρ₁.hw t v₁
              (.interrupt irqId, spur₁) nach₁ :=
            .interrupt crash₁ enters₁
          exact (keinSchritt₁ (.interrupt irqId, spur₁) (some nach₁)
            (by rw [zustand₁]; exact Lauffolge.schritt step₁)).elim
      | absturz =>
        cases impl₂ with
        | absturz crash₂ =>
          have offer₁ : AbsturzAngeboten E.katalog ρ₁.hw t :=
            ⟨crash₂.1.1, by rw [crashEq]; exact crash₂.1.2⟩
          have crashStep₁ : AbsturzSchritt E.einrichtung.persistenzRegion E.einrichtung.wiederanlauf
              E.katalog ρ₁.hw t v₁ absturzSpur (v₁.wiederanlauf E.einrichtung.wiederanlauf t (nachAbsturz v₁.persistenz)) :=
            absturz_schritt_erfuellbar _ _ offer₁ v₁
          have step₁ : ImplSchritt E.einrichtung E.system E.katalog ρ₁.hw t v₁
              (.absturz, absturzSpur) (v₁.wiederanlauf E.einrichtung.wiederanlauf t (nachAbsturz v₁.persistenz)) :=
            .absturz crashStep₁
          exact (keinSchritt₁ (.absturz, absturzSpur)
            (some (v₁.wiederanlauf E.einrichtung.wiederanlauf t (nachAbsturz v₁.persistenz)))
            (by rw [zustand₁]; exact Lauffolge.schritt step₁)).elim

end Gabbro.Core.Beobachtung
