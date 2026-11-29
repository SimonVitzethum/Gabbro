module

public import Core.Beobachtung.SchrankenBeweise.KostenEndlichBeweise
public import Core.Beobachtung.SchrankenBeweise.Kosten.Restbudget
import Core.Ast.LowLevel.Proofs.EnvironmentSatisfiability
import Core.Sicherheit.Praefix
import Core.Sicherheit.Laufkonstruktion

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik

private def leeresMain : Ast.Unit :=
  ⟨[], .step
    (.function mainName mainName_direct [] none
      (fun _ mem => (List.not_mem_nil mem).elim) none (.braces .done)
      List.nodup_nil (fun h => nomatch h) none)
    .done⟩

private def leeresMainMitKosten (k : Nat) : UnitMitSchranken :=
  ⟨leeresMain, { Schrankendeklaration.leer with kosten := some k }⟩

private theorem leeresMain_akzeptiert (k : Nat) :
    Akzeptiert (einheitMitSchranken .x86_64 (leeresMainMitKosten k)) := by
  let p := fragment .unit leeresMain
  have code : p.code =
      [.definiere mainName [] none 0 3 false [] none, .blockEnde 0, .rueckVoid, .starte mainName, .ende] :=
    rfl
  have privat : ∀ b ∈ p.code, b.Privat := by
    intro b mem
    rw [code] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with same | same | same | same | same <;> cases same
    all_goals first | exact Or.inl rfl | exact Or.inr (Or.inl rfl)
  have guard : ∀ b ∈ p.code, ∀ frame, b.guard frame = none := by
    intro b mem
    rw [code] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with same | same | same | same | same <;> cases same <;> intro _ <;> rfl
  obtain ⟨⟨katalog, regeln, aussen, fluss, _, wartefrei, domaenen, namen⟩, klauseln, waechter⟩ :=
    p.akzeptiert_ohne_bedarf .x86_64 rfl privat guard
  let equivalent (η : I.Lauf (einheitMitSchranken .x86_64 (leeresMainMitKosten k))) :
      I.Lauf (p.einheit .x86_64) :=
    ⟨η.start, η.umgebung, η.hw, η.zeit, η.belegt⟩
  refine ⟨⟨katalog, regeln, ⟨aussen.1, aussen.2.1, ?_⟩, fluss,
    schrankenLokal_leer rfl rfl rfl, wartefrei, domaenen, namen⟩, ?_, ?_, ?_, ?_⟩
  · intro η lauf t a spur tick ok
    exact aussen.2.2 (equivalent η) lauf t a spur tick ok
  · intro η lauf
    exact klauseln (equivalent η) lauf
  · intro η lauf t op args need
    exact waechter.1 (equivalent η) lauf t op args need
  · intro η lauf t
    exact waechter.2.1 (equivalent η) lauf t
  · intro η lauf t l owner held
    exact waechter.2.2 (equivalent η) lauf t l owner held

/-- A loaded empty main has four occupied ticks through its return and a
    fifth tick for the closing loader instruction. -/
private theorem leeresMain_lauf (k : Nat) :
    let E := einheitMitSchranken .x86_64 (leeresMainMitKosten k)
    ∃ ρ : Lauf E, Laeufe E (Hosted.umgebung []) ρ ∧
      (∀ t, t < 5 → ρ.zeit.spur t = some (.kontext eintritt (), ⟨[], []⟩)) ∧
      AufrufFensterAussage .x86_64 (leeresMainMitKosten k) ρ eintritt mainName 2 4 := by
  let p := fragment .unit leeresMain
  let bounds := schrankenAusDeklaration (leeresMainMitKosten k).deklaration
  let E := einheitMitSchranken .x86_64 (leeresMainMitKosten k)
  let H := Hosted.umgebung []
  let hw := Hosted.hardware []
  have hardware : Hardware E.katalog H := Hosted.erlaubt []
  obtain ⟨s, zul⟩ := zulStart_erfuellbar hardware Sicherheit.Laufkonstruktion.bild_gueltig
  obtain ⟨k, assigned⟩ := zul.2.2.1 0 (Nat.zero_lt_succ _)
  have kZero : k = 0 := Nat.lt_one_iff.mp (zul.2.2.2.1 0 k assigned).2
  subst k
  let vor := (I.startzustand E s).2
  have loaded : E.laden s (H.lade E.bild) = some vor := by
    change (p.einheit .x86_64 bounds).laden s (H.lade (p.einheit .x86_64 bounds).bild) = some vor
    rw [p.laden_ideal .x86_64 bounds hardware zul]
    rfl
  have dispatch : (vor.kerne 0).laeuft = some eintritt := by
    change (if some 0 = s.assignment 0 then some eintritt else none) = some eintritt
    rw [assigned, if_pos rfl]
  let event : SchrittWahl PUnit × SchrittSpur Zelle Int := (.kontext eintritt (), ⟨[], []⟩)
  have step (t : Nat) (b : Befehl) (v : Zustand)
      (normal : (hw.angebot t).crash = false) (ready : KannSchreiten hw t eintritt v)
      (head : E.system.kopf v eintritt = some b) (priv : b.klasse = .lokal ∨ b.klasse = .ruf) :
      Lauffolge E hw t (some v) event (some (b.nach eintritt v)) := by
    have localInstruction : b.Privat := priv.elim Or.inl (Or.inr ∘ Or.inl)
    have executed := b.vollzug E.einrichtung t eintritt v localInstruction
    rw [b.maschinennach_lokal_ruf priv] at executed
    exact .schritt (.kontext normal ready
      ⟨b, head, (b.impl_privat localInstruction eintritt v () [_] (b.nach eintritt v)).2 ⟨rfl, rfl⟩⟩
      executed)
  let b := Befehl.definiere mainName [] none 0 3 false [] none
  let nach := b.nach eintritt vor
  let body := (Befehl.starte mainName).nach eintritt nach
  let returning := (Befehl.blockEnde 0).nach eintritt body
  let returned := Befehl.rueckVoid.nach eintritt returning
  have head : E.system.kopf vor eintritt = some b := rfl
  have first := step 0 b vor rfl ⟨0, rfl, dispatch, rfl⟩ head (Or.inl rfl)
  have second := step 1 (.starte mainName) nach rfl ⟨0, rfl, dispatch, rfl⟩ rfl (Or.inr rfl)
  have third := step 2 (.blockEnde 0) body rfl ⟨0, rfl, dispatch, rfl⟩ rfl (Or.inl rfl)
  have fourth := step 3 .rueckVoid returning rfl ⟨0, rfl, dispatch, rfl⟩ rfl (Or.inl rfl)
  have fifth := step 4 .ende returned rfl ⟨0, rfl, dispatch, rfl⟩ rfl (Or.inl rfl)
  obtain ⟨rest, last⟩ := Zeitlauf.existiert (fun t => Lauffolge E hw (t + 1 + 1 + 1 + 1 + 1))
    (some (Befehl.ende.nach eintritt returned))
  let afterEnd := Sicherheit.voran (schritt := fun t => Lauffolge E hw (t + 1 + 1 + 1 + 1))
    rest (some returned) event (last.symm ▸ fifth)
  let afterReturn := Sicherheit.voran (schritt := fun t => Lauffolge E hw (t + 1 + 1 + 1))
    afterEnd (some returning) event fourth
  let afterBody := Sicherheit.voran (schritt := fun t => Lauffolge E hw (t + 1 + 1))
    afterReturn (some body) event third
  let afterCall := Sicherheit.voran (schritt := fun t => Lauffolge E hw (t + 1))
    afterBody (some nach) event second
  let zeit := Sicherheit.voran afterCall (some vor) event first
  let ρ : Lauf E := ⟨s, hw, zeit⟩
  have ticks (t : Nat) (before : t < 5) : ρ.zeit.spur t = some event := by
    have casesTick : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
    rcases casesTick with rfl | rfl | rfl | rfl | rfl <;> rfl
  refine ⟨ρ, ⟨hardware, Hosted.konform [], zul, loaded.symm, rfl⟩, ticks,
    0, body, returned, rfl, rfl, rfl, rfl, rfl, by decide, ?_, ?_⟩
  · intro t st after before cut
    have middle : t = 3 := by omega
    subst t
    change some returning = some st at cut
    obtain rfl := Option.some.inj cut
    exact Nat.le_refl _
  · intro t _ before spurv
    rw [ticks t (before.trans (by decide : 4 < 5))]
    intro eq
    cases (congrArg Prod.fst (Option.some.inj eq))

private theorem leeresMain_segment {k b : Nat}
    {ρ : Lauf (einheitMitSchranken .x86_64 (leeresMainMitKosten k))}
    (positive : 0 < b)
    (ticks : ∀ t, t < b → ρ.zeit.spur t = some (.kontext eintritt (), ⟨[], []⟩)) :
    EintrittSegmentAussage .x86_64 (leeresMainMitKosten k) ρ 0 b ∧
      Kontextkosten ρ eintritt 0 (b - 0) = b := by
  constructor
  · refine ⟨positive, ?_, Or.inl rfl⟩
    intro t _ upper spurv
    rw [ticks t upper]
    intro eq
    cases (congrArg Prod.fst (Option.some.inj eq))
  · rw [Nat.sub_zero]
    have spend (n : Nat) (upper : n ≤ b) : Kontextkosten ρ eintritt 0 n = n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        have prior := ih (Nat.le_of_succ_le upper)
        unfold Kontextkosten at prior ⊢
        rw [I.zaehle, Nat.zero_add, ticks n (Nat.lt_of_succ_le upper), prior] <;> rfl
    exact spend b (Nat.le_refl _)

/-- The invocation, entry and crash-free windows occur together in an admitted run. -/
theorem kostenFenster_erfuellbar :
    ∃ (P : Plattform) (u : UnitMitSchranken) (h : Umgebung)
      (ρ : Lauf (einheitMitSchranken P u)),
      Laeufe (einheitMitSchranken P u) h ρ ∧
        AufrufFensterAussage P u ρ eintritt mainName 2 4 ∧ EintrittSegmentAussage P u ρ 0 4 := by
  obtain ⟨ρ, run, ticks, invocation⟩ := leeresMain_lauf 3
  exact ⟨.x86_64, leeresMainMitKosten 3, Hosted.umgebung [], ρ, run, invocation,
    (leeresMain_segment (by decide : 0 < 4)
      (fun t before => ticks t (before.trans (by decide : 4 < 5)))).1⟩

/-- The computed estimate admits the empty main at its five-tick ceiling.
    The accepted run reaches the invocation window and spends that ceiling
    in its crash-free entry segment. -/
theorem leeresMain_kostenschaetzer_erfuellbar :
    ∃ (u : UnitMitSchranken) (h : Umgebung) (ρ : Lauf (einheitMitSchranken .x86_64 u)),
      EndlichAkzeptiertAussage .x86_64 u [] Wirkungsklasse.kostenZeile ∧
      u.deklaration.kosten = some 5 ∧
      schaetzeEinheit Wirkungsklasse.kostenZeile [] u.baum = some 5 ∧
      Laeufe (einheitMitSchranken .x86_64 u) h ρ ∧
      AufrufFensterAussage .x86_64 u ρ eintritt mainName 2 4 ∧
      EintrittSegmentAussage .x86_64 u ρ 0 5 ∧
      Kontextkosten ρ eintritt 0 5 = 5 := by
  obtain ⟨ρ, run, ticks, invocation⟩ := leeresMain_lauf 5
  obtain ⟨segment, spent⟩ := leeresMain_segment (by decide : 0 < 5) ticks
  exact ⟨leeresMainMitKosten 5, Hosted.umgebung [], ρ, ⟨leeresMain_akzeptiert 5, rfl⟩,
    rfl, rfl, run, invocation, segment, spent⟩

/-- Proposing a smaller per-function entry cannot alter the computed bound. -/
theorem leeresMain_untergrenze_nichtTrivial :
    ∃ u : Ast.Unit, schaetzeEinheit Wirkungsklasse.kostenZeile [] u = some 5 ∧
      schaetzeEinheit Wirkungsklasse.kostenZeile [(mainName, 0)] u = none ∧
      schaetzeEinheit (fun _ => ⟨0, none⟩) [] u = none := by
  exact ⟨leeresMain, rfl, rfl, rfl⟩

private theorem leeresMain_startSchnitt {k : Nat} {h : Katalog.Umgebung}
    {ρ : Lauf (einheitMitSchranken .x86_64 (leeresMainMitKosten k))}
    (run : Laeufe (einheitMitSchranken .x86_64 (leeresMainMitKosten k)) h ρ) :
    ρ.zeit.zustand 0 = some (I.startzustand (einheitMitSchranken .x86_64
      (leeresMainMitKosten k)) ρ.start).2 := by
  let p := fragment .unit leeresMain
  let bounds := schrankenAusDeklaration (leeresMainMitKosten k).deklaration
  rw [run.anfang]
  change (p.einheit .x86_64 bounds).laden ρ.start (h.lade (p.einheit .x86_64 bounds).bild) = _
  rw [p.laden_ideal .x86_64 bounds run.1 run.2.2.1]
  exact congrArg Except.toOption (I.start_ok (p.einheit .x86_64 bounds) run.start_erlaubt)

/-- The common tick, cost-field, measure-order and budget premises hold
    jointly at a live header of an accepted finite unit. -/
theorem kostenRestTakt_erfuellbar :
    ∃ (u : UnitMitSchranken) (h : Katalog.Umgebung) (ρ : Lauf (einheitMitSchranken .x86_64 u)),
      EndlichAkzeptiertAussage .x86_64 u [] Wirkungsklasse.kostenZeile ∧
      schaetzeEinheit Wirkungsklasse.kostenZeile [] u.baum = some 5 ∧
      Laeufe (einheitMitSchranken .x86_64 u) h ρ ∧
      ∃ s after b, KostenEigentakt ρ 0 eintritt s after b ∧
        (kostenGrenzen u.baum).ZustandGut s ∧ (s.lokal eintritt).MassOrdnung ∧
        KostenEinrichtung u.baum b (s.lokal eintritt) ∧
        kostenTaktart b = .vorwaertskante ∧ zustandRestbudget u.baum eintritt s = some 5 := by
  let u := leeresMainMitKosten 5
  obtain ⟨ρ, run, ticks, _⟩ := leeresMain_lauf 5
  have first := leeresMain_startSchnitt run
  have tick := ticks 0 (by decide)
  obtain ⟨after, b, _, _, last, head, _, _, _⟩ := kostenKopf_imTakt first tick
  have header : b = .definiere mainName [] none 0 3 false [] none :=
    Option.some.inj (head.symm.trans (by rfl))
  subst b
  refine ⟨u, Hosted.umgebung [], ρ, ⟨leeresMain_akzeptiert 5, rfl⟩, rfl, run,
    _, after, _, ⟨first, last, ⟨_, tick⟩, head⟩, ?_, ?_, True.intro, rfl, rfl⟩
  · exact fun _ => (kostenGrenzen u.baum).start []
  · exact fun _ => List.Pairwise.nil

/-- The startup premises have a loaded, positive-length entry segment. -/
theorem kostenRestLader_erfuellbar :
    ∃ (u : UnitMitSchranken) (h : Katalog.Umgebung) (ρ : Lauf (einheitMitSchranken .x86_64 u)),
      EndlichAkzeptiertAussage .x86_64 u [] Wirkungsklasse.kostenZeile ∧
      schaetzeEinheit Wirkungsklasse.kostenZeile [] u.baum = some 5 ∧
      Laeufe (einheitMitSchranken .x86_64 u) h ρ ∧
      EintrittSegmentAussage .x86_64 u ρ 0 5 ∧
      ∃ s, ρ.zeit.zustand 0 = some s ∧ KostenRestInvariant u.baum eintritt s 5 0 := by
  obtain ⟨ρ, run, ticks, _⟩ := leeresMain_lauf 5
  obtain ⟨segment, _⟩ := leeresMain_segment (by decide : 0 < 5) ticks
  exact ⟨leeresMainMitKosten 5, Hosted.umgebung [], ρ, ⟨leeresMain_akzeptiert 5, rfl⟩,
    rfl, run, segment, _, leeresMain_startSchnitt run, 5, rfl, Nat.le_refl _⟩

/-- The entry context's first tick is foreign to the resting handler. -/
theorem kostenRestFremdtakt_erfuellbar :
    ∃ (u : UnitMitSchranken) (ρ : Lauf (einheitMitSchranken .x86_64 u)) (s after : Zustand),
      FensterOhneAbsturzAussage .x86_64 u ρ 0 1 ∧
      ρ.zeit.zustand 0 = some s ∧ ρ.zeit.zustand 1 = some after ∧
      ∀ spurv, ρ.zeit.spur 0 ≠ some (.kontext (.handler 0 0 0) (), spurv) := by
  obtain ⟨ρ, run, ticks, _⟩ := leeresMain_lauf 5
  have first := leeresMain_startSchnitt run
  have tick := ticks 0 (by decide)
  obtain ⟨after, _, _, _, last, _, _, _, _⟩ := kostenKopf_imTakt first tick
  obtain ⟨segment, _⟩ := leeresMain_segment (by decide : 0 < 1)
    (fun t lower => ticks t (lower.trans (by decide)))
  refine ⟨leeresMainMitKosten 5, ρ, _, after, segment.2.1, first, last, ?_⟩
  intro spurv same
  rw [tick] at same
  cases congrArg Prod.fst (Option.some.inj same)

/-- An admitted crash at zero opens a fresh segment with a funded entry
    frame when the next tick is crash-free. -/
theorem kostenRestNeustart_erfuellbar :
    ∃ (u : UnitMitSchranken) (h : Katalog.Umgebung) (ρ : Lauf (einheitMitSchranken .x86_64 u)),
      EndlichAkzeptiertAussage .x86_64 u [] Wirkungsklasse.kostenZeile ∧
      schaetzeEinheit Wirkungsklasse.kostenZeile [] u.baum = some 5 ∧
      Laeufe (einheitMitSchranken .x86_64 u) h ρ ∧
      EintrittSegmentAussage .x86_64 u ρ 1 2 ∧
      ∃ s, ρ.zeit.zustand 1 = some s ∧ KostenRestInvariant u.baum eintritt s 5 0 := by
  let u := leeresMainMitKosten 5
  let E := einheitMitSchranken .x86_64 u
  let H := Hosted.umgebung []
  obtain ⟨ρ, run, _, _⟩ := leeresMain_lauf 5
  let hw : HwLauf := { ρ.hw with angebot := fun t => { ρ.hw.angebot t with crash := t == 0 } }
  have persistence : E.katalog.enthaelt .persistence :=
    List.mem_append_right _ List.mem_cons_self
  have conforms : hw.konform E.katalog H := by
    refine ⟨run.2.1.1, fun t => ?_⟩
    have permitted := run.2.1.2 t
    exact ⟨permitted.1, permitted.2.1, permitted.2.2.1, permitted.2.2.2.1, fun _ => persistence⟩
  obtain ⟨next, admitted, sameStart, sameHw⟩ :=
    lauf_mit_hw E run.1 run.2.2.1 conforms run.start_erlaubt
  have loaded : next.zeit.zustand 0 = some (I.startzustand E ρ.start).2 := by
    rw [admitted.anfang, sameStart, ← run.anfang]
    exact leeresMain_startSchnitt run
  have crashes : AbsturzAngeboten E.katalog next.hw 0 := by
    rw [sameHw]
    exact ⟨persistence, rfl⟩
  obtain ⟨s, crash, first, _⟩ := absturz_am_schnitt loaded crashes
  have normal : FensterOhneAbsturzAussage .x86_64 u next 1 2 := by
    intro t lower upper spurv seen
    have atOne : t = 1 := by omega
    subst t
    have step := next.zeit.takt 1
    rw [first, seen] at step
    generalize endpoint : next.zeit.zustand (1 + 1) = out at step
    cases step with
    | wartet impossible _ _ => cases impossible
    | schritt label step =>
      cases step with
      | schritt step =>
        cases step with
        | absturz fault =>
          have offer := fault.1.2
          rw [sameHw] at offer
          change false = true at offer
          cases offer
        | kontext _ _ _ _ | antwort _ _ | interrupt _ _ | iommu _ => cases label
  have segment : EintrittSegmentAussage .x86_64 u next 1 2 :=
    ⟨by decide, normal, Or.inr ⟨_, by decide, crash⟩⟩
  obtain ⟨platform, regions, kanaele, frame⟩ := segment.startRahmen admitted first
  refine ⟨u, H, next, ⟨leeresMain_akzeptiert 5, rfl⟩, rfl, admitted, segment, s, first,
    5, ?_, Nat.le_refl _⟩
  rw [zustandRestbudget, frame]
  rfl

end Gabbro.Core.Beobachtung
