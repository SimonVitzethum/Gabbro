/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Layout/Run/LaderZaehlungLauf.lean
  Subject:   The full loader count invariant holds at every frame of an admitted
             run of a plain unit fragment. The induction starts at program
             counter zero, so the count bound is discharged statically, and the
             transfer uses the loader-position invariant for the frame head.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Layout.Run.LaderZaehlungTransfer
public import Core.Ast.Aggregate.InternalState.Beweise.Layout.Run.LagerLageLaufFragment
public import Core.Ast.Semantik.Runtime.Atom.Klassenrein
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog
open Gabbro.Core.Beobachtung

private theorem lzvBindeGelesenFelder (r : Rahmen) (ziel : Nat) (typ : Ty .value) (v : Int) :
    (r.bindeGelesen ziel typ v).funktion = r.funktion ∧
      (r.bindeGelesen ziel typ v).fortsetzungen = r.fortsetzungen ∧
      (r.bindeGelesen ziel typ v).globale.length = r.globale.length ∧
      ((r.bindeGelesen ziel typ v).pc = r.pc ∨
        (r.bindeGelesen ziel typ v).pc = r.pc + 1) := by
  unfold Rahmen.bindeGelesen
  split
  · simp only [Rahmen.schreibe]
    exact ⟨by trivial, by trivial, by trivial, Or.inr (by trivial)⟩
  · simp only [Rahmen.halt]
    exact ⟨by trivial, by trivial, by trivial, Or.inl (by trivial)⟩

private theorem lzvZugriffFelder (z : Zugriffsform) (r : Rahmen) (v : Int) :
    (z.uebertrag r v).funktion = r.funktion ∧
      (z.uebertrag r v).fortsetzungen = r.fortsetzungen ∧
      (z.uebertrag r v).globale.length = r.globale.length ∧
      ((z.uebertrag r v).pc = r.pc ∨ (z.uebertrag r v).pc = r.pc + 1) := by
  cases z with
  | lade ziel region index typ modus => exact lzvBindeGelesenFelder r ziel typ v
  | speichere region index quelle modus =>
      simp only [Zugriffsform.uebertrag, Rahmen.weiter]
      exact ⟨by trivial, by trivial, by trivial, Or.inr (by trivial)⟩
  | tausche ziel region index quelle typ modus => exact lzvBindeGelesenFelder r ziel typ v
  | vergleicheTausche ziel region index erwartet neu typ modus =>
      exact lzvBindeGelesenFelder r ziel typ v
  | holeUndAddiere ziel region index betrag typ modus =>
      exact lzvBindeGelesenFelder r ziel typ v
  | erwarte ziel region index erwartet typ modus =>
      simp only [Zugriffsform.uebertrag]
      split
      · exact lzvBindeGelesenFelder r ziel typ v
      · exact ⟨by trivial, by trivial, by trivial, Or.inl (by trivial)⟩
  | veroeffentliche region index quelle modus =>
      simp only [Zugriffsform.uebertrag, Rahmen.weiter]
      exact ⟨by trivial, by trivial, by trivial, Or.inr (by trivial)⟩
  | zaun modus =>
      simp only [Zugriffsform.uebertrag, Rahmen.weiter]
      exact ⟨by trivial, by trivial, by trivial, Or.inr (by trivial)⟩

private theorem lzvFadenFelder (z : Fadenform) (r : Rahmen) (v : Int) :
    (z.uebertrag r v).funktion = r.funktion ∧
      (z.uebertrag r v).fortsetzungen = r.fortsetzungen ∧
      (z.uebertrag r v).globale.length = r.globale.length ∧
      ((z.uebertrag r v).pc = r.pc ∨ (z.uebertrag r v).pc = r.pc + 1) := by
  cases z with
  | starte ziel eintritt typ uebergabe => exact lzvBindeGelesenFelder r ziel typ v
  | beende quelle =>
      simp only [Fadenform.uebertrag, Rahmen.halt]
      exact ⟨by trivial, by trivial, by trivial, Or.inl (by trivial)⟩
  | verbinde ziel kind typ => exact lzvBindeGelesenFelder r ziel typ v
  | wechsle kern kind =>
      simp only [Fadenform.uebertrag, Rahmen.weiter]
      exact ⟨by trivial, by trivial, by trivial, Or.inr (by trivial)⟩
  | kernStart kern kind =>
      simp only [Fadenform.uebertrag, Rahmen.weiter]
      exact ⟨by trivial, by trivial, by trivial, Or.inr (by trivial)⟩

private theorem lzvFelderTransfer (u : Ast.Unit) {r out : Rahmen} {b : Befehl}
    (good : LaderZaehlungVoll u r)
    (hf : out.funktion = r.funktion) (hs : out.fortsetzungen = r.fortsetzungen)
    (hg : out.globale.length = r.globale.length)
    (hp : out.pc = r.pc ∨ out.pc = r.pc + 1)
    (hverl : verlaengertGlobale b = false)
    (here : LaderLage u r) (head : (programm u).code[r.pc]? = some b) :
    LaderZaehlungVoll u out := by
  constructor
  · intro f pos
    have rfun : r.funktion = none := hf.symm.trans f
    rcases hp with hp | hp
    · rw [hp] at pos ⊢
      rw [hg]
      exact good.1 rfun (here.1 rfun)
    · rw [hp]
      rw [hg]
      rw [zaehleVerlaengert_take_succ _ head, hverl]
      simp only [Bool.false_eq_true, if_false, Nat.add_zero]
      exact good.1 rfun (here.1 rfun)
  · intro k mem kfun
    rw [hs] at mem
    rw [hg]
    exact good.2 k mem kfun

/-- The full invariant transports through the frame transfer of an instruction. -/
theorem LaderZaehlungVoll.uebertrag (u : Ast.Unit) {r : Rahmen} {b : Befehl}
    {live : Nat → Bool} {v : Int} (here : LaderLage u r)
    (head : (programm u).code[r.pc]? = some b) (good : LaderZaehlungVoll u r) :
    LaderZaehlungVoll u (b.uebertrag r live v) := by
  cases b with
  | zugriff z =>
      obtain ⟨hf, hs, hg, hp⟩ := lzvZugriffFelder z r v
      exact lzvFelderTransfer u good hf hs hg hp (by cases z <;> rfl) here head
  | faden z =>
      obtain ⟨hf, hs, hg, hp⟩ := lzvFadenFelder z r v
      exact lzvFelderTransfer u good hf hs hg hp (by cases z <;> rfl) here head
  | _ =>
      simpa only [Befehl.uebertrag] using LaderZaehlungVoll.auswerten u here head good

private theorem lzvPcNull (u : Ast.Unit) : LaderPcUnit u 0 := by
  cases u with
  | mk after body =>
      cases body with
      | done =>
          refine ⟨(0, 1), ?_, by omega, by omega⟩
          simp only [LaderSpans, List.mem_cons, List.mem_singleton, or_false, true_or, or_true]
      | step first rest =>
          refine ⟨(0, (LaderDeclCode first).length), ?_, by omega, ?_⟩
          · simp only [LaderSpans, List.mem_append, List.mem_singleton, Nat.zero_add, true_or, or_true]
          · have hpos := LaderDeclCode.laenge_pos first
            omega

private theorem lzvStartRahmen (u : Ast.Unit) (scope : Scope) (platform : Plattform)
    (regions : List Strecke) :
    LaderZaehlungVoll u ({ Rahmen.start scope with platform := platform, arrivalRegions := regions } : Rahmen) := by
  constructor
  · intro f pos
    simp only [Rahmen.start]
    rw [List.take_zero]
    exact Nat.zero_le _
  · intro k mem
    simp only [Rahmen.start] at mem
    cases mem

private theorem lzvStartZustand {P : Plattform} (u : Ast.Unit)
    (bounds : Beobachtung.Schrankendaten Nat Rahmen) {a : AussenStart} :
    ∀ c, LaderZaehlungVoll u
      ((I.startzustand ((fragment .unit u).einheit P bounds) a).2.lokal c) := by
  intro c
  unfold I.startzustand
  dsimp only [Fragment.einheit]
  rw [show (fragment .unit u).eintritte = (programm u).eintritte from rfl]
  simp only [startdaten, Zustand.start]
  rw [programm_eintritte_none u c]
  simp only [Option.getD_none]
  by_cases hc : c = eintritt
  · simp only [hc, if_true]
    exact lzvStartRahmen u (fragment .unit u).eingang P a.regions
  · simp only [hc, if_false]
    exact lzvStartRahmen u (fragment .unit u).eingang P []

private theorem lzvUpdate (u : Ast.Unit) {frames : Kontext → Rahmen} {r : Rahmen} {c : Kontext}
    (ok : ∀ d, LaderZaehlungVoll u (frames d)) (new : LaderZaehlungVoll u r) :
    ∀ d, LaderZaehlungVoll u (Function.update frames c r d) := by
  intro d
  by_cases h : d = c
  · subst d
    simpa only [Function.update_self] using new
  · simpa only [Function.update_of_ne h] using ok d

private theorem lzvTransferGrenze (u : Ast.Unit) {r : Rahmen} (here : LaderLage u r)
    {b : Befehl} (lookup : (programm u).code[r.pc]? = some b) (live : Nat → Bool)
    (stapel : Option Nat) (v : Int) (good : LaderZaehlungVoll u r) :
    LaderZaehlungVoll u ((b.form.mitStapelgrenze stapel).uebertrag r live v) := by
  unfold Schrittform.mitStapelgrenze
  cases stapel with
  | none =>
      change LaderZaehlungVoll u (b.uebertrag r live v)
      exact LaderZaehlungVoll.uebertrag u here lookup good
  | some n =>
      change LaderZaehlungVoll u (r.begrenzeStapel (b.uebertrag r live v) n)
      unfold Rahmen.begrenzeStapel
      split
      · exact LaderZaehlungVoll.uebertrag u here lookup good
      · simpa only [LaderZaehlungVoll, LaderZaehlung, Rahmen.halt] using good

private theorem lzvNach (u : Ast.Unit) {b : Befehl} {c : Kontext} {s : Zustand}
    (ok : ∀ d, LaderZaehlungVoll u (s.lokal d))
    (here : LaderLage u (s.lokal c))
    (lookup : (programm u).code[(s.lokal c).pc]? = some b)
    (stapel : Option Nat) (v : Int) :
    ∀ d, LaderZaehlungVoll u (((b.form.mitStapelgrenze stapel).nach c s v).lokal d) := by
  unfold Schrittform.nach
  exact lzvUpdate u ok (lzvTransferGrenze u here lookup s.regionLive stapel v (ok c))

private theorem lzvFaedenNach (u : Ast.Unit) {b : Befehl}
    {c : Kontext} {s : Zustand} {plans : List Plan} {stapel : Option Nat}
    (ok : ∀ d, LaderZaehlungVoll u (s.lokal d))
    (here : LaderLage u (s.lokal c))
    (lookup : (programm u).code[(s.lokal c).pc]? = some b) :
    ∀ d, LaderZaehlungVoll u (((b.form.mitStapelgrenze stapel).faedenNach c s).lokal d) := by
  have source := fragment_quellklassenrein .unit u b (List.mem_of_getElem? lookup)
  have notStarte : b.klasse ≠ .starte := by
    intro h
    rcases source with ⟨hloc | hruf⟩ | ⟨z, hz⟩
    · rw [hloc] at h; cases h
    · rw [hruf] at h; cases h
    · rw [hz] at h
      cases z <;> simp only [Befehl.klasse, Zugriffsform.klasse, reduceCtorEq] at h
  have notBeende : b.klasse ≠ .beende := by
    intro h
    rcases source with ⟨hloc | hruf⟩ | ⟨z, hz⟩
    · rw [hloc] at h; cases h
    · rw [hruf] at h; cases h
    · rw [hz] at h
      cases z <;> simp only [Befehl.klasse, Zugriffsform.klasse, reduceCtorEq] at h
  have notVerbinde : b.klasse ≠ .verbinde := by
    intro h
    rcases source with ⟨hloc | hruf⟩ | ⟨z, hz⟩
    · rw [hloc] at h; cases h
    · rw [hruf] at h; cases h
    · rw [hz] at h
      cases z <;> simp only [Befehl.klasse, Zugriffsform.klasse, reduceCtorEq] at h
  cases stapel with
  | none =>
      simp only [Schrittform.mitStapelgrenze]
      unfold Schrittform.faedenNach
      simp only [Befehl.form]
      split
      all_goals first
        | exact False.elim (notStarte (by assumption))
        | exact False.elim (notBeende (by assumption))
        | exact False.elim (notVerbinde (by assumption))
        | exact lzvNach u ok here lookup none 0
  | some n =>
      simp only [Schrittform.mitStapelgrenze]
      unfold Schrittform.faedenNach
      simp only [Befehl.form]
      split
      all_goals first
        | exact False.elim (notStarte (by assumption))
        | exact False.elim (notBeende (by assumption))
        | exact False.elim (notVerbinde (by assumption))
        | exact lzvNach u ok here lookup (some n) 0

private theorem lzvIdeal (u : Ast.Unit) {b : Befehl}
    {c : Kontext} {s u' : Zustand} {plans : List Plan} {stapel : Option Nat}
    (ok : ∀ d, LaderZaehlungVoll u (s.lokal d))
    (here : LaderLage u (s.lokal c))
    (lookup : (programm u).code[(s.lokal c).pc]? = some b)
    (notVerbrauche : b.klasse ≠ .verbrauche)
    (step : (b.form.mitStapelgrenze stapel).ideal c s PUnit.unit plans u') :
    ∀ d, LaderZaehlungVoll u (u'.lokal d) := by
  unfold Schrittform.ideal at step
  cases hk : b.klasse <;>
    simp only [Befehl.form, Schrittform.mitStapelgrenze, hk] at step
  case lokal | ruf | maskiere | prioritaet | sendeUnterbrechung | leiteLeitung =>
    obtain ⟨_, hEq⟩ := step
    rw [hEq]
    exact lzvNach u ok here lookup stapel 0
  case verbrauche =>
    exact (notVerbrauche hk).elim
  case lesen | schreiben | rmw | zaun | sperre | frage =>
    cases step with
    | inl refused =>
        have hEq := refused.2.2
        rw [hEq]
        exact lzvUpdate u ok (by
          simpa only [LaderZaehlungVoll, LaderZaehlung, Rahmen.halt] using ok c)
    | inr allowed =>
        obtain ⟨_, w, hw⟩ := allowed
        have hEq := hw.2.2
        rw [hEq]
        exact lzvNach u ok here lookup stapel w
  case starte | beende | verbinde | wechsle =>
    cases step with
    | inl refused =>
        have hEq := refused.2.2
        rw [hEq]
        exact lzvUpdate u ok (by
          simpa only [LaderZaehlungVoll, LaderZaehlung, Rahmen.halt] using ok c)
    | inr allowed =>
        have hEq := allowed.2.2
        rw [hEq]
        simpa only [Befehl.form, Schrittform.mitStapelgrenze, hk] using
          (lzvFaedenNach (u := u) (stapel := stapel) ok here lookup)

/-- The full loader count is an invariant of every frame of an admitted run. -/
theorem laderZaehlung_lauf_fragment {P : Plattform} (u : Ast.Unit)
    (bounds : Beobachtung.Schrankendaten Nat Rahmen) {h : Katalog.Umgebung}
    {ρ : Lauf ((fragment .unit u).einheit P bounds)}
    (run : Laeufe ((fragment .unit u).einheit P bounds) h ρ)
    (t : Nat) {s : Zustand} (cut : ρ.zeit.zustand t = some s) :
    ∀ c, LaderZaehlungVoll u (s.lokal c) := by
  induction t generalizing s with
  | zero =>
      rw [((fragment .unit u).laden_start P bounds (run.anfang.symm.trans cut)).1]
      exact lzvStartZustand u bounds
  | succ t ih =>
      have tick := ρ.zeit.takt t
      rw [cut] at tick
      cases before : ρ.zeit.zustand t with
      | none =>
          rw [before] at tick
          cases tick with
          | wartet _ same _ => cases same
          | schritt _ step => cases step
      | some prev =>
          rw [before] at tick
          have ok := ih before
          have lage := lagerLage_lauf_fragment u bounds run t before
          cases tick with
          | wartet _ same _ => cases same; exact ok
          | schritt label step =>
              cases step with
              | schritt step =>
                  cases step with
                  | kontext _ _ rule effect =>
                      obtain ⟨b, head, instruction⟩ := rule
                      obtain ⟨_, _, _, v, protocol, _, after⟩ := effect
                      rw [after]
                      intro d
                      change LaderZaehlungVoll u (v.lokal d)
                      rw [protokoll_lokal protocol]
                      have headPos := kopf_position head
                      have rein := fragment_quellklassenrein .unit u b (List.mem_of_getElem? headPos)
                      have notVerbrauche : b.klasse ≠ .verbrauche := by
                        intro hverb
                        rcases rein with (hloc | hruf) | ⟨z, hz⟩
                        · rw [hloc] at hverb; cases hverb
                        · rw [hruf] at hverb; cases hverb
                        · rw [hz] at hverb
                          simp only [Befehl.klasse, Zugriffsform.klasse] at hverb
                          cases z <;> cases hverb
                      exact lzvIdeal u ok (lage _) headPos notVerbrauche instruction d
                  | antwort _ answer =>
                      obtain ⟨_, _, _, after⟩ := answer
                      rw [after]
                      exact ok
                  | interrupt _ interrupt =>
                      obtain ⟨_, _, _, _, _, _, _, _, _, _, after⟩ := interrupt
                      rw [after]
                      exact ok
                  | absturz crash =>
                      obtain ⟨_, _, _, _, rfl⟩ := crash
                      intro d
                      unfold Zustand.wiederanlauf
                      dsimp only [Fragment.einheit, einrichtung, Zustand.start]
                      rw [show (fragment .unit u).eintritte = (programm u).eintritte from rfl]
                      simp only [startdaten]
                      rw [programm_eintritte_none u d]
                      simp only [Option.getD_none]
                      by_cases hd : d = eintritt <;> simp only [hd, if_true, if_false]
                      all_goals exact lzvStartRahmen u (fragment .unit u).eingang .x86_64 []
                  | iommu dma => rw [dma.lokal]; exact ok

/-- The counting premise of the install discharge follows from the run itself. -/
theorem LaderZaehlung_aus_lauf {P : Plattform} (u : Ast.Unit)
    (bounds : Beobachtung.Schrankendaten Nat Rahmen) {h : Katalog.Umgebung}
    {ρ : Lauf ((fragment .unit u).einheit P bounds)}
    (run : Laeufe ((fragment .unit u).einheit P bounds) h ρ)
    (t : Nat) {s : Zustand} (cut : ρ.zeit.zustand t = some s) :
    ∀ c, LaderZaehlung u (s.lokal c) := by
  intro c
  exact (laderZaehlung_lauf_fragment u bounds run t cut c).1

end Gabbro.Core.Ast.InternalState
