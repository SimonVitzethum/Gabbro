/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Layout/Run/LaderLageLaufFragment.lean
  Subject:   The loader-location run invariant for a plain unit fragment with
             arbitrary bounds. This is the fragment-level form of
             `laderLage_lauf`: every unactivated frame of an admitted run stands
             in the loader band, and so does every unactivated saved continuation.
-/
module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Lader.LaderLageLauf
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.EintritteLeer
public import Core.Ast.Semantik.Runtime.Atom.Klassenrein
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog
open Gabbro.Core.Beobachtung

private theorem lagerPcUnitNull (u : Ast.Unit) : LaderPcUnit u 0 := by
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

private theorem lagerFrag_startRahmen (u : Ast.Unit) (scope : Scope) (platform : Plattform)
    (regions : List Strecke) :
    LaderLage u ({ Rahmen.start scope with platform := platform, arrivalRegions := regions } : Rahmen) := by
  constructor
  · intro f
    simp only [Rahmen.start] at f ⊢
    exact lagerPcUnitNull u
  · intro k mem
    simp only [Rahmen.start] at mem
    cases mem

private theorem lagerFrag_startZustand {P : Plattform} (u : Ast.Unit)
    (bounds : Beobachtung.Schrankendaten Nat Rahmen) {a : AussenStart} :
    ∀ c, LaderLage u ((I.startzustand ((fragment .unit u).einheit P bounds) a).2.lokal c) := by
  intro c
  unfold I.startzustand
  dsimp only [Fragment.einheit]
  rw [show (fragment .unit u).eintritte = (programm u).eintritte from rfl]
  simp only [startdaten, Zustand.start]
  rw [programm_eintritte_none u c]
  simp only [Option.getD_none]
  by_cases hc : c = eintritt
  · simp only [hc, if_true]
    exact lagerFrag_startRahmen u (fragment .unit u).eingang P a.regions
  · simp only [hc, if_false]
    exact lagerFrag_startRahmen u (fragment .unit u).eingang P []

private theorem lagerFrag_update (u : Ast.Unit) {frames : Kontext → Rahmen} {r : Rahmen} {c : Kontext}
    (ok : ∀ d, LaderLage u (frames d)) (new : LaderLage u r) :
    ∀ d, LaderLage u (Function.update frames c r d) := by
  intro d
  by_cases h : d = c
  · subst d
    simpa only [Function.update_self] using new
  · simpa only [Function.update_of_ne h] using ok d

private theorem lagerFrag_transferGrenze (u : Ast.Unit) {r : Rahmen} (here : LaderLage u r)
    {b : Befehl} (lookup : (programm u).code[r.pc]? = some b) (live : Nat → Bool)
    (stapel : Option Nat) (v : Int) :
    LaderLage u ((b.form.mitStapelgrenze stapel).uebertrag r live v) := by
  unfold Schrittform.mitStapelgrenze
  cases stapel with
  | none =>
      change LaderLage u (b.uebertrag r live v)
      exact LaderLage.uebertrag u here lookup (v := v)
  | some n =>
      change LaderLage u (r.begrenzeStapel (b.uebertrag r live v) n)
      unfold Rahmen.begrenzeStapel
      split
      · exact LaderLage.uebertrag u here lookup (v := v)
      · simpa only [LaderLage, Rahmen.halt] using here

private theorem lagerFrag_nach (u : Ast.Unit) {b : Befehl} {c : Kontext} {s : Zustand}
    (ok : ∀ d, LaderLage u (s.lokal d))
    (lookup : (programm u).code[(s.lokal c).pc]? = some b)
    (stapel : Option Nat) (v : Int) :
    ∀ d, LaderLage u (((b.form.mitStapelgrenze stapel).nach c s v).lokal d) := by
  unfold Schrittform.nach
  exact lagerFrag_update u ok
    (lagerFrag_transferGrenze u (ok c) lookup s.regionLive stapel v)

private theorem lagerFrag_faedenNach (u : Ast.Unit) {b : Befehl} {c : Kontext} {s : Zustand}
    (ok : ∀ d, LaderLage u (s.lokal d))
    (lookup : (programm u).code[(s.lokal c).pc]? = some b)
    (stapel : Option Nat) :
    ∀ d, LaderLage u (((b.form.mitStapelgrenze stapel).faedenNach c s).lokal d) := by
  have source := fragment_quellklassenrein .unit u b (List.mem_of_getElem? lookup)
  have notStarte : b.klasse ≠ .starte := by
    intro h
    rcases source with ⟨hloc | hruf⟩ | ⟨z, hz⟩
    · rw [hloc] at h
      cases h
    · rw [hruf] at h
      cases h
    · rw [hz] at h
      cases z <;> simp only [Befehl.klasse, Zugriffsform.klasse, reduceCtorEq] at h
  have notBeende : b.klasse ≠ .beende := by
    intro h
    rcases source with ⟨hloc | hruf⟩ | ⟨z, hz⟩
    · rw [hloc] at h
      cases h
    · rw [hruf] at h
      cases h
    · rw [hz] at h
      cases z <;> simp only [Befehl.klasse, Zugriffsform.klasse, reduceCtorEq] at h
  have notVerbinde : b.klasse ≠ .verbinde := by
    intro h
    rcases source with ⟨hloc | hruf⟩ | ⟨z, hz⟩
    · rw [hloc] at h
      cases h
    · rw [hruf] at h
      cases h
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
        | exact lagerFrag_nach u ok lookup none 0
  | some n =>
      simp only [Schrittform.mitStapelgrenze]
      unfold Schrittform.faedenNach
      simp only [Befehl.form]
      split
      all_goals first
        | exact False.elim (notStarte (by assumption))
        | exact False.elim (notBeende (by assumption))
        | exact False.elim (notVerbinde (by assumption))
        | exact lagerFrag_nach u ok lookup (some n) 0

private theorem lagerFrag_ideal (u : Ast.Unit) {b : Befehl}
    {c : Kontext} {s u' : Zustand} {plans : List Plan} {stapel : Option Nat}
    (ok : ∀ d, LaderLage u (s.lokal d))
    (lookup : (programm u).code[(s.lokal c).pc]? = some b)
    (notVerbrauche : b.klasse ≠ .verbrauche)
    (step : (b.form.mitStapelgrenze stapel).ideal c s PUnit.unit plans u') :
    ∀ d, LaderLage u (u'.lokal d) := by
  unfold Schrittform.ideal at step
  cases hk : b.klasse <;>
    simp only [Befehl.form, Schrittform.mitStapelgrenze, hk] at step
  case lokal | ruf | maskiere | prioritaet | sendeUnterbrechung | leiteLeitung =>
    obtain ⟨_, hEq⟩ := step
    rw [hEq]
    exact lagerFrag_nach u ok lookup stapel 0
  case verbrauche =>
    exact (notVerbrauche hk).elim
  case lesen | schreiben | rmw | zaun | sperre | frage =>
    cases step with
    | inl refused =>
        have hEq := refused.2.2
        rw [hEq]
        exact lagerFrag_update u ok (by simpa only [LaderLage, Rahmen.halt] using ok c)
    | inr allowed =>
        obtain ⟨_, w, hw⟩ := allowed
        have hEq := hw.2.2
        rw [hEq]
        exact lagerFrag_nach u ok lookup stapel w
  case starte | beende | verbinde | wechsle =>
    cases step with
    | inl refused =>
        have hEq := refused.2.2
        rw [hEq]
        exact lagerFrag_update u ok (by simpa only [LaderLage, Rahmen.halt] using ok c)
    | inr allowed =>
        have hEq := allowed.2.2
        rw [hEq]
        simpa only [Befehl.form, Schrittform.mitStapelgrenze, hk] using
          (lagerFrag_faedenNach u ok lookup stapel)

/-- The loader-location invariant for every frame of an admitted plain-unit run. -/
theorem lagerLage_lauf_fragment {P : Plattform} (u : Ast.Unit)
    (bounds : Beobachtung.Schrankendaten Nat Rahmen) {h : Katalog.Umgebung}
    {ρ : Lauf ((fragment .unit u).einheit P bounds)}
    (run : Laeufe ((fragment .unit u).einheit P bounds) h ρ)
    (t : Nat) {s : Zustand} (cut : ρ.zeit.zustand t = some s) :
    ∀ c, LaderLage u (s.lokal c) := by
  induction t generalizing s with
  | zero =>
      rw [((fragment .unit u).laden_start P bounds (run.anfang.symm.trans cut)).1]
      exact lagerFrag_startZustand u bounds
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
                      change LaderLage u (v.lokal d)
                      rw [protokoll_lokal protocol]
                      have headPos := kopf_position head
                      have rein := fragment_quellklassenrein .unit u b (List.mem_of_getElem? headPos)
                      have notVerbrauche : b.klasse ≠ .verbrauche := by
                        intro hverb
                        rcases rein with (hloc | hruf) | ⟨z, hz⟩
                        · rw [hloc] at hverb
                          cases hverb
                        · rw [hruf] at hverb
                          cases hverb
                        · rw [hz] at hverb
                          simp only [Befehl.klasse, Zugriffsform.klasse] at hverb
                          cases z <;> cases hverb
                      exact lagerFrag_ideal u ok headPos notVerbrauche instruction d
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
                      all_goals exact lagerFrag_startRahmen u (fragment .unit u).eingang .x86_64 []
                  | iommu dma => rw [dma.lokal]; exact ok

end Gabbro.Core.Ast.InternalState
