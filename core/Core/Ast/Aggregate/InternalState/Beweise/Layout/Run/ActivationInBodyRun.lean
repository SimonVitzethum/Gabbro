/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Layout/Run/ActivationInBodyRun.lean
  Subject:   Run-level frame body invariant: every active or saved pointer of a
              reached frame lies inside the body of its named installed function.
              The frame-level transport carries the invariant across each step;
              the loader class restriction excludes lifecycle and consume steps.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Layout.Run.ActivationInBodyAuswerten
public import Core.Ast.Aggregate.InternalState.Beweise.Layout.Run.FunctionHasContinuation
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.Mass.FunktionenHerkunftLauf
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Lader.LaderLauf
public import Core.Ast.Semantik.Runtime.Atom.Klassenrein
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog
open Gabbro.Core.Beobachtung

private theorem kopf_stopp_none {code : List Befehl} {s : Zustand} {c : Kontext} {b : Befehl}
    (h : kopf code s c = some b) : (s.lokal c).stopp = none := by
  have hlaeuft : s.status c = .laeuft := by
    unfold kopf at h
    cases hs : s.status c with
    | laeuft => rfl
    | ruht => rw [hs] at h; cases h
    | beendet _ => rw [hs] at h; cases h
  by_contra hns
  have hstopp : (s.lokal c).stopp.isNone = false := by
    cases hstop : (s.lokal c).stopp with
    | none => exact (hns hstop).elim
    | some _ => rfl
  have hnot : ¬ (s.lokal c).stopp.isNone = true := by
    intro ht
    rw [hstopp] at ht
    cases ht
  rw [kopf, hlaeuft] at h
  cases hr : (s.lokal c).rueckgabe with
  | none =>
      rw [hr, if_neg hnot] at h
      cases h
  | some _ =>
      rw [hr] at h
      cases h

private theorem activationInBodyUpdate {u : Ast.Unit} {frames : Kontext → Rahmen} {r : Rahmen}
    {c : Kontext} (ok : ∀ d, ActivationInBody u (frames d)) (new : ActivationInBody u r) :
    ∀ d, ActivationInBody u (Function.update frames c r d) := by
  intro d
  by_cases h : d = c
  · subst d
    simpa only [Function.update_self] using new
  · simpa only [Function.update_of_ne h] using ok d

private theorem activationInBodyTransferGrenze (u : Ast.Unit) {r : Rahmen} {b : Befehl}
    {live : Nat → Bool} {stapel : Option Nat} {v : Int}
    (head : (programm u).code[r.pc]? = some b) (rStopp : r.stopp = none)
    (herkunft : FunktionenHerkunft u r) (fhc : FunctionHasContinuation r)
    (ok : ActivationInBody u r) :
    ActivationInBody u ((b.form.mitStapelgrenze stapel).uebertrag r live v) := by
  cases stapel with
  | none =>
      simpa only [Schrittform.mitStapelgrenze, Befehl.form] using
        (ActivationInBodyUebertrag u head rStopp herkunft fhc ok (v := v))
  | some n =>
      simp only [Schrittform.mitStapelgrenze]
      change ActivationInBody u (r.begrenzeStapel (b.uebertrag r live v) n)
      unfold Rahmen.begrenzeStapel
      split
      · exact ActivationInBodyUebertrag u head rStopp herkunft fhc ok (v := v)
      · exact ActivationInBody.halt u ok _

private theorem activationInBodyNach (u : Ast.Unit) {b : Befehl} {c : Kontext} {s : Zustand}
    {stapel : Option Nat} (ok : ∀ d, ActivationInBody u (s.lokal d))
    (transfer : ∀ v, ActivationInBody u
      ((b.form.mitStapelgrenze stapel).uebertrag (s.lokal c) s.regionLive v))
    (v : Int) : ∀ d, ActivationInBody u (((b.form.mitStapelgrenze stapel).nach c s v).lokal d) := by
  unfold Schrittform.nach
  exact activationInBodyUpdate ok (transfer v)

private theorem activationInBodyFaedenNach (u : Ast.Unit) {b : Befehl} {c : Kontext} {s : Zustand}
    {stapel : Option Nat} (ok : ∀ d, ActivationInBody u (s.lokal d))
    (head : (programm u).code[(s.lokal c).pc]? = some b)
    (rStopp : (s.lokal c).stopp = none) (herkunft : FunktionenHerkunft u (s.lokal c))
    (fhc : FunctionHasContinuation (s.lokal c)) :
    ∀ d, ActivationInBody u (((b.form.mitStapelgrenze stapel).faedenNach c s).lokal d) := by
  have source := fragment_quellklassenrein .unit u b (List.mem_of_getElem? head)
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
  have transfer (v : Int) : ActivationInBody u
      ((b.form.mitStapelgrenze stapel).uebertrag (s.lokal c) s.regionLive v) :=
    activationInBodyTransferGrenze u head rStopp herkunft fhc (ok c) (v := v)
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
        | exact activationInBodyNach u ok transfer 0
  | some n =>
      simp only [Schrittform.mitStapelgrenze]
      unfold Schrittform.faedenNach
      simp only [Befehl.form]
      split
      all_goals first
        | exact False.elim (notStarte (by assumption))
        | exact False.elim (notBeende (by assumption))
        | exact False.elim (notVerbinde (by assumption))
        | exact activationInBodyNach u ok transfer 0

private theorem activationInBodyIdeal (u : Ast.Unit) {b : Befehl} {c : Kontext} {s u' : Zustand}
    {plans : List Plan} {stapel : Option Nat} (ok : ∀ d, ActivationInBody u (s.lokal d))
    (head : (programm u).code[(s.lokal c).pc]? = some b)
    (rStopp : (s.lokal c).stopp = none) (herkunft : FunktionenHerkunft u (s.lokal c))
    (fhc : FunctionHasContinuation (s.lokal c))
    (notVerbrauche : b.klasse ≠ .verbrauche)
    (step : (b.form.mitStapelgrenze stapel).ideal c s PUnit.unit plans u') :
    ∀ d, ActivationInBody u (u'.lokal d) := by
  have transfer (v : Int) : ActivationInBody u
      ((b.form.mitStapelgrenze stapel).uebertrag (s.lokal c) s.regionLive v) :=
    activationInBodyTransferGrenze u head rStopp herkunft fhc (ok c) (v := v)
  unfold Schrittform.ideal at step
  cases hk : b.klasse <;> simp only [Befehl.form, Schrittform.mitStapelgrenze, hk] at step
  case lokal | ruf | maskiere | prioritaet | sendeUnterbrechung | leiteLeitung =>
    obtain ⟨_, hEq⟩ := step
    rw [hEq]
    exact activationInBodyNach u ok transfer 0
  case verbrauche => exact (notVerbrauche hk).elim
  case lesen | schreiben | rmw | zaun | sperre | frage =>
    cases step with
    | inl refused =>
        have hEq := refused.2.2
        rw [hEq]
        exact activationInBodyUpdate ok (ActivationInBody.halt u (ok c) _)
    | inr allowed =>
        obtain ⟨_, w, hw⟩ := allowed
        have hEq := hw.2.2
        rw [hEq]
        exact activationInBodyNach u ok transfer w
  case starte | beende | verbinde | wechsle =>
    cases step with
    | inl refused =>
        have hEq := refused.2.2
        rw [hEq]
        exact activationInBodyUpdate ok (ActivationInBody.halt u (ok c) _)
    | inr allowed =>
        have hEq := allowed.2.2
        rw [hEq]
        simpa only [Befehl.form, Schrittform.mitStapelgrenze, hk] using
          (activationInBodyFaedenNach u ok head rStopp herkunft fhc (stapel := stapel))

/-- The frame body invariant holds in every frame of an admitted run. -/
theorem activationInBody_run (p : Fragment) (P : Plattform)
    (bounds : Beobachtung.Schrankendaten Nat Rahmen)
    {ρ : Lauf (p.einheit P bounds)} {h : Katalog.Umgebung}
    (run : Laeufe (p.einheit P bounds) h ρ)
    (u : Ast.Unit) (codeEq : p.code = (programm u).code)
    (t : Nat) (cut : ρ.zeit.zustand t = some s) : ∀ c, ActivationInBody u (s.lokal c) := by
  induction t generalizing s with
  | zero =>
      rw [(p.laden_start P bounds (run.anfang.symm.trans cut)).1]
      intro c
      by_cases hc : c = eintritt
      · subst c
        simpa only [I.startzustand, Fragment.einheit, Zustand.start, startdaten, if_pos rfl, if_true] using
          ActivationInBody.start u p.eingang 0 P ρ.start.regions (p.oeffentlicheKanaele ρ.start)
      · simpa only [I.startzustand, Fragment.einheit, Zustand.start, startdaten, if_neg hc] using
          ActivationInBody.start u p.eingang (Option.getD (p.eintritte c) 0) P [] (fun _ _ => none)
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
                      change ActivationInBody u (v.lokal d)
                      rw [protokoll_lokal protocol]
                      have headPos := kopf_position head
                      rw [codeEq] at headPos
                      have rStopp := kopf_stopp_none head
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
                      have allOk : ∀ d, ActivationInBody u (prev.lokal d) := ok
                      exact activationInBodyIdeal u allOk headPos rStopp
                        ((funktionenHerkunft_lauf p P bounds run u codeEq t before) _)
                        ((functionHasContinuation_lauf p P bounds run t before) _)
                        notVerbrauche (stapel := bounds.stapel) instruction d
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
                       exact fun _ => ActivationInBody.start u p.eingang _ _ _ _
                  | iommu dma => rw [dma.lokal]; exact ok

end Gabbro.Core.Ast.InternalState
