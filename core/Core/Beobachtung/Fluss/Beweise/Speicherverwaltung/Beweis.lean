module

public import Core.Beobachtung.Speicherverwaltung
import Core.Beobachtung.Fluss.Beweise.Speicherverwaltung.Kopplung
import Core.Ast.LowLevel.Mem.Proofs.Flush.Origins

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Ast.LowLevel

private theorem contextEvent {k code} {ρ : MemRun k code} {t c w spur before after}
    (start : ρ.zeit.zustand t = some before) (finish : ρ.zeit.zustand (t + 1) = some after)
    (record : ρ.zeit.spur t = some (.kontext c w, spur)) :
    MemStepAt ρ t before (.kontext c w, spur) after := by
  have tick := ρ.zeit.takt t
  rw [start, finish, record] at tick
  cases tick with
  | wartet impossible _ _ => cases impossible
  | schritt label ran =>
    cases Option.some.inj label
    cases ran with
    | schritt step => exact ⟨start, record, finish, step⟩

private noncomputable def terminations {k : Katalog} {code : List MemInstruction} (s n : MemState) :
    List (NiedrigesEreignis Nat UInt8 PUnit MemInstruction) := by
  classical
  let ended := neuBeendet s n (memProgram k code).etiketten
  exact if ∃ d, (ended d).isSome = true then [.ende ended] else []

/-- The checked memory step has no public memory, device or timing observation. A handler
    return can publish its terminal state through the ordinary exit observation. -/
private theorem contextObservation {k code} {ρ : MemRun k code} {t c w spur s n}
    (event : MemStepAt ρ t s (.kontext c w, spur) n) (predictor : Praediktor) :
    schrittBeob ρ predictor t = terminations (k := k) (code := code) s n := by
  classical
  obtain ⟨f, frame, head, _, label, successor⟩ := memKontextSchrittGenau event.2.2.2
  have memory : spur.speicher = [] := congrArg SchrittSpur.speicher label
  have outside : spur.aussen.flatMap (aussenBeob (memProgram k code)) = [] := by
    rw [label]
    cases key : f.abschluss s c <;>
      simp only [MemInstruction.schrittSpur, key, Option.map, Option.toList, List.flatMap_nil,
        List.flatMap_cons, aussenBeob, List.nil_append]
  have booking : n.buchung = s.buchung := by
    rw [successor]
    cases f <;> rfl
  have commit : commitBeob (Form := MemInstruction) (memProgram k code).katalog.plattform s n = [] := by
    rw [commitBeob, booking, List.drop_length, List.filterMap_nil]
  have form : kontextBeob ρ predictor t c s n spur = [] := by
    rw [kontextBeob]
    dsimp only
    have output : ausgabeBeob (memProgram k code) c (s.lokal c) (n.lokal c) = [] := rfl
    have time : zeitBeob ρ c (s.lokal c) (n.lokal c) = [] := rfl
    rw [commit, output, time, head]
    have spec : (memProgram k code).katalog.plattform.spekulationshuelle.zugriffe
        ((memProgram k code).fluss.spekulativ f (s.lokal c) predictor) = [] := by
      change k.plattform.spekulationshuelle.zugriffe _ = []
      cases k.plattform <;> rfl
    have constant : (memProgram k code).fluss.konstantzeit f = false := rfl
    simp only [spec, constant, Bool.false_eq_true, if_false, List.map_nil,
      List.nil_append, List.append_nil]
  rw [schrittBeob, event.1, event.2.1, event.2.2.1]
  simp only [memory, outside, List.filterMap_nil, form, List.nil_append, terminations]

private theorem contextPublic {k code} {ρ : MemRun k code} {t c w spur s n}
    (event : MemStepAt ρ t s (.kontext c w, spur) n) :
    n.initial = s.initial ∧
    ∀ d, AntwortSicht (memProgram k code) n d = AntwortSicht (memProgram k code) s d := by
  obtain ⟨f, _, _, _, _, rfl⟩ := memKontextSchrittGenau event.2.2.2
  cases f <;> exact ⟨rfl, fun _ => rfl⟩

private theorem appendCommon {Ort Wert Grund Form : Type} {decl : Nat → Option (Freigabe Wert)}
    {left right : List (NiedrigesEreignis Ort Wert Grund Form)}
    (related : List.Forall₂ (EreignisAequiv decl) left right)
    (extra : List (NiedrigesEreignis Ort Wert Grund Form)) :
    List.Forall₂ (EreignisAequiv decl) (left ++ extra) (right ++ extra) := by
  induction related with
  | nil =>
    change List.Forall₂ (EreignisAequiv decl) extra extra
    induction extra with
    | nil => exact .nil
    | cons e rest ih => exact .cons (.gleich e) ih
  | cons related _ ih => exact .cons related ih

/-- Every memory context step preserves the existing public coupling. The matching
    interrupt handler returns with the same public outcome in both executions. -/
theorem speicherverwaltungNI : SpeicherverwaltungsNIAussage := by
  intro k code f _ h₁ h₂ ρ₁ ρ₂ comparison predictor t c w spur before atBefore _ record coupling
  classical
  obtain ⟨_, right, _, atRight, _, _, _, _⟩ := memKontrollgleich_amSchnitt comparison t
  obtain ⟨after, afterRight, atAfter, atAfterRight, next, _, _, _⟩ :=
    memKontrollgleich_amSchnitt comparison (t + 1)
  have leftStep := contextEvent atBefore atAfter record
  obtain ⟨trace, other, rightStep⟩ := memKontext_synchron comparison leftStep atRight
  have otherEq := Option.some.inj (rightStep.2.2.1.symm.trans atAfterRight)
  subst other
  obtain ⟨oldPublic, _, _, _, status, _⟩ := coupling.2.1 before right atBefore atRight
  have identical : schrittBeob ρ₁ predictor t = schrittBeob ρ₂ predictor t := by
    rw [contextObservation leftStep predictor, contextObservation rightStep predictor]
    have endEq : neuBeendet before after (memProgram k code).etiketten =
        neuBeendet right afterRight (memProgram k code).etiketten := by
      funext d
      simp only [neuBeendet, status, next.status]
    simp only [terminations, endEq]
  let left := NiedrigeBeob (memProgram k code) ρ₁ predictor t
  let prior := NiedrigeBeob (memProgram k code) ρ₂ predictor t
  let extra := schrittBeob ρ₂ predictor t
  have length : left.length = prior.length := coupling.2.2
  have old : List.Forall₂ (EreignisAequiv (memProgram k code).fluss.freigabe) left prior := by
    have related := coupling.1
    change List.Forall₂ _ left (prior.take left.length) at related
    rwa [length, List.take_of_length_le (Nat.le_refl _)] at related
  have length' : (left ++ extra).length = (prior ++ extra).length := by
    simp only [List.length_append, length]
  refine ⟨?_, ?_, ?_⟩
  · change List.Forall₂ _ (left ++ schrittBeob ρ₁ predictor t)
      ((prior ++ extra).take (left ++ schrittBeob ρ₁ predictor t).length)
    rw [identical]
    change List.Forall₂ _ (left ++ extra) ((prior ++ extra).take (left ++ extra).length)
    rw [length', List.take_of_length_le (Nat.le_refl _)]
    exact appendCommon old extra
  · intro s u atS atU
    have sameL := Option.some.inj (atS.symm.trans atAfter)
    have sameR := Option.some.inj (atU.symm.trans atAfterRight)
    subst s
    subst u
    obtain ⟨_, _, initial, _, _, answers⟩ := oldPublic
    obtain ⟨initialL, answerL⟩ := contextPublic leftStep
    obtain ⟨initialR, answerR⟩ := contextPublic rightStep
    refine ⟨⟨?_, ?_, ?_, next.rechte, next.leihen, ?_⟩,
      next.epoche, next.geliefert, next.kerne, next.status, next.software⟩
    · rw [next.lokal]
      intro d slot _
      rfl
    · intro d
      rw [next.status]
    · intro x
      rw [initialL, initialR]
      exact initial x
    · intro d
      rw [answerL, answerR]
      exact answers d
  · change (left ++ schrittBeob ρ₁ predictor t).length = (prior ++ extra).length
    rw [identical]
    exact length'

end Gabbro.Core.Beobachtung
