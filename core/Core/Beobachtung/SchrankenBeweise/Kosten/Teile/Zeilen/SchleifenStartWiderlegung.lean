module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.SchleifenStartRest
import Core.Sicherheit.Praefix

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- The raw loop-start row obligation is false. A unit without a main function
    has no residual profile, yet its emitted counter-installation instruction
    still ticks: the entry frame can be placed directly at that instruction. -/
theorem schleifenStartZeilenPflicht_widerlegt : ¬ schleifenStartZeilenPflicht := by
  intro obligation
  let name : Identifier := keywordName 'x' [] (by decide) (fun _ h => (List.not_mem_nil h).elim)
  let loop : Stmt (writtenResult none) (functionScope [] []) (functionScope [] []) :=
    .whileBounded .trueLit (.lit 1) trivial (by omega) name (.braces .done)
  let u : UnitMitSchranken := ⟨⟨[], .step
    (.function name (directName_of_singleton rfl) [] none
      (fun _ mem => (List.not_mem_nil mem).elim) none (.braces (.step loop .done))
      List.nodup_nil (fun h => nomatch h) none)
    .done⟩, Schrankendeklaration.leer⟩
  let E := einheitMitSchranken .x86_64 u
  let H := Hosted.umgebung []
  let hw := Hosted.hardware []
  have hardware : Hardware E.katalog H := Hosted.erlaubt []
  obtain ⟨s, zul⟩ := zulStart_erfuellbar hardware Sicherheit.Laufkonstruktion.bild_gueltig
  obtain ⟨k, assigned⟩ := zul.2.2.1 0 (Nat.zero_lt_succ _)
  have kZero : k = 0 := Nat.lt_one_iff.mp (zul.2.2.2.1 0 k assigned).2
  subst k
  let start := (I.startzustand E s).2
  let before : Zustand := { start with
    lokal := Function.update start.lokal eintritt
      { (start.lokal eintritt) with pc := 2 } }
  have dispatch : (before.kerne 0).laeuft = some eintritt := by
    change (if some 0 = s.assignment 0 then some eintritt else none) = some eintritt
    rw [assigned, if_pos rfl]
  let event : SchrittWahl PUnit × SchrittSpur Zelle Int := (.kontext eintritt (), ⟨[], []⟩)
  let setup : Befehl := .setzePasszahl 0 2
  have step (v : Zustand) (normal : (hw.angebot 0).crash = false)
      (ready : KannSchreiten hw 0 eintritt v)
      (head : E.system.kopf v eintritt = some setup) (priv : setup.klasse = .lokal ∨ setup.klasse = .ruf) :
      Lauffolge E hw 0 (some v) event (some (setup.nach eintritt v)) := by
    have localInstruction : setup.Privat := priv.elim Or.inl (Or.inr ∘ Or.inl)
    have executed := setup.vollzug E.einrichtung 0 eintritt v localInstruction
    rw [setup.maschinennach_lokal_ruf priv] at executed
    exact .schritt (.kontext normal ready
      ⟨setup, head, (setup.impl_privat localInstruction eintritt v () [_] (setup.nach eintritt v)).2 ⟨rfl, rfl⟩⟩
      executed)
  have beforeHead : E.system.kopf before eintritt = some setup := by
    change (programm u.baum).code[2]? = some (.setzePasszahl 0 2)
    simp only [u, loop, expr, programm, unitBody, decl, functionCode, measurePrologue, stmt,
      Fragment.mitScope_code, Fragment.anhaengen, Fragment.einzel, Fragment.leer,
      bracedBlock, block, List.append_assoc, List.singleton_append, List.cons_append,
      List.nil_append, List.length_singleton, List.length_cons, List.length_nil,
      List.getElem?_cons_zero, List.getElem?_cons_succ,
      Nat.zero_add, Nat.add_zero, Nat.reduceAdd]
  have first := step before rfl ⟨0, rfl, dispatch, rfl⟩ beforeHead (Or.inl rfl)
  obtain ⟨zeit, atZero, spurZero, atOne⟩ := Sicherheit.schritt_erfuellbar first
  let ρ : Lauf E := ⟨s, hw, zeit⟩
  have setupTick : KostenEigentakt ρ 0 eintritt before (setup.nach eintritt before) setup :=
    ⟨atZero, atOne, ⟨⟨[], []⟩, spurZero⟩, beforeHead⟩
  obtain ⟨saved, base, cond, cleanup, body, passes, tailP, counts, counts',
    hb, budgetVor, instruction, outcome⟩ :=
    obligation .x86_64 u eintritt before (setup.nach eintritt before) setup 0 ρ setupTick rfl
  have noBudget : zustandRestbudget u.baum eintritt before = none := rfl
  rw [noBudget] at budgetVor
  cases budgetVor

end Gabbro.Core.Beobachtung
