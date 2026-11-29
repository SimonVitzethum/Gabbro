module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Vorwaerts.SprungBeweis
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Sprung.SprungDynamik

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- Static supply of the whole program: a forward edge whose frame is still
    active reaches a defined row of the same owner and lower value. A command
    that halts keeps its program counter and pays through a zero budget instead. -/
def VorSupplyUnit (u : Ast.Unit) (depth : Nat) (counts : Nat → Option Nat) : Prop :=
  ∀ (r : Rahmen) (b : Befehl) (live : Nat → Bool),
    (programm u).code[r.pc]? = some b →
    kostenTaktart b = .vorwaertskante →
    (b.auswerten r live).Aktiv →
    ∀ name current, kostenRestAmOrt u depth r.pc name counts = some current →
    ∃ after, kostenRestAmOrt u depth (b.auswerten r live).pc name counts = some after ∧
      after + 1 ≤ current

theorem idPure_fortsetzungen (frame : Rahmen) :
    (pure frame : Id Rahmen).fortsetzungen = frame.fortsetzungen := by
  rfl

theorem idPure_funktion (frame : Rahmen) :
    (pure frame : Id Rahmen).funktion = frame.funktion := by
  rfl

theorem idPure_zaehler (frame : Rahmen) :
    (pure frame : Id Rahmen).zaehler = frame.zaehler := by
  rfl

/-- A forward command keeps the activation bookkeeping of its frame. -/
theorem vorBefehl_erhaeltRahmen (b : Befehl) (art : kostenTaktart b = .vorwaertskante)
    (r : Rahmen) (live : Nat → Bool) :
    (b.auswerten r live).fortsetzungen = r.fortsetzungen ∧
    (b.auswerten r live).funktion = r.funktion ∧
    (b.auswerten r live).zaehler = r.zaehler := by
  cases b <;> simp only [kostenTaktart] at art
  all_goals cases art
  case waehleVariante.intro source name labels cases branches =>
      simp only [Befehl.auswerten]
      cases h : (r.temp source).bind (wertAls (variantValueType name labels cases)) with
      | none =>
          simp only [h, Id.run, idPure_fortsetzungen, idPure_funktion, idPure_zaehler]
          exact ⟨rfl, rfl, rfl⟩
      | some value =>
          cases g : branches[(variantCase cases value).1]? with
          | none =>
              simp only [h, g, Id.run, idPure_fortsetzungen, idPure_funktion, idPure_zaehler]
              exact ⟨rfl, rfl, rfl⟩
          | some pair =>
              simp only [h, g, Id.run, idPure_fortsetzungen, idPure_funktion, idPure_zaehler]
              exact ⟨trivial, trivial, trivial⟩
  all_goals simp only [Befehl.auswerten, idPure_fortsetzungen, idPure_funktion, idPure_zaehler]
  all_goals exact ⟨trivial, trivial, trivial⟩

private theorem inactiveBudget {u : Ast.Unit} {r : Rahmen}
    (inactive : ¬ r.Aktiv) : rahmenRestbudget u r = some 0 := by
  unfold rahmenRestbudget
  rw [Rahmen.Aktiv] at inactive
  by_cases stopped : r.stopp = none
  · have returned : r.rueckgabe ≠ none := by
      intro same
      exact inactive ⟨stopped, same⟩
    cases marker : r.rueckgabe with
    | none => exact (returned marker).elim
    | some _ => simp only [stopped, marker, Option.isSome_none, Option.isSome_some,
        Bool.false_or, Bool.true_or, if_true]
  · cases marker : r.stopp with
    | none => exact (stopped marker).elim
    | some _ => simp only [marker, Option.isSome_some, Bool.true_or, if_true]

/-- The pinned forward tick follows from the static row supply. -/
theorem kostenRestVorwaertskante_of_supply
    (supply : ∀ (u : Ast.Unit) (depth : Nat) (counts : Nat → Option Nat),
      VorSupplyUnit u depth counts) :
    KostenRestVorwaertskanteAussage := by
  intro P u tab z E accepted estimate h ρ run t c s after b tick good ordered install art
  intro rest budget
  obtain ⟨spurv, seen⟩ := tick.spur
  obtain ⟨_, namedB, _, _, _, head, active, _, _⟩ := kostenKopf_imTakt tick.erster seen
  have sameB : namedB = b := Option.some.inj (head.symm.trans tick.kopf)
  subst namedB
  obtain ⟨depth, saved, rowVal, hstack, here, restEq⟩ := zustandRestbudget_ort active budget
  have transfer : ∀ value, b.uebertrag (s.lokal c) s.regionLive value =
      b.auswerten (s.lokal c) s.regionLive :=
    vorwaerts_uebertrag b art (s.lokal c) s.regionLive
  have outcome := kostenUebertrag_imTakt tick.erster tick.letzter seen tick.kopf transfer
  rcases outcome with halted | moved
  · refine ⟨0, ?_, ?_⟩
    · simpa only [zustandRestbudget] using inactiveBudget halted
    · rw [restEq]
      have positive := kostenRestAmOrt_ge_eins here
      omega
  · have afterEq : after.lokal c = b.auswerten (s.lokal c) s.regionLive := moved
    by_cases activeOut : (after.lokal c).Aktiv
    · obtain ⟨stackEq, funEq, countEq⟩ :=
        vorBefehl_erhaeltRahmen b art (s.lokal c) s.regionLive
      have outActiv : (b.auswerten (s.lokal c) s.regionLive).Aktiv := by
        rw [← afterEq]
        exact activeOut
      obtain ⟨afterVal, afterHere, drop⟩ :=
        supply u.baum depth (s.lokal c).zaehler (s.lokal c) b s.regionLive
          tick.kopf art outActiv (s.lokal c).funktion rowVal here
      have afterBudget : rahmenRestbudget u.baum (after.lokal c) = some (saved + afterVal) := by
        unfold rahmenRestbudget
        rw [Rahmen.Aktiv] at activeOut
        rcases activeOut with ⟨notStopped, notReturned⟩
        have notBoth : ((after.lokal c).stopp.isSome || (after.lokal c).rueckgabe.isSome) = false := by
          simp only [notStopped, notReturned, Option.isSome_none, Bool.false_or]
        rw [notBoth]
        simp only [Bool.false_eq_true, if_false]
        rw [afterEq]
        simp only [stackEq, funEq, countEq]
        simp only [hstack, Option.bind_eq_bind, Option.bind_some, afterHere, Option.pure_def]
      refine ⟨saved + afterVal, ?_, ?_⟩
      · exact afterBudget
      · rw [restEq]
        omega
    · refine ⟨0, ?_, ?_⟩
      · simpa only [zustandRestbudget] using inactiveBudget activeOut
      · rw [restEq]
        have positive := kostenRestAmOrt_ge_eins here
        omega

end Gabbro.Core.Beobachtung
