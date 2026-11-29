/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Layout/GlobaleLageLauf.lean
  Subject:   Runtime global-store bookkeeping. Only the five global-extending
             commands lengthen the store; every other transfer, including calls,
             returns, entries and access forms, leaves it unchanged. Consequently
             the installed functions' declared constant prefixes stay within the
             current global store along every admitted step.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Layout.GlobaleLageBruecke
public import Core.Beobachtung.SchrankenBeweise.Kosten.KostenLauf
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog
open Gabbro.Core.Beobachtung

private theorem zugriff_uebertrag_globale (z : Zugriffsform) (r : Rahmen) (v : Int) :
    (z.uebertrag r v).globale = r.globale := by
  cases z <;> simp only [Zugriffsform.uebertrag, Rahmen.bindeGelesen, Rahmen.weiter] <;>
    repeat' first | rfl | split

private theorem faden_uebertrag_globale (z : Fadenform) (r : Rahmen) (v : Int) :
    (z.uebertrag r v).globale = r.globale := by
  cases z <;> simp only [Fadenform.uebertrag, Rahmen.bindeGelesen, Rahmen.weiter] <;>
    repeat' first | rfl | split

private theorem starte_globale (frame : Rahmen) (name : Identifier) :
    ((Befehl.starte name).auswerten frame).globale = frame.globale := by
  unfold Befehl.auswerten
  dsimp only
  have pureRahmen (r : Rahmen) : (pure r : Id Rahmen) = r := rfl
  simp only [Id.run, pureRahmen, Rahmen.halt, ruf_globale]
  repeat' first | rfl | split
  all_goals
    rw [ruf_globale]
    exact eintrittArgumente_globale _ _ _ (by assumption)

/-- A command that does not extend the global store leaves it untouched. -/
theorem globale_auswerten_identisch (b : Befehl) (r : Rahmen) (live : Nat → Bool)
    (h : verlaengertGlobale b = false) :
    (b.auswerten r live).globale = r.globale := by
  cases b with
  | bindeWert src typ global =>
      cases global <;>
        simp only [Befehl.auswerten, verlaengertGlobale, Bool.false_eq_true, reduceCtorEq] at h ⊢
      simp only [Befehl.auswerten, if_false]
  | definiereRecord .. | definiereVariante .. | definiereTraeger ..
  | definiereEffektgruppe .. =>
      simp only [verlaengertGlobale, Bool.false_eq_true] at h
  | zugriff z => exact zugriff_uebertrag_globale z r 0
  | faden z => exact faden_uebertrag_globale z r 0
  | rufe name args bind => exact ruf_globale r name args bind
  | starte name => exact starte_globale r name
  | _ =>
      have pureRahmen (frame : Rahmen) : (pure frame : Id Rahmen) = frame := rfl
      simp only [Befehl.auswerten, Id.run, pureRahmen, Rahmen.schreibe, Rahmen.weiter,
        Rahmen.bindeGelesen, Rahmen.halt, Rahmen.pass, Rahmen.rueckkehr, Rahmen.setzeMass,
        Rahmen.bindeRegion]

/-- Exact length change of a command. -/
theorem globale_auswerten_laenge (b : Befehl) (r : Rahmen) (live : Nat → Bool) :
    (b.auswerten r live).globale.length =
      r.globale.length + (if verlaengertGlobale b = true then 1 else 0) := by
  by_cases h : verlaengertGlobale b = true
  · rw [if_pos h, verlaengertGlobale_auswerten_laenge b r live h]
  · rw [if_neg h, Nat.add_zero]
    cases b with
    | bindeWert src typ global =>
        cases global <;> simp only [verlaengertGlobale, Bool.false_eq_true, reduceCtorEq] at h
        simp only [Befehl.auswerten, if_false]
    | definiereRecord .. | definiereVariante .. | definiereTraeger ..
    | definiereEffektgruppe .. =>
        simp only [verlaengertGlobale, reduceCtorEq] at h
    | zugriff z => rw [zugriff_uebertrag_globale]
    | faden z => rw [faden_uebertrag_globale]
    | rufe name args bind => rw [ruf_globale]
    | starte name => rw [starte_globale]
    | _ =>
        have pureRahmen (frame : Rahmen) : (pure frame : Id Rahmen) = frame := rfl
        simp only [Befehl.auswerten, Id.run, pureRahmen, Rahmen.schreibe, Rahmen.weiter,
          Rahmen.bindeGelesen, Rahmen.halt, Rahmen.pass, Rahmen.rueckkehr, Rahmen.setzeMass,
          Rahmen.bindeRegion]

/-- The frame transfer never shortens the global store. -/
theorem globale_uebertrag_nicht_kleiner (b : Befehl) (r : Rahmen) (live : Nat → Bool) (v : Int) :
    r.globale.length ≤ (b.uebertrag r live v).globale.length := by
  cases b with
  | zugriff z => rw [zugriff_uebertrag_globale]
  | faden z => rw [faden_uebertrag_globale]
  | _ =>
      rw [Befehl.uebertrag]
      rw [globale_auswerten_laenge]
      split <;> omega

/-- The installed-function bound is a frame invariant: every installed function's
     constant prefix fits into the current global store. -/
def FunktionenPassen (r : Rahmen) : Prop :=
  ∀ f ∈ r.funktionen, f.konstanten ≤ r.globale.length

theorem funktionenPassen_start (scope : Scope) : FunktionenPassen (Rahmen.start scope) := by
  intro f mem
  simp only [Rahmen.start] at mem
  cases mem

private theorem funktionenPassen_mitFunktionen {r r' : Rahmen}
    (gut : FunktionenPassen r) (eq : r'.funktionen = r.funktionen)
    (glob : r.globale.length ≤ r'.globale.length) : FunktionenPassen r' := by
  intro f mem
  rw [eq] at mem
  exact (gut f mem).trans glob

theorem funktionenPassen_halt (r : Rahmen) (gut : FunktionenPassen r) (reason) :
    FunktionenPassen (r.halt reason) := by
  exact funktionenPassen_mitFunktionen gut rfl (by simp only [Rahmen.halt])

theorem funktionenPassen_weiter (r : Rahmen) (gut : FunktionenPassen r) :
    FunktionenPassen r.weiter := by
  exact funktionenPassen_mitFunktionen gut rfl (by simp only [Rahmen.weiter])

theorem funktionenPassen_kind (r : Rahmen) (gut : FunktionenPassen r) (pc : Nat) :
    FunktionenPassen (r.kindRahmen pc) := by
  exact funktionenPassen_mitFunktionen gut rfl (by simp only [Rahmen.kindRahmen])

theorem funktionenPassen_verbrauche (r : Rahmen) (gut : FunktionenPassen r)
    (dst q a) : FunktionenPassen (verbraucheSchreibe dst q r a) := by
  unfold verbraucheSchreibe
  split <;> exact funktionenPassen_mitFunktionen gut rfl (by rfl)

/-- A step preserves the bound provided a newly installed header names a constant
     prefix that already fits the acting frame's globals. -/
theorem funktionenPassen_uebertrag (b : Befehl) (r : Rahmen) (live : Nat → Bool) (v : Int)
    (installs : ∀ name ps res g skip m calls eff,
      b = Befehl.definiere name ps res g skip m calls eff → g ≤ r.globale.length)
    (gut : FunktionenPassen r) : FunktionenPassen (b.uebertrag r live v) := by
  cases b with
  | definiere name ps res g skip m calls eff =>
      have hg : g ≤ r.globale.length := installs name ps res g skip m calls eff rfl
      intro f mem
      simp only [Befehl.uebertrag, Befehl.auswerten, Id.run] at mem
      cases mem with
      | head =>
          simpa only using hg
      | tail _ mem =>
          have grow : r.globale.length ≤ (b.auswerten r live).globale.length := by
            rw [globale_auswerten_laenge]
            split <;> omega
          have eqf : (b.auswerten r live).funktionen = r.funktionen := by
            simp only [Befehl.auswerten, Id.run]
          exact funktionenPassen_mitFunktionen gut eqf grow f mem
  | _ =>
      have eqf : (b.uebertrag r live v).funktionen = r.funktionen := by
        cases b <;> simp only [Befehl.uebertrag, Befehl.auswerten, Id.run]
        · exact layoutZugriff_funktionen z r v
        · exact layoutFaden_funktionen z r v
        · exact layoutRuf_funktionen r name args bind
        · exact layoutStarte_funktionen r name
        · simp only [Rahmen.halt, Rahmen.weiter, Rahmen.bindeGelesen, Rahmen.schreibe,
            Rahmen.pass, Rahmen.rueckkehr, Rahmen.setzeMass, Rahmen.bindeRegion]
          repeat' first | rfl | split
      exact funktionenPassen_mitFunktionen gut eqf (globale_uebertrag_nicht_kleiner b r live v)

end Gabbro.Core.Ast.InternalState
