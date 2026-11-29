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
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.Mass.RahmenInvariantEltern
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

private theorem starte_globale (frame : Rahmen) (name : Identifier) (live : Nat → Bool) :
    ((Befehl.starte name).auswerten frame live).globale = frame.globale := by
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
      cases global with
      | false => simp only [Befehl.auswerten, verlaengertGlobale, Bool.false_eq_true, if_false]
      | true =>
          simp only [verlaengertGlobale] at h
          cases h
  | definiereRecord name labels types =>
      simp only [verlaengertGlobale] at h
      cases h
  | definiereVariante name labels cases =>
      simp only [verlaengertGlobale] at h
      cases h
  | definiereTraeger count labels layout exported =>
      simp only [verlaengertGlobale] at h
      cases h
  | definiereEffektgruppe effects =>
      simp only [verlaengertGlobale] at h
      cases h
  | zugriff z => exact zugriff_uebertrag_globale z r 0
  | faden z => exact faden_uebertrag_globale z r 0
  | rufe name args bind => exact ruf_globale r name args bind
  | starte name => exact starte_globale r name live
  | _ =>
      have pureRahmen (frame : Rahmen) : (pure frame : Id Rahmen) = frame := rfl
      simp only [Befehl.auswerten, Id.run, pureRahmen, Rahmen.schreibe, Rahmen.weiter,
        Rahmen.bindeGelesen, Rahmen.halt, Rahmen.pass, Rahmen.rueckkehr, Rahmen.setzeMass,
        Rahmen.bindeRegion]
      repeat' first | rfl | split

/-- Exact length change of a command. -/
theorem globale_auswerten_laenge (b : Befehl) (r : Rahmen) (live : Nat → Bool) :
    (b.auswerten r live).globale.length =
      r.globale.length + (if verlaengertGlobale b = true then 1 else 0) := by
  by_cases h : verlaengertGlobale b = true
  · rw [if_pos h, verlaengertGlobale_auswerten_laenge b r live h]
  · rw [if_neg h, Nat.add_zero]
    have hf : verlaengertGlobale b = false := by
      cases hverl : verlaengertGlobale b <;> simp_all
    rw [globale_auswerten_identisch b r live hf]

/-- The frame transfer never shortens the global store. -/
theorem globale_uebertrag_nicht_kleiner (b : Befehl) (r : Rahmen) (live : Nat → Bool) (v : Int) :
    r.globale.length ≤ (b.uebertrag r live v).globale.length := by
  cases b with
  | zugriff z =>
      simp only [Befehl.uebertrag, zugriff_uebertrag_globale]
      exact le_rfl
  | faden z =>
      simp only [Befehl.uebertrag, faden_uebertrag_globale]
      exact le_rfl
  | _ =>
      all_goals
        simp only [Befehl.uebertrag, globale_auswerten_laenge]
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
  exact funktionenPassen_mitFunktionen gut rfl (by simp only [Rahmen.halt]; exact le_rfl)

theorem funktionenPassen_weiter (r : Rahmen) (gut : FunktionenPassen r) :
    FunktionenPassen r.weiter := by
  exact funktionenPassen_mitFunktionen gut rfl (by simp only [Rahmen.weiter]; exact le_rfl)

theorem funktionenPassen_kind (r : Rahmen) (gut : FunktionenPassen r) (pc : Nat) :
    FunktionenPassen (r.kindRahmen pc) := by
  exact funktionenPassen_mitFunktionen gut rfl (by simp only [Rahmen.kindRahmen]; exact le_rfl)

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
      simp only [Befehl.uebertrag, Befehl.auswerten, Id.run] at mem ⊢
      cases mem with
      | head => exact hg
      | tail _ mem => exact gut f mem
  | zugriff z =>
      simp only [Befehl.uebertrag]
      exact funktionenPassen_mitFunktionen gut (layoutZugriff_funktionen z r v) (by
        rw [zugriff_uebertrag_globale])
  | faden z =>
      simp only [Befehl.uebertrag]
      exact funktionenPassen_mitFunktionen gut (layoutFaden_funktionen z r v) (by
        rw [faden_uebertrag_globale])
  | rufe name args bind =>
      simp only [Befehl.uebertrag, Befehl.auswerten, Id.run]
      exact funktionenPassen_mitFunktionen gut (layoutRuf_funktionen r name args bind) (by
        rw [ruf_globale])
  | starte name =>
      simp only [Befehl.uebertrag]
      exact funktionenPassen_mitFunktionen gut (layoutStarte_funktionen r name) (by
        rw [starte_globale r name live])
  | _ =>
      all_goals
        simp only [Befehl.uebertrag]
        apply funktionenPassen_mitFunktionen gut
        · apply funktionen_auswerten_identisch
          intro name ps res g skip m calls eff same
          cases same
        · rw [globale_auswerten_laenge]
          split <;> omega

/-- Run-level consequence. The install premise must be discharged from the
     elaborated code: a header may only name a constant prefix that the globals
     of the acting frame already cover. -/
theorem funktionenPassen_lauf (p : Fragment) (P : Plattform)
    (bounds : Beobachtung.Schrankendaten Nat Rahmen)
    {ρ : Lauf (p.einheit P bounds)} {h : Katalog.Umgebung}
    (run : Laeufe (p.einheit P bounds) h ρ)
    (installs : ∀ t (s : Zustand) c b, ρ.zeit.zustand t = some s →
      kopf p.code s c = some b →
      (∃ spurv, ρ.zeit.spur t = some (.kontext c (), spurv)) →
      ∀ name ps res g skip m calls eff,
        b = Befehl.definiere name ps res g skip m calls eff →
          g ≤ (s.lokal c).globale.length)
    (t : Nat) (cut : ρ.zeit.zustand t = some s) : ∀ c, FunktionenPassen (s.lokal c) := by
  refine rahmenInvariant_lauf_eltern p P bounds run
    (fun scope _ _ _ _ => funktionenPassen_start scope) ?_
    (fun r gut dst q a => funktionenPassen_verbrauche r gut dst q a)
    (fun r gut reason => funktionenPassen_halt r gut reason)
    (fun r _ gut => funktionenPassen_weiter r gut)
    (fun r pc gut => funktionenPassen_kind r gut pc) t cut
  intro t s c b atCut ok head tick v
  exact funktionenPassen_uebertrag b (s.lokal c) s.regionLive v
    (fun name ps res g skip m calls eff hb => installs t s c b atCut head tick name ps res g skip m calls eff hb)
    (ok c)

end Gabbro.Core.Ast.InternalState
