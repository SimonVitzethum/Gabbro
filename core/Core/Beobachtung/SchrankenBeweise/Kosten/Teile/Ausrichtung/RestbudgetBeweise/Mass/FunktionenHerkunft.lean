/-
  File:      core/Core/Beobachtung/SchrankenBeweise/Kosten/Teile/Ausrichtung/RestbudgetBeweise/Mass/FunktionenHerkunft.lean
  Subject:   Provenance of the function list installed by definition headers,
             and its preservation along admitted runs.
-/
module

public import Core.Beobachtung.SchrankenBeweise.Kosten.KostenLauf

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- Every function installed in a frame came from a definition header of the
    installed program at the address one before its entry. -/
def FunktionenHerkunft (u : Ast.Unit) (r : Rahmen) : Prop :=
  ∀ f ∈ r.funktionen, ∃ d skip,
    (programm u).code[d]? = some (Befehl.definiere f.name f.parameter f.result f.konstanten
      skip f.misstAbstieg f.ruft f.effekte) ∧ f.adresse = d + 1

private theorem Zugriffsform.funktionen_uebertrag (z : Zugriffsform) (r : Rahmen) (v : Int) :
    (z.uebertrag r v).funktionen = r.funktionen := by
  cases z <;> simp only [Zugriffsform.uebertrag, Rahmen.bindeGelesen, Rahmen.weiter] <;>
    split <;> rfl

private theorem Fadenform.funktionen_uebertrag (z : Fadenform) (r : Rahmen) (v : Int) :
    (z.uebertrag r v).funktionen = r.funktionen := by
  cases z <;> simp only [Fadenform.uebertrag, Rahmen.bindeGelesen, Rahmen.weiter] <;>
    split <;> rfl

private theorem Befehl.funktionen_auswerten (b : Befehl) (r : Rahmen) (live : Nat → Bool) :
    (b.auswerten r live).funktionen =
      match b with
      | .definiere name ps res globals _ m calls eff =>
          { name := name, adresse := r.pc + 1, parameter := ps, result := res,
            konstanten := globals, misstAbstieg := m, ruft := calls, effects := eff } :: r.funktionen
      | .zugriff z => (z.uebertrag r 0).funktionen
      | .faden z => (z.uebertrag r 0).funktionen
      | _ => r.funktionen := by
  cases b <;> simp only [Befehl.auswerten, Befehl.uebertrag, Zugriffsform.uebertrag,
    Fadenform.uebertrag, Rahmen.schreibe, Rahmen.weiter]

private theorem FunktionenHerkunft.auswerten {u : Ast.Unit} {r : Rahmen}
    (herkunft : FunktionenHerkunft u r) (b : Befehl) (live : Nat → Bool)
    (head : (programm u).code[r.pc]? = some b) :
    FunktionenHerkunft u (b.auswerten r live) := by
  intro f mem
  rw [Befehl.funktionen_auswerten] at mem
  cases b with
  | definiere name ps res globals skip m calls eff =>
      simp only at mem
      rcases mem with headEq | tail
      · subst f
        refine ⟨r.pc, skip, ?_, rfl⟩
        simpa only using head
      · exact herkunft f tail
  | zugriff z =>
      rw [Zugriffsform.funktionen_uebertrag] at mem
      exact herkunft f mem
  | faden z =>
      rw [Fadenform.funktionen_uebertrag] at mem
      exact herkunft f mem
  | _ => exact herkunft f mem

private theorem FunktionenHerkunft.transfer {u : Ast.Unit} {r : Rahmen}
    (herkunft : FunktionenHerkunft u r) (b : Befehl) (live : Nat → Bool) (v : Int)
    (head : (programm u).code[r.pc]? = some b) :
    FunktionenHerkunft u (b.uebertrag r live v) := by
  cases b with
  | zugriff z =>
      rw [Befehl.uebertrag, Zugriffsform.funktionen_uebertrag]
      exact herkunft
  | faden z =>
      rw [Befehl.uebertrag, Fadenform.funktionen_uebertrag]
      exact herkunft
  | _ =>
      simp only [Befehl.uebertrag]
      exact herkunft.auswerten b live head

private theorem FunktionenHerkunft.halt {u : Ast.Unit} {r : Rahmen}
    (herkunft : FunktionenHerkunft u r) (reason : Abschluss) :
    FunktionenHerkunft u (r.halt reason) := by
  simpa only [Rahmen.halt] using herkunft

private theorem FunktionenHerkunft.weiter {u : Ast.Unit} {r : Rahmen}
    (herkunft : FunktionenHerkunft u r) : FunktionenHerkunft u r.weiter := by
  simpa only [Rahmen.weiter] using herkunft

private theorem FunktionenHerkunft.kind {u : Ast.Unit} {r : Rahmen} (pc : Nat)
    (herkunft : FunktionenHerkunft u r) : FunktionenHerkunft u (r.kindRahmen pc) := by
  simpa only [Rahmen.kindRahmen] using herkunft

private theorem funktionenHerkunft_start (u : Ast.Unit) (scope : Scope) (pc : Nat)
    (platform : Plattform) (regions : List Strecke) :
    FunktionenHerkunft u { Rahmen.start scope with pc := pc, platform := platform,
      arrivalRegions := regions } := by
  intro f mem
  simp only [Rahmen.start] at mem
  cases mem

/-- Every function installed at any cut of an admitted run traces back to a
    definition header of the program. -/
theorem funktionenHerkunft_lauf (P : Plattform) (u : UnitMitSchranken) {h : Umgebung}
    {ρ : Lauf (einheitMitSchranken P u)} (run : Laeufe (einheitMitSchranken P u) h ρ)
    (t : Nat) {c : Kontext} {s : Zustand} (cut : ρ.zeit.zustand t = some s) :
    FunktionenHerkunft u.baum (s.lokal c) := by
  let p := fragment .unit u.baum
  have codeEq : p.code = (programm u.baum).code := rfl
  refine rahmenInvariant_lauf p P (schrankenAusDeklaration u.deklaration) (ρ := ρ)
    (h := h) run ?_ ?_ ?_ ?_ ?_ ?_ t cut c
  · intro scope pc platform regions
    exact funktionenHerkunft_start u.baum scope pc platform regions
  · intro tick sAct cAct b before ok atCut tickSpur v
    have head := kopf_position atCut
    rw [codeEq] at head
    exact (ok cAct).transfer b sAct.regionLive v head
  · intro r ok dst q a
    unfold verbraucheSchreibe
    split <;> exact ok
  · intro r ok reason
    exact ok.halt reason
  · intro r ok
    exact ok.weiter
  · intro r pc
    exact funktionenHerkunft.kind pc

end Gabbro.Core.Beobachtung
