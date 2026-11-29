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
      skip f.misstAbstieg f.ruft f.effects) ∧ f.adresse = d + 1

private theorem Zugriffsform.funktionen_uebertrag (z : Zugriffsform) (r : Rahmen) (v : Int) :
    (z.uebertrag r v).funktionen = r.funktionen := by
  cases z <;> simp only [Zugriffsform.uebertrag, Rahmen.bindeGelesen, Rahmen.weiter] <;>
    repeat' first | rfl | split

private theorem Fadenform.funktionen_uebertrag (z : Fadenform) (r : Rahmen) (v : Int) :
    (z.uebertrag r v).funktionen = r.funktionen := by
  cases z <;> simp only [Fadenform.uebertrag, Rahmen.bindeGelesen, Rahmen.weiter] <;>
    repeat' first | rfl | split

private theorem FunktionenHerkunft.mitFunktionen {u : Ast.Unit} {r r' : Rahmen}
    (herkunft : FunktionenHerkunft u r) (eq : r'.funktionen = r.funktionen) :
    FunktionenHerkunft u r' := by
  intro f mem
  rw [eq] at mem
  exact herkunft f mem

private theorem FunktionenHerkunft.definiere {u : Ast.Unit} {r : Rahmen}
    (herkunft : FunktionenHerkunft u r) {pc : Nat} {b : Befehl}
    (head : (programm u).code[pc]? = some b)
    {name ps res globals skip m calls eff}
    (bEq : b = Befehl.definiere name ps res globals skip m calls eff) :
    FunktionenHerkunft u (b.auswerten r (fun _ => false)) := by
  intro f mem
  simp only [Befehl.auswerten, bEq, Id.run] at mem
  cases mem with
  | head =>
      exact ⟨pc, skip, by simpa only [bEq] using head, rfl⟩
  | tail _ mem =>
      exact herkunft f mem

private theorem Rahmen.eintrittArgumente_funktionen {r : Rahmen} {types : List (Ty .value)}
    {entry : Rahmen} (prepared : r.eintrittArgumente types = some entry) :
    entry.funktionen = r.funktionen := by
  unfold Rahmen.eintrittArgumente at prepared
  by_cases empty : types = []
  · simp only [empty, if_true] at prepared
    cases prepared
    rfl
  · simp only [empty, if_false] at prepared
    by_cases fits : types.all (fun ty => ty == Ty.ownedRegion) &&
        types.length ≤ r.arrivalRegions.length
    · simp only [fits, if_true] at prepared
      cases prepared
      rfl
    · simp only [fits, if_false] at prepared
      cases prepared

private theorem Rahmen.ruf_funktionen (r : Rahmen) (name : Identifier)
    (args : List (Ty .value)) (bind : Option (Ty .value)) :
    (r.ruf name args bind).funktionen = r.funktionen := by
  unfold Rahmen.ruf
  cases bind <;> simp only [Id.run]
  all_goals
    have pureRahmen (frame : Rahmen) : (pure frame : Id Rahmen) = frame := rfl
    simp only [pureRahmen]
    repeat' first | rfl | split

private theorem FunktionenHerkunft.transfer {u : Ast.Unit} {r : Rahmen}
    (herkunft : FunktionenHerkunft u r) (b : Befehl) (live : Nat → Bool) (v : Int)
    (head : (programm u).code[r.pc]? = some b) :
    FunktionenHerkunft u (b.uebertrag r live v) := by
  cases b with
  | definiere name ps res globals skip m calls eff =>
      exact herkunft.definiere head rfl
  | zugriff z =>
      exact herkunft.mitFunktionen (by
        simp only [Befehl.uebertrag, Zugriffsform.funktionen_uebertrag])
  | faden z =>
      exact herkunft.mitFunktionen (by
        simp only [Befehl.uebertrag, Fadenform.funktionen_uebertrag])
  | rufe name args bind =>
      exact herkunft.mitFunktionen (by
        simp only [Befehl.uebertrag, Befehl.auswerten, Rahmen.ruf_funktionen])
  | starte name =>
      apply herkunft.mitFunktionen
      simp only [Befehl.uebertrag, Befehl.auswerten, Id.run]
      have pureRahmen (frame : Rahmen) : (pure frame : Id Rahmen) = frame := rfl
      simp only [pureRahmen]
      repeat' first | rfl | split
      all_goals
        first
        | rfl
        | (rw [Rahmen.ruf_funktionen];
           exact Rahmen.eintrittArgumente_funktionen (by assumption))
  | _ =>
      apply herkunft.mitFunktionen
      simp only [Befehl.uebertrag, Befehl.auswerten, Id.run, Rahmen.schreibe,
        Rahmen.weiter, Rahmen.bindeGelesen, Rahmen.halt, Rahmen.pass, Rahmen.rueckkehr,
        Rahmen.setzeMass, Rahmen.bindeRegion]
      repeat' first | rfl | split

private theorem FunktionenHerkunft.halt {u : Ast.Unit} {r : Rahmen}
    (herkunft : FunktionenHerkunft u r) (reason : Abschluss) :
    FunktionenHerkunft u (r.halt reason) :=
  herkunft.mitFunktionen (by rfl)

private theorem FunktionenHerkunft.weiter {u : Ast.Unit} {r : Rahmen}
    (herkunft : FunktionenHerkunft u r) : FunktionenHerkunft u r.weiter :=
  herkunft.mitFunktionen (by rfl)

private theorem FunktionenHerkunft.kind {u : Ast.Unit} {r : Rahmen} (pc : Nat)
    (herkunft : FunktionenHerkunft u r) : FunktionenHerkunft u (r.kindRahmen pc) :=
  herkunft.mitFunktionen (by rfl)

private theorem funktionenHerkunft_start (u : Ast.Unit) (scope : Scope) (pc : Nat)
    (platform : Plattform) (regions : List Strecke) :
    FunktionenHerkunft u ({ Rahmen.start scope with pc := pc, platform := platform,
      arrivalRegions := regions } : Rahmen) := by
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
