/-
  File:      core/Core/Beobachtung/SchrankenBeweise/Kosten/Teile/Ausrichtung/RestbudgetBeweise/Mass/FunktionenHerkunftLauf.lean
  Subject:   Run-level provenance of the installed function list: every function
             installed in a reached frame comes from a definition header of the
             executing program.
-/
module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.Mass.FunktionenHerkunft
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.Mass.RahmenInvariantEltern

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

private theorem fhMitFunktionen {u : Ast.Unit} {r r' : Rahmen}
    (herkunft : FunktionenHerkunft u r) (eq : r'.funktionen = r.funktionen) :
    FunktionenHerkunft u r' := by
  intro f mem
  rw [eq] at mem
  exact herkunft f mem

private theorem fhZugriffFunktionen (z : Zugriffsform) (r : Rahmen) (v : Int) :
    (z.uebertrag r v).funktionen = r.funktionen := by
  cases z <;> simp only [Zugriffsform.uebertrag, Rahmen.bindeGelesen, Rahmen.weiter] <;>
    repeat' first | rfl | split

private theorem fhFadenFunktionen (z : Fadenform) (r : Rahmen) (v : Int) :
    (z.uebertrag r v).funktionen = r.funktionen := by
  cases z <;> simp only [Fadenform.uebertrag, Rahmen.bindeGelesen, Rahmen.weiter] <;>
    repeat' first | rfl | split

private theorem fhEintrittArgumenteFunktionen {r : Rahmen} {types : List (Ty .value)}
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

private theorem fhRufFunktionen (r : Rahmen) (name : Identifier)
    (args : List (Ty .value)) (bind : Option (Ty .value)) :
    (r.ruf name args bind).funktionen = r.funktionen := by
  unfold Rahmen.ruf
  cases bind <;> simp only [Id.run]
  all_goals
    have pureRahmen (frame : Rahmen) : (pure frame : Id Rahmen) = frame := rfl
    simp only [pureRahmen]
    repeat' first | rfl | split

private theorem fhDefiniere {u : Ast.Unit} {r : Rahmen}
    (herkunft : FunktionenHerkunft u r) {b : Befehl}
    (head : (programm u).code[r.pc]? = some b)
    {name ps res globals skip m calls eff}
    (bEq : b = Befehl.definiere name ps res globals skip m calls eff) :
    FunktionenHerkunft u (b.auswerten r (fun _ => false)) := by
  intro f mem
  simp only [Befehl.auswerten, bEq, Id.run] at mem
  cases mem with
  | head =>
      exact ⟨r.pc, skip, by simpa only [bEq] using head, rfl⟩
  | tail _ mem =>
      exact herkunft f mem

private theorem fhTransfer {u : Ast.Unit} {r : Rahmen}
    (herkunft : FunktionenHerkunft u r) (b : Befehl) (live : Nat → Bool) (v : Int)
    (head : (programm u).code[r.pc]? = some b) :
    FunktionenHerkunft u (b.uebertrag r live v) := by
  cases b with
  | definiere name ps res globals skip m calls eff =>
      exact fhDefiniere herkunft head rfl
  | zugriff z =>
      exact fhMitFunktionen herkunft (by
        simp only [Befehl.uebertrag, fhZugriffFunktionen])
  | faden z =>
      exact fhMitFunktionen herkunft (by
        simp only [Befehl.uebertrag, fhFadenFunktionen])
  | rufe name args bind =>
      exact fhMitFunktionen herkunft (by
        simp only [Befehl.uebertrag, Befehl.auswerten, fhRufFunktionen])
  | starte name =>
      apply fhMitFunktionen herkunft
      simp only [Befehl.uebertrag, Befehl.auswerten, Id.run]
      have pureRahmen (frame : Rahmen) : (pure frame : Id Rahmen) = frame := rfl
      simp only [pureRahmen]
      repeat' first | rfl | split
      all_goals
        first
        | rfl
        | (rw [fhRufFunktionen];
           exact fhEintrittArgumenteFunktionen (by assumption))
  | _ =>
      apply fhMitFunktionen herkunft
      simp only [Befehl.uebertrag, Befehl.auswerten, Id.run, Rahmen.schreibe,
        Rahmen.weiter, Rahmen.bindeGelesen, Rahmen.halt, Rahmen.pass, Rahmen.rueckkehr,
        Rahmen.setzeMass, Rahmen.bindeRegion]
      repeat' first | rfl | split

private theorem fhHalt {u : Ast.Unit} {r : Rahmen}
    (herkunft : FunktionenHerkunft u r) (reason : Abschluss) :
    FunktionenHerkunft u (r.halt reason) :=
  fhMitFunktionen herkunft (by rfl)

private theorem fhWeiter {u : Ast.Unit} {r : Rahmen}
    (herkunft : FunktionenHerkunft u r) : FunktionenHerkunft u r.weiter :=
  fhMitFunktionen herkunft (by rfl)

private theorem fhKind {u : Ast.Unit} {r : Rahmen} (pc : Nat)
    (herkunft : FunktionenHerkunft u r) : FunktionenHerkunft u (r.kindRahmen pc) :=
  fhMitFunktionen herkunft (by rfl)

private theorem fhVerbraucheSchreibeFunktionen (dst : Nat) (q : Frage) (r : Rahmen) (a : Antwort) :
    (verbraucheSchreibe dst q r a).funktionen = r.funktionen := by
  cases h : Antwort.uebersetzt q a with
  | none => simp only [verbraucheSchreibe, h, Rahmen.halt]
  | some v => simp only [verbraucheSchreibe, h, Rahmen.schreibe]

/-- Every function installed in any frame of an admitted run comes from a
    definition header of the executing program. -/
theorem funktionenHerkunft_lauf (p : Fragment) (P : Plattform)
    (bounds : Beobachtung.Schrankendaten Nat Rahmen)
    {ρ : Lauf (p.einheit P bounds)} {h : Katalog.Umgebung}
    (run : Laeufe (p.einheit P bounds) h ρ)
    (u : Ast.Unit) (codeEq : p.code = (programm u).code)
    (t : Nat) (cut : ρ.zeit.zustand t = some s) : ∀ c, FunktionenHerkunft u (s.lokal c) := by
  refine rahmenInvariant_lauf_eltern p P bounds run ?start ?transfer ?reply ?halt ?springe ?kind t cut
  · intro scope pc platform regions channels f mem
    simp only [Rahmen.start] at mem
    cases mem
  · intro t' s' c b atCut ok head tick v
    have headPos := kopf_position head
    rw [codeEq] at headPos
    exact fhTransfer (ok c) b s'.regionLive v headPos
  · intro r gut dst q a
    exact fhMitFunktionen gut (fhVerbraucheSchreibeFunktionen dst q r a)
  · intro r gut reason
    exact fhHalt gut reason
  · intro r pc gut
    exact fhWeiter gut
  · intro r pc gut
    exact fhKind pc gut

end Gabbro.Core.Beobachtung
