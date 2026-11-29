module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.MassRest
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Funktionsort
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Eintritt.MassEinrichtung

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

private theorem funktionRestProfil_hatKosten {table : KostenTabelle} {pc : Nat}
    {scope : Scope} {result : Option (Ty .value)} {measure : Option (Measure scope)}
    {body : BracedBlock result scope} {functionRows : List (Option KostenRestZeile)}
    (profile : funktionRestProfil (some table) pc measure body = some functionRows) :
    ∃ cost, schaetzeBracedBlock
      (fun callee site => (table.lookup callee).map (site + ·)) body = some cost := by
  simp only [funktionRestProfil] at profile
  obtain ⟨cost, hcost, _⟩ := Option.bind_eq_some_iff.mp profile
  exact ⟨cost, hcost⟩

private theorem zeilenWert_abfall {row next : KostenRestZeile}
    (fest : next.fest + 1 ≤ row.fest) (paesse : row.paesse = next.paesse)
    (counts : Nat → Option Nat) : next.wert counts + 1 ≤ row.wert counts := by
  simp only [KostenRestZeile.wert, paesse]
  omega

/-- The last prologue row of a defined measured function pays for the first
    body row at the same depth, with its pass list unchanged. -/
theorem funktionRestProfil_abfallWert {table : KostenTabelle} {pc : Nat}
    {scope : Scope} {result : Option (Ty .value)} {measure : Option (Measure scope)}
    {body : BracedBlock result scope} {functionRows : List (Option KostenRestZeile)}
    (profile : funktionRestProfil (some table) pc measure body = some functionRows)
    {m : Measure scope} (measured : measure = some m) (counts : Nat → Option Nat) :
    let prolog := (measurePrologue (some m)).code.length
    ∃ row next,
      functionRows[prolog - 1]? = some (some row) ∧
      functionRows[prolog]? = some (some next) ∧
      next.wert counts + 1 ≤ row.wert counts := by
  subst measure
  obtain ⟨bodyCost, estimate⟩ := funktionRestProfil_hatKosten profile
  obtain ⟨row, next, last, first, drop, paesse⟩ :=
    funktionRestProfil_prologAbfall profile table rfl rfl estimate
  exact ⟨row, next, last, first, zeilenWert_abfall drop paesse counts⟩

end Gabbro.Core.Beobachtung
