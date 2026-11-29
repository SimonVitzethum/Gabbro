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
  refine rahmenInvariant_lauf_eltern p P bounds run ?start ?transfer ?reply ?halt ?advance ?kind t cut
  · intro scope pc platform regions channels f mem
    simp only [Rahmen.start] at mem
    cases mem
  · intro t' s' c b atCut ok head tick v
    exact FunktionenHerkunft.transfer (ok c) b s'.regionLive v
      (by simpa only [codeEq] using head)
  · intro r gut dst q a
    exact FunktionenHerkunft.mitFunktionen gut (fhVerbraucheSchreibeFunktionen dst q r a)
  · intro r gut reason
    exact FunktionenHerkunft.halt gut reason
  · intro r gut
    exact FunktionenHerkunft.weiter gut
  · intro r pc gut
    exact FunktionenHerkunft.kind pc gut

end Gabbro.Core.Beobachtung
