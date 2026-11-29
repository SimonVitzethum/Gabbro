module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Vorwaerts.SprungBeweis
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Vorwaerts.ProfilQuellen
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.RueckkantenBeweis

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- The static row supply required at a forward edge: the row at reached
    target of any forward command keeps at least one tick less than the source
    row, on the same owner and the same counter map. -/
def VorSupply (u : Ast.Unit) (depth : Nat) (counts : Nat → Option Nat) : Prop :=
  ∀ (r : Rahmen) (b : Befehl) (live : Nat → Bool),
    (programm u).code[r.pc]? = some b →
    kostenTaktart b = .vorwaertskante →
    ∀ name current, kostenRestAmOrt u depth r.pc name counts = some current →
    ∀ after, kostenRestAmOrt u depth (b.auswerten r live).pc name counts = some after →
      after + 1 ≤ current

/-- A forward-edge command transfers value-independently: the memory value
    never influences which target it reaches. -/
theorem vorwaerts_uebertrag (b : Befehl) (art : kostenTaktart b = .vorwaertskante)
    (r : Rahmen) (live : Nat → Bool) (value : Int) :
    b.uebertrag r live value = b.auswerten r live := by
  cases b <;> simp only [Befehl.uebertrag] at *
  all_goals first
    | rfl
    | simp only [kostenTaktart] at art; cases art


end Gabbro.Core.Beobachtung
