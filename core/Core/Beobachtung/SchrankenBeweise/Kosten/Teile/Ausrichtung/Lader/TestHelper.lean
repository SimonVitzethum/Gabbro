module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Lader.LaderPcUebertrag

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

private theorem auswerten_erhaelt {b : Befehl} (r : Rahmen) (live : Nat → Bool)
    (nrufe : ∀ name args bind, b ≠ .rufe name args bind)
    (nstarte : ∀ name, b ≠ .starte name)
    (nzurueck : ∀ src target, b ≠ .zurueck src target)
    (nrueckvoid : b ≠ .rueckVoid) :
    (b.auswerten r live).funktion = r.funktion ∧
      (b.auswerten r live).fortsetzungen = r.fortsetzungen := by
  cases b <;> simp only [Befehl.auswerten, Rahmen.halt, Rahmen.installSchema,
    Rahmen.schreibe, Rahmen.setzeMass, Rahmen.pass, Zugriffsform.uebertrag,
    Fadenform.uebertrag, Rahmen.bindeGelesen, Rahmen.weiter, Rahmen.bindeRegion, Id.run, pure,
    Pure.pure, Monad.toApplicative]
  case rufe name args bind => exact False.elim (nrufe name args bind rfl)
  case starte name => exact False.elim (nstarte name rfl)
  case zurueck src target => exact False.elim (nzurueck src target rfl)
  case rueckVoid => exact False.elim (nrueckvoid rfl)
  all_goals
    repeat' split
    all_goals first
      | exact ⟨rfl, rfl⟩
      | exact ⟨trivial, trivial⟩

end Gabbro.Core.Beobachtung
