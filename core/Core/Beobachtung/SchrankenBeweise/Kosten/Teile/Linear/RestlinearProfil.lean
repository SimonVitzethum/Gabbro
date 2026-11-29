module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Restbudget
public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Linear.RestlinearRahmen

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- The entry of a straight-line reservation at an index is the tail shifted
    by the remaining distance. -/
theorem kostenRestZeile_vor_an (tail : KostenRestZeile) {n i : Nat} (hi : i < n) :
    (tail.vor n)[i]? = some (tail.zahle (n - i)) := by
  unfold KostenRestZeile.vor
  rw [List.getElem?_map, List.getElem?_range hi]
  rfl

/-- A row of a straight-line reservation adds the remaining distance to the
    tail's value and keeps the tail's loop terms. -/
theorem kostenRestZeile_vor_wert (tail : KostenRestZeile) (n i : Nat)
    (counts : Nat → Option Nat) (hi : i < n) :
    (tail.zahle (n - i)).wert counts = (n - i) + tail.wert counts := by
  simp only [KostenRestZeile.zahle, KostenRestZeile.wert]
  omega

/-- Successive rows of a straight-line reservation release one unit each. -/
theorem kostenRestZeile_vor_schritt (tail : KostenRestZeile) (n i : Nat)
    (counts : Nat → Option Nat) (hi : i + 1 < n) :
    (tail.zahle (n - (i + 1))).wert counts + 1 ≤
      (tail.zahle (n - i)).wert counts := by
  simp only [KostenRestZeile.zahle, KostenRestZeile.wert]
  omega

end Gabbro.Core.Beobachtung
