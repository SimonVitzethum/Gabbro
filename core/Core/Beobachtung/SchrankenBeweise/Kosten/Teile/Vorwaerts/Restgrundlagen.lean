module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Restbudget

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- Adding a constant to a row adds exactly that constant to its value. -/
theorem KostenRestZeile.wertZahle (row : KostenRestZeile) (n : Nat) (counts : Nat → Option Nat) :
    (row.zahle n).wert counts = n + row.wert counts := by
  unfold KostenRestZeile.zahle KostenRestZeile.wert
  simp only
  omega

/-- The rows of a sequential prefix count down to the tail reservation. -/
theorem KostenRestZeile.laengeVor (tail : KostenRestZeile) (ticks : Nat) :
    (tail.vor ticks).length = ticks := by
  simp only [KostenRestZeile.vor, List.length_map, List.length_range]

theorem KostenRestZeile.vor_get? (tail : KostenRestZeile) (ticks offset : Nat) :
    (tail.vor ticks)[offset]? = if offset < ticks then some (tail.zahle (ticks - offset)) else none := by
  by_cases below : offset < ticks
  · rw [if_pos below]
    simp only [KostenRestZeile.vor]
    rw [List.getElem?_map, List.getElem?_range below]
    rfl
  · rw [if_neg below]
    rw [List.getElem?_eq_none_iff]
    rw [KostenRestZeile.laengeVor]
    exact Nat.not_lt.mp below

theorem KostenRestZeile.vor_wert? (tail : KostenRestZeile) (ticks offset : Nat)
    (below : offset < ticks) (counts : Nat → Option Nat) :
    ((tail.vor ticks)[offset]?).map (fun row => row.wert counts) =
      some (tail.wert counts + (ticks - offset)) := by
  rw [KostenRestZeile.vor_get?]
  simp only [if_pos below, Option.map_some]
  rw [KostenRestZeile.wertZahle]
  congr 1
  omega

/-- A forward skip inside one sequential prefix spends at least the skipped ticks. -/
theorem KostenRestZeile.vor_sprung? (tail : KostenRestZeile) (ticks src dst : Nat)
    (srcBelow : src < ticks) (dstBelow : dst < ticks) (advance : src < dst)
    (counts : Nat → Option Nat) :
    (((tail.vor ticks)[dst]?).map (fun row => row.wert counts)).getD 0 + 1 ≤
      (((tail.vor ticks)[src]?).map (fun row => row.wert counts)).getD 0 := by
  rw [KostenRestZeile.vor_wert? tail ticks dst dstBelow counts,
    KostenRestZeile.vor_wert? tail ticks src srcBelow counts]
  simp only [Option.getD_some]
  omega

/-- A row's reservation is positive when its constant part is. -/
theorem KostenRestZeile.wert_pos (row : KostenRestZeile) (counts : Nat → Option Nat) {n : Nat}
    (positive : 0 < row.fest) : 0 < row.wert counts := by
  unfold KostenRestZeile.wert
  omega

end Gabbro.Core.Beobachtung
