module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Restbudget

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- The two sequential assignment forms. -/
def istZuweisung : Befehl → Bool
  | .zuweisen .. | .setzeRecordFeld .. => true
  | _ => false

/-- The value of a profile row at an instruction position, defaulting to zero
    when the position carries no row. -/
def zeileWert (rows : List KostenRestZeile) (i : Nat) (counts : Nat → Option Nat) : Nat :=
  (rows[i]?.map (fun r => r.wert counts)).getD 0

theorem KostenRestZeile.zahle_wert (row : KostenRestZeile) (n : Nat)
    (counts : Nat → Option Nat) : (row.zahle n).wert counts = n + row.wert counts := by
  simp only [KostenRestZeile.zahle, KostenRestZeile.wert, Nat.add_assoc]

theorem KostenRestZeile.vor_laenge (tail : KostenRestZeile) (ticks : Nat) :
    (tail.vor ticks).length = ticks := by
  simp only [KostenRestZeile.vor, List.length_map, List.length_range]

theorem KostenRestZeile.vor_an (tail : KostenRestZeile) (ticks offset : Nat) (h : offset < ticks) :
    (tail.vor ticks)[offset]? = some (tail.zahle (ticks - offset)) := by
  simp only [KostenRestZeile.vor]
  rw [List.getElem?_map, List.getElem?_range]
  simp only [h, ↓reduceIte]

/-- A profile is aligned with its code, starts at one tick above its continuation
    tail, ends at least one tick above it, and spends one tick at every
    sequential assignment. -/
def RestProfilGut (code : List Befehl) (tail : KostenRestZeile) (kosten : Nat)
    (rows : List KostenRestZeile) : Prop :=
  rows.length = code.length ∧
  (code ≠ [] → ∀ counts, zeileWert rows 0 counts ≤ tail.wert counts + kosten) ∧
  (code ≠ [] → ∀ counts, tail.wert counts + 1 ≤ zeileWert rows (code.length - 1) counts) ∧
  ∀ counts i, i + 1 < code.length →
    (∃ b, code[i]? = some b ∧ istZuweisung b = true) →
      zeileWert rows (i + 1) counts + 1 ≤ zeileWert rows i counts

end Gabbro.Core.Beobachtung
