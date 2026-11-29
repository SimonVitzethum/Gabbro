module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Vorwaerts.Restgrundlagen
public import Core.Beobachtung.SchrankenBeweise.Kosten.Restprofil

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- Every row of a generated profile is bounded by the tail plus the estimated
    cost charged when the profile was built. -/
def ProfilObergrenze (rows : List KostenRestZeile) (tail : KostenRestZeile)
    (cost : Nat) (counts : Nat → Option Nat) : Prop :=
  ∀ i, i < rows.length → ((rows[i]?).map (fun row => row.wert counts)).getD 0 ≤
    tail.wert counts + cost

theorem ProfilObergrenze.vor (tail : KostenRestZeile) (ticks extra : Nat)
    (counts : Nat → Option Nat) :
    ProfilObergrenze ((tail.zahle extra).vor ticks) (tail.zahle extra) (ticks + extra) counts := by
  unfold ProfilObergrenze
  intro i below
  rw [KostenRestZeile.laengeVor] at below
  rw [KostenRestZeile.vor_get?]
  simp only [if_pos below, Option.map_some, Option.getD_some]
  rw [KostenRestZeile.wertZahle, KostenRestZeile.wertZahle]
  omega

theorem ProfilObergrenze.append {left right : List KostenRestZeile} {tail : KostenRestZeile}
    {leftCost rightCost : Nat} (counts : Nat → Option Nat)
    (hl : ProfilObergrenze left tail leftCost counts)
    (hr : ProfilObergrenze right tail rightCost counts) :
    ProfilObergrenze (left ++ right) tail (leftCost + rightCost) counts := by
  unfold ProfilObergrenze
  intro i below
  rw [List.length_append] at below
  by_cases inLeft : i < left.length
  · rw [List.getElem?_append_left inLeft]
    have bound := hl i inLeft
    omega
  · rw [List.getElem?_append_right (Nat.le_of_not_gt inLeft)]
    have bound := hr (i - left.length) (by omega)
    omega

theorem ProfilObergrenze.zahle {rows : List KostenRestZeile} {tail : KostenRestZeile}
    {cost add : Nat} (counts : Nat → Option Nat)
    (h : ProfilObergrenze rows tail cost counts) :
    ProfilObergrenze rows (tail.zahle add) (cost + add) counts := by
  unfold ProfilObergrenze
  intro i below
  have bound := h i below
  rw [KostenRestZeile.wertZahle]
  omega

theorem ProfilObergrenze.einzel (row : KostenRestZeile) (counts : Nat → Option Nat) :
    ProfilObergrenze [row] ⟨0, []⟩ (row.wert counts) counts := by
  unfold ProfilObergrenze
  intro i below
  simp only [List.length_singleton] at below
  have eq : i = 0 := by omega
  subst i
  simp only [List.getElem?_cons_zero, Option.map_some, Option.getD_some]
  simp only [KostenRestZeile.wert, List.map_nil, List.sum_nil, Nat.zero_add]
  exact le_rfl

end Gabbro.Core.Beobachtung
