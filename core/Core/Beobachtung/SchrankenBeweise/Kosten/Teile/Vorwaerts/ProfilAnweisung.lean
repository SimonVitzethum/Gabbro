module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Vorwaerts.ProfilKomposition
public import Core.Beobachtung.SchrankenBeweise.Kosten.SchleifenBudget

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- The allocator oracle never returns less than the call site it prices. -/
def OracleGueltig (oracle : Identifier → Nat → Option Nat) : Prop :=
  ∀ name site cost, oracle name site = some cost → site ≤ cost

theorem funktionOracle_gueltig (tab : KostenTabelle) :
    OracleGueltig (fun callee cost => (tab.lookup callee).map (cost + ·)) := by
  intro name site cost lookup
  change Option.map (fun x => site + x) (tab.lookup name) = some cost at lookup
  cases h : tab.lookup name with
  | none => simp only [h, Option.map_none] at lookup; cases lookup
  | some value =>
      rw [h] at lookup
      simp only [Option.map_some] at lookup
      cases lookup
      omega

end Gabbro.Core.Beobachtung
