module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.ProfilKomposition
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
  cases h : tab.lookup name with
  | none => cases lookup
  | some value =>
      simp only [h, Option.map_some] at lookup
      cases lookup
      omega

/-- A statement's own code length is covered by its estimate when the oracle
    is priced at or above the call site. -/
theorem schaetzeStmt_laenge (oracle : Identifier → Nat → Option Nat) (valid : OracleGueltig oracle)
    (s : Stmt result before after) {cost : Nat}
    (estimated : schaetzeStmt oracle s = some cost) : (stmt s).code.length ≤ cost := by
  cases s
  all_goals
    simp only [schaetzeStmt, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at estimated
    subst cost
    try simp only [fragmentKosten_laenge]
  all_goals try omega
  · rename_i call
    exact valid call.name _ _ estimated
  · rename_i _ _ call
    exact valid call.name _ _ estimated

end Gabbro.Core.Beobachtung
