module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.RestProfilBasis

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- A simple statement reserves exactly its code length, unless it is a call
    whose oracle adds the callee's cost on top. -/
private theorem schlicht_kosten_ge {oracle : Identifier → Nat → Option Nat}
    (hgut : oracleGut oracle) {result : Option (Ty .value)} {before after : Scope}
    (s : Stmt result before after) (cost : Nat)
    (hcost : schaetzeStmt oracle s = some cost) : (stmt s).code.length ≤ cost := by
  cases s with
  | directCall call =>
    simp only [schaetzeStmt] at hcost
    simp only [stmt, Fragment.mitScope]
    simpa only [fragmentKosten_laenge] using
      (hgut call.name (fragmentKosten (callCode call none)) cost hcost)
  | bindDirect name ordinary written valid call =>
    simp only [schaetzeStmt] at hcost
    simp only [stmt, Fragment.mitScope]
    simpa only [fragmentKosten_laenge] using
      (hgut call.name (fragmentKosten (callCode call (some written.type))) cost hcost)
  | _ =>
    simp only [schaetzeStmt] at hcost
    subst cost
    exact (fragmentKosten_laenge (stmt s)).ge

end Gabbro.Core.Beobachtung

private theorem testInd {result : Option (Ty .value)} {before after : Scope}
    (s : Stmt result before after) : True := by
  induction s using Stmt.rec <;> trivial
