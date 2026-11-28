module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.RestProfilBasis

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- A simple statement reserves at least its code length. -/
private theorem schlicht_kosten_ge {oracle : Identifier → Nat → Option Nat}
    (hgut : oracleGut oracle) {result : Option (Ty .value)} {before after : Scope}
    (s : Stmt result before after) (cost : Nat)
    (hcost : schaetzeStmt oracle s = some cost) : (stmt s).code.length ≤ cost := by
  cases s with
  | directCall call =>
    simp only [schaetzeStmt] at hcost
    cases h : oracle call.name (fragmentKosten (callCode call none)) with
    | none => simp only [h] at hcost
    | some v =>
      simp only [h] at hcost
      have eqv : v = cost := Option.some.inj hcost
      subst cost
      have hle := hgut call.name (fragmentKosten (callCode call none)) v h
      simpa only [stmt, Fragment.mitScope, fragmentKosten_laenge] using hle
  | bindDirect name ordinary written valid call =>
    simp only [schaetzeStmt] at hcost
    cases h : oracle call.name (fragmentKosten (callCode call (some written.type))) with
    | none => simp only [h] at hcost
    | some v =>
      simp only [h] at hcost
      have eqv : v = cost := Option.some.inj hcost
      subst cost
      have hle := hgut call.name (fragmentKosten (callCode call (some written.type))) v h
      simpa only [stmt, Fragment.mitScope, fragmentKosten_laenge] using hle
  | _ =>
    simp only [schaetzeStmt] at hcost
    have eq : fragmentKosten (stmt s) = cost := Option.some.inj hcost
    rw [← eq, fragmentKosten_laenge]

end Gabbro.Core.Beobachtung
