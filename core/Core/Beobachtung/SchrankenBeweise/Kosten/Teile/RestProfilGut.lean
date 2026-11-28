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
    | none => cases hcost
    | some v =>
      simp only [h] at hcost
      have eqv : v = cost := Option.some.inj hcost
      subst cost
      have hle := hgut call.name (fragmentKosten (callCode call none)) v h
      simpa only [stmt, Fragment.mitScope, fragmentKosten_laenge] using hle
  | bindDirect name ordinary written valid call =>
    simp only [schaetzeStmt] at hcost
    cases h : oracle call.name (fragmentKosten (callCode call (some written.type))) with
    | none => cases hcost
    | some v =>
      simp only [h] at hcost
      have eqv : v = cost := Option.some.inj hcost
      subst cost
      have hle := hgut call.name (fragmentKosten (callCode call (some written.type))) v h
      simpa only [stmt, Fragment.mitScope, fragmentKosten_laenge] using hle
  | letValue name ordinary value =>
    simp only [schaetzeStmt] at hcost
    have eq : fragmentKosten (stmt (Stmt.letValue name ordinary value)) = cost := Option.some.inj hcost
    rw [← eq, fragmentKosten_laenge]
  | assignVar ref visible writable value fits =>
    simp only [schaetzeStmt] at hcost
    have eq : fragmentKosten (stmt (Stmt.assignVar ref visible writable value fits)) = cost := Option.some.inj hcost
    rw [← eq, fragmentKosten_laenge]
  | ret declared value fits =>
    simp only [schaetzeStmt] at hcost
    have eq : fragmentKosten (stmt (Stmt.ret declared value fits)) = cost := Option.some.inj hcost
    rw [← eq, fragmentKosten_laenge]
  | ite condition yes no =>
    simp only [schaetzeStmt] at hcost
    have eq : fragmentKosten (stmt (Stmt.ite condition yes no)) = cost := Option.some.inj hcost
    rw [← eq, fragmentKosten_laenge]
  | retVoid declared =>
    simp only [schaetzeStmt] at hcost
    have eq : fragmentKosten (stmt (Stmt.retVoid declared)) = cost := Option.some.inj hcost
    rw [← eq, fragmentKosten_laenge]
  | letMutable name ordinary written valid value fits =>
    simp only [schaetzeStmt] at hcost
    have eq : fragmentKosten (stmt (Stmt.letMutable name ordinary written valid value fits)) = cost := Option.some.inj hcost
    rw [← eq, fragmentKosten_laenge]
  | tupleBind pattern annotation checked value =>
    simp only [schaetzeStmt] at hcost
    have eq : fragmentKosten (stmt (Stmt.tupleBind pattern annotation checked value)) = cost := Option.some.inj hcost
    rw [← eq, fragmentKosten_laenge]
  | assignField ref visible writable field index written value fits =>
    simp only [schaetzeStmt] at hcost
    have eq : fragmentKosten (stmt (Stmt.assignField ref visible writable field index written value fits)) = cost := Option.some.inj hcost
    rw [← eq, fragmentKosten_laenge]
  | letMutableValue name ordinary value =>
    simp only [schaetzeStmt] at hcost
    have eq : fragmentKosten (stmt (Stmt.letMutableValue name ordinary value)) = cost := Option.some.inj hcost
    rw [← eq, fragmentKosten_laenge]
  | variantMatch value arms =>
    simp only [schaetzeStmt] at hcost
    have eq : fragmentKosten (stmt (Stmt.variantMatch value arms)) = cost := Option.some.inj hcost
    rw [← eq, fragmentKosten_laenge]
  | letOption mutable name ordinary carrier resolved value =>
    simp only [schaetzeStmt] at hcost
    have eq : fragmentKosten (stmt (Stmt.letOption mutable name ordinary carrier resolved value)) = cost := Option.some.inj hcost
    rw [← eq, fragmentKosten_laenge]
  | retOption declared value =>
    simp only [schaetzeStmt] at hcost
    have eq : fragmentKosten (stmt (Stmt.retOption declared value)) = cost := Option.some.inj hcost
    rw [← eq, fragmentKosten_laenge]
  | letRegion name ordinary region visible receiverOrdinary initializer =>
    simp only [schaetzeStmt] at hcost
    have eq : fragmentKosten (stmt (Stmt.letRegion name ordinary region visible receiverOrdinary initializer)) = cost := Option.some.inj hcost
    rw [← eq, fragmentKosten_laenge]
  | forever label body =>
    simp only [schaetzeStmt] at hcost
    have eq : fragmentKosten (stmt (Stmt.forever label body)) = cost := Option.some.inj hcost
    rw [← eq, fragmentKosten_laenge]
  | access form =>
    simp only [schaetzeStmt] at hcost
    have eq : fragmentKosten (stmt (Stmt.access form)) = cost := Option.some.inj hcost
    rw [← eq, fragmentKosten_laenge]

end Gabbro.Core.Beobachtung
