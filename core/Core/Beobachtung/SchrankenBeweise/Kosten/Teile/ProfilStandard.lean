module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.ProfilAnweisung

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- Default statements get a uniform countdown profile. The oracle premise
    ensures the charged cost covers the emitted instructions. -/
theorem ProfilGueltig_stmt_default (oracle : Identifier → Nat → Option Nat) (valid : OracleGueltig oracle)
    (pc : Nat) (tail : KostenRestZeile) (s : Stmt result before after) (rows : List KostenRestZeile)
    (cost : Nat) (counts : Nat → Option Nat)
    (estimated : schaetzeStmt oracle s = some cost)
    (profile : stmtRestProfil oracle pc tail s = some rows) :
    ProfilGueltig (stmt s).code rows pc tail cost counts := by
  cases s with
  | whileBounded _ _ _ _ _ _ => cases profile
  | forRange _ _ _ _ _ _ _ _ => cases profile
  | ite _ _ _ => cases profile
  | variantMatch _ _ => cases profile
  | forever _ _ => simp only [schaetzeStmt] at estimated; cases estimated
  | directCall call =>
      simp only [stmtRestProfil, schaetzeStmt, Option.bind_eq_bind, Option.bind_some] at profile
      obtain ⟨rowsEq⟩ := Option.some.inj profile
      subst rows
      have lenBound := valid call.name _ _ estimated
      exact ProfilGueltig_vor (stmt (Stmt.directCall call)).code tail (cost - (stmt (Stmt.directCall call)).code.length) pc counts cost (by omega)
  | bindDirect _ _ _ _ call =>
      simp only [stmtRestProfil, schaetzeStmt, Option.bind_eq_bind, Option.bind_some] at profile
      obtain ⟨rowsEq⟩ := Option.some.inj profile
      subst rows
      have lenBound := valid call.name _ _ estimated
      exact ProfilGueltig_vor (stmt (Stmt.bindDirect _ _ _ _ call)).code tail (cost - (stmt (Stmt.bindDirect _ _ _ _ call)).code.length) pc counts cost (by omega)
  | s =>
      simp only [stmtRestProfil, schaetzeStmt, Option.bind_eq_bind, Option.bind_some] at profile
      obtain ⟨rowsEq⟩ := Option.some.inj profile
      subst rows
      simp only [fragmentKosten_laenge] at estimated
      omega

end Gabbro.Core.Beobachtung
