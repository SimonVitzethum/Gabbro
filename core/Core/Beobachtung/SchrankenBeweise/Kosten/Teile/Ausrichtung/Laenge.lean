module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.Profil

public section

namespace Gabbro.Core.Beobachtung

open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

/-- A successful statement profile occupies exactly its emitted code interval. -/
theorem stmtRestProfil_laenge (oracle : Identifier → Nat → Option Nat)
    (tree : Stmt result before after) (pc : Nat) (tail : KostenRestZeile)
    (rows : KostenRestProfil) (profile : stmtRestProfil oracle pc tail tree = some rows) :
    rows.length = (stmt tree).code.length :=
  (stmtRestProfil_band oracle tree pc tail rows profile).laenge

end Gabbro.Core.Beobachtung
