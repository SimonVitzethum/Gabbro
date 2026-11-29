module
public import Core.Beobachtung.SchrankenBeweise.Kosten.Restprofil

@[expose] public section
namespace Gabbro.Core.Beobachtung
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

mutual
theorem tt1 (oracle : Identifier → Nat → Option Nat) (pc : Nat) (tail : KostenRestZeile)
    (s : Stmt result before after) :
    (stmtRestProfil oracle pc tail s).map List.length = some (stmt s).code.length := by
  cases s
  case ite =>
    rename_i condition yes no
    simp only [stmtRestProfil]
    sorry
  all_goals simp only [stmtRestProfil]

theorem tt2 (oracle : Identifier → Nat → Option Nat) (pc : Nat) (tail : KostenRestZeile)
    (b : Block result before after) :
    (blockRestProfil oracle pc tail b).map List.length = some (block b).code.length := by
  cases b
  case done => rfl
  case step => sorry

theorem tt3 (oracle : Identifier → Nat → Option Nat) (pc : Nat) (tail : KostenRestZeile)
    (b : BracedBlock result before) :
    (bracedRestProfil oracle pc tail b).map List.length = some (bracedBlock b).code.length := by
  cases b
  case braces => sorry

theorem tt4 (oracle : Identifier → Nat → Option Nat) (pc : Nat) (tail : KostenRestZeile)
    (arms : VariantArms result scope allow labels payloads) :
    (armsRestProfil oracle pc tail arms).map List.length = some (variantArms arms).body.code.length := by
  cases arms
  case done => rfl
  all_goals sorry
end
end Gabbro.Core.Beobachtung
