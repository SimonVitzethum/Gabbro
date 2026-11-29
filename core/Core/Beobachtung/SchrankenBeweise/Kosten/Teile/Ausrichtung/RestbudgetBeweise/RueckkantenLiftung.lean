module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.RueckkantenZeilen

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

theorem keinBack_singleton (b : Befehl) (no : ∀ d, ¬ Rueckkantenbefehl d b) :
    KeinBackbefehl [b] :=
  KeinBackbefehl.einzel (fun d edge => (no d edge).elim)

/-- Statements that generate a loop are treated separately; every other
    statement emits only straight-line code. -/
def IstBlattStmt (tree : Stmt result before after) : Prop :=
  match tree with
  | .whileBounded .. | .forRange .. | .ite .. | .variantMatch .. | .forever .. => False
  | _ => True

theorem stmtSupply_leaf (oracle : Identifier → Nat → Option Nat)
    (pc : Nat) (tail : KostenRestZeile) {tree : Stmt result before after}
    {rows : KostenRestProfil}
    (profile : stmtRestProfil oracle pc tail tree = some rows)
    (leaf : IstBlattStmt tree) : BackPairSupply (stmt tree).code rows := by
  cases tree <;> simp only [IstBlattStmt] at leaf
  all_goals try exact False.elim leaf
  all_goals
    simp only [stmtRestProfil] at profile
    obtain ⟨cost', _, same⟩ := Option.bind_eq_some_iff.mp profile
    cases same
    refine BackPairSupply.of_keinBack (by simp only [KostenRestZeile.vor_laenge]) ?_
    simp only [stmt, Fragment.anhaengen, Fragment.einzel]
    repeat' first
      | apply KeinBackbefehl.append
      | exact expr_keinBack _ _
      | exact KeinBackbefehl.nil
      | exact optionOperand_keinBack _ _
      | exact argsCode_keinBack _ _
      | exact callInstruction_keinBack _ _
      | exact optionInstruction_keinBack _ _
      | exact accessCode_keinBack _
      | simpa only [Fragment.mitScope_code] using accessCode_keinBack _
      | exact keinBack_singleton _ (by
          intro d h
          rcases h with h | ⟨_, h⟩
          all_goals cases h)

end Gabbro.Core.Beobachtung
