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

private theorem signedLiteral_kein (x : Int) (d : Nat) : ¬ Rueckkantenbefehl d (signedLiteral 1 x) := by
  intro edge
  rcases edge with h | ⟨_, h⟩ <;> cases x <;> simp only [signedLiteral, reduceCtorEq] at h

/-- A narrowing statement emits only forward jumps: its test, its failure
    branch and its binding contain no loop back edge. -/
theorem narrowCode_keinBack (source : Local scope (.int lo hi)) (lower upper : Int)
    (failure : NarrowFailure result scope) :
    KeinBackbefehl (narrowCode source lower upper failure).code := by
  have fallback : KeinBackbefehl (narrowFailureCode failure).code := by
    cases failure with
    | void _ =>
      exact keinBack_einzel_von _ (fun d edge => by rcases edge with h | ⟨_, h⟩ <;> cases h)
    | value _ payload _ =>
      exact KeinBackbefehl.append (expr_keinBack 0 payload)
        (keinBack_einzel_von _ (fun d edge => by rcases edge with h | ⟨_, h⟩ <;> cases h))
  have test : ∀ n, KeinBackbefehl (narrowTest source.index lower upper n) := by
    intro n i d b lookup edge
    have mem := List.mem_of_getElem? lookup
    simp only [narrowTest, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd edge (by intro e; rcases e with h | ⟨_, h⟩ <;> cases h)
    · exact absurd edge (signedLiteral_kein lower d)
    · exact absurd edge (by intro e; rcases e with h | ⟨_, h⟩ <;> cases h)
    · exact absurd edge (by intro e; rcases e with h | ⟨_, h⟩ <;> cases h)
    · exact absurd edge (signedLiteral_kein upper d)
    · exact absurd edge (by intro e; rcases e with h | ⟨_, h⟩ <;> cases h)
    · exact absurd edge (by intro e; rcases e with h | ⟨_, h⟩ <;> cases h)
    · exact absurd edge (by intro e; rcases e with h | ⟨_, h⟩ <;> cases h)
  exact KeinBackbefehl.append (KeinBackbefehl.append (test _) fallback)
    (keinBack_einzel_von _ (fun d edge => by rcases edge with h | ⟨_, h⟩ <;> cases h))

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
      | exact narrowCode_keinBack _ _ _ _
      | simpa only [Fragment.mitScope_code] using narrowCode_keinBack _ _ _ _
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
