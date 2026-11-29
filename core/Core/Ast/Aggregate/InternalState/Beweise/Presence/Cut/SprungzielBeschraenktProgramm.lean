/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Presence/Cut/SprungzielBeschraenktProgramm.lean
  Subject:   Program-wide boundedness of static jump targets: every target of a
             command in the code of a whole source unit stays inside that code
             and every back edge is valid at its own position. No definition,
             model or pinned statement changes.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Presence.SprungzielGrenze
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

private theorem einzel_nach (b : Befehl) (i target : Nat)
    (hz : schnittSprungZiele b i = [target]) (hle : target ≤ i + 1)
    (back : schnittRueckDistanz b i) :
    ∀ j c, [b][j]? = some c →
      (∀ t ∈ schnittSprungZiele c j, t ≤ 1) ∧ schnittRueckDistanz c j := by
  intro j c lookup
  cases j with
  | zero =>
      have eq : b = c := Option.some.inj (by simpa using lookup)
      subst c
      constructor
      · intro t ht
        rw [hz] at ht
        have : t = target := by simpa using ht
        subst t
        omega
      · simpa using back
  | succ j => simp only [List.getElem?_cons_succ, List.getElem?_nil,
      reduceCtorEq] at lookup

private theorem ziele_nil : schnittZieleBeschraenkt [] := schnittZieleBeschraenkt.nil

private theorem ziele_einzeln (b : Befehl) (hz : schnittSprungZiele b 0 = [])
    (back : schnittRueckDistanz b 0) : schnittZieleBeschraenkt [b] := by
  intro i c lookup
  exact (einzel_nach b 0 0 hz (by omega) back i c lookup).1

private theorem ziele_ausdruck (slot : Nat) (e : Expr scope type) :
    schnittZieleBeschraenkt (expr slot e).code := expr_zieleBeschraenkt slot e

private theorem ziele_args (slot : Nat) (args : List (TypedExpr scope)) :
    schnittZieleBeschraenkt (argsCode slot args).code := by
  induction args generalizing slot with
  | nil => exact ziele_nil
  | cons arg args ih =>
      simp only [argsCode, Fragment.anhaengen]
      exact schnittZieleBeschraenkt.append (ziele_ausdruck slot arg.2) (ih (slot + 1))

private theorem ziele_optionOperand (slot : Nat) (value : OptionInitializer scope count) :
    schnittZieleBeschraenkt (optionOperand slot value).code := by
  cases value with
  | absent => exact ziele_nil
  | present value _ => exact ziele_ausdruck slot value

private theorem ziele_option (slot : Nat) (value : OptionInitializer scope count) :
    schnittZieleBeschraenkt (optionCode slot value).code := by
  simp only [optionCode, Fragment.anhaengen]
  exact schnittZieleBeschraenkt.append (ziele_optionOperand slot value)
    (ziele_einzeln _ (by simp only [schnittSprungZiele, List.not_mem_nil])
      (by simp only [schnittRueckDistanz]))

end Gabbro.Core.Ast.InternalState
