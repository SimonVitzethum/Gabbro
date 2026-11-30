/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Presence/Cut/SprungzielBeschraenktProgramm.lean
  Subject:   Boundedness of static jump targets for the expression, argument,
             option and access fragments emitted by a source unit. The helpers
             here cover those fragments only; a statement over the code of a
             whole unit, statements or blocks is not proved in this file.
             No definition, model or pinned statement changes.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Presence.SprungzielGrenze
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

private theorem ziele_nil : schnittZieleBeschraenkt [] := schnittZieleBeschraenkt.nil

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

private theorem ziele_optionInstruction (slot : Nat) (value : OptionInitializer scope count) :
    schnittZieleBeschraenkt [optionInstruction slot value] := by
  apply schnittZieleBeschraenkt.ohneZiel
  cases value <;>
    simp only [optionInstruction, schnittSprungZiele, List.not_mem_nil]

private theorem ziele_option (slot : Nat) (value : OptionInitializer scope count) :
    schnittZieleBeschraenkt (optionCode slot value).code := by
  simp only [optionCode, Fragment.anhaengen]
  exact schnittZieleBeschraenkt.append (ziele_optionOperand slot value)
    (ziele_optionInstruction slot value)

private theorem ziele_access (form : Access before after) :
    schnittZieleBeschraenkt (accessCode form).code := by
  cases form <;>
    simp only [accessCode, Fragment.anhaengen, Fragment.einzel]
  all_goals
    repeat' first
      | exact ziele_nil
      | exact ziele_ausdruck _ _
      | apply schnittZieleBeschraenkt.append
      | apply schnittZieleBeschraenkt.ohneZiel
        simp only [schnittSprungZiele, List.not_mem_nil]

end Gabbro.Core.Ast.InternalState
