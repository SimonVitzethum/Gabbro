module

public import Core.Sicherheit.Base.Den.Soundness
public import Core.Sicherheit.Base.Impl.Satisfiable

@[expose] public section

namespace Gabbro.Core.Base.Den

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Base.Impl

/-- The callee whose return is the visible result of the two calls in the fourteen-step witness.
    Its big-step evaluation is a returned outcome, so the run of Impl/Satisfiable is a witness of the
    denotational semantics as well. -/
theorem witnessCallee_satisfiable :
    EvalBraced (after := []) witnessFunctions calleeBody leereUmgebung
      ((.returned (some ⟨.int 0 0, (Expr.lit 0 : Expr [] (.int 0 0)).wert leereUmgebung⟩)) :
        Outcome (some (.int 0 0)) []) := by
  let inner : Outcome (some (.int 0 0)) [] :=
    .returned (some ⟨.int 0 0, (Expr.lit 0 : Expr [] (.int 0 0)).wert leereUmgebung⟩)
  refine EvalBraced.braces calleeBodyBlock leereUmgebung inner ?_ rfl ?_ ?_
  · apply EvalBlock.stepAbrupt
    · apply EvalStmt.core (after := [])
      apply EvalCore.returnValueOk (after := [])
      rfl
    · apply Outcome.propagate.returned
  · simp only [Outcome.shrink, BBlock.bindings, inner]

end Gabbro.Core.Base.Den

end
