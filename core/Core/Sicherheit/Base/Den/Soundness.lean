module

public import Core.Sicherheit.Base.Den.Determinism

@[expose] public section

namespace Gabbro.Core.Base.Den

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Base.Impl

/-- The empty statement's big-step outcome and its operational end configuration coincide. This is
    the base case of `impl_den`: the run needs two steps, one to advance past the statement and one
    to pop the block frame. -/
theorem EvalStmt.empty_sound {result : Option (Ty .value)} {scope : Scope}
    (env : Umgebung scope) (functions : List BFunction) :
    BaseStepsOfLength 2 (startOfStmt (.empty : BStmt result scope scope) env functions)
      (mk (scope := scope) env .nil .running functions) := by
  let mid : BaseConfig := mk (scope := scope) env
    (BCont.cons (BFrame.block (BBlock.done : BBlock result scope scope)) .nil) .running functions
  refine .tail (next := mid) ?step₁ ?rest
  · unfold BaseStep baseStep stepFrameTotal stepFrame stepBlock stepStmt startOfStmt
    rfl
  · refine .tail (next := mk (scope := scope) env .nil .running functions) ?step₂ .refl
    unfold BaseStep baseStep stepFrameTotal stepFrame stepBlock mid
    rfl

end Gabbro.Core.Base.Den

end
