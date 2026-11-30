module

public import Core.Sicherheit.Base.Den.SoundProof

@[expose] public section

namespace Gabbro.Core.Base.Den

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Base.Impl

/-- A `whileMeasure` whose guard is false completes normally: the core step installs the
    trailing done block and the trailing done block pops itself, so the normal combinator applies. -/
theorem denSound_whileFalse {functions : List BFunction} {before : Scope}
    {result : Option (Ty .value)} (condition : Expr before .bool) (measure : Measure before)
    (body : BBraced result before) (env : DenEnv before)
    (holds : exprBool env.toEnv condition = false) :
    DenSound (Den.whileFalse (functions := functions) condition measure body env holds) := by
  intro rest
  apply Den.coreNormalSound env (.whileMeasure condition measure body) env.toEnv rest
  unfold startOfSubject
  simp only [stepCore, holds, Bool.not_false, if_true, advance]
  rfl

end Gabbro.Core.Base.Den

end
