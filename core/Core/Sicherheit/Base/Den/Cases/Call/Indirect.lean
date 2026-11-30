module

public import Core.Sicherheit.Base.Den.SoundProof

@[expose] public section

namespace Gabbro.Core.Base.Den

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Base.Impl

/-- An indirect call whose selected table slot is empty halts at the invalid-value reason. -/
theorem denSound_indirectMissing {functions : List BFunction} {result : Option (Ty .value)}
    {before : Scope} {lo hi : Int} (target : Expr before (.int lo hi))
    (args : List (TypedExpr before)) (env : DenEnv before)
    (missing : functions[(target.wert env.toEnv).wert.toNat]? = none) :
    @DenSound functions (DenSubject.core (result := result) (.callIndirect target args) env)
      (.error .ungueltigerWert)
      (Den.indirectMissing (result := result) target args env missing) := by
  intro rest
  apply Den.coreErrorSound env (.callIndirect target args) .ungueltigerWert rest
    (mk env.toEnv (restCont (BBlock.done : BBlock result before before) rest)
      (.held .ungueltigerWert) functions)
  · unfold startOfSubject
    change Option.getD (stepCore env.toEnv functions (.callIndirect target args)
      (BBlock.done : BBlock result before before) rest)
      (mk env.toEnv BCont.nil .running functions) =
      mk env.toEnv (restCont (BBlock.done : BBlock result before before) rest)
        (.held .ungueltigerWert) functions
    simp only [stepCore, missing, Option.getD, halt]
  · rfl

/-- An indirect call whose arguments do not bind halts at the invalid-value reason. -/
theorem denSound_indirectBindFail {functions : List BFunction} {result : Option (Ty .value)}
    {before : Scope} {lo hi : Int} (target : Expr before (.int lo hi))
    (args : List (TypedExpr before)) (env : DenEnv before) (fn : BFunction)
    (present : functions[(target.wert env.toEnv).wert.toNat]? = some fn)
    (failed : bindArgsFor env.toEnv args fn.parameters = none) :
    @DenSound functions (DenSubject.core (result := result) (.callIndirect target args) env)
      (.error .ungueltigerWert)
      (Den.indirectBindFail (result := result) target args env fn present failed) := by
  intro rest
  apply Den.coreErrorSound env (.callIndirect target args) .ungueltigerWert rest
    (mk env.toEnv (restCont (BBlock.done : BBlock result before before) rest)
      (.held .ungueltigerWert) functions)
  · unfold startOfSubject
    change Option.getD (stepCore env.toEnv functions (.callIndirect target args)
      (BBlock.done : BBlock result before before) rest)
      (mk env.toEnv BCont.nil .running functions) =
      mk env.toEnv (restCont (BBlock.done : BBlock result before before) rest)
        (.held .ungueltigerWert) functions
    simp only [stepCore, present, Option.getD, enterDirect, failed, halt]
  · rfl

end Gabbro.Core.Base.Den

end
