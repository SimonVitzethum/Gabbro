module

public import Core.Sicherheit.Base.Den.SoundProof

@[expose] public section

namespace Gabbro.Core.Base.Den

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Base.Impl

/-- A direct call whose name is absent from the function table halts at the invalid-call reason; the
    denotational error outcome needs no continuation. -/
theorem denSound_callMissing {functions : List BFunction} {result : Option (Ty .value)}
    {before : Scope} (callee : DirectCall before) (env : DenEnv before)
    (missing : findFunction functions callee.name = none) :
    @DenSound functions (DenSubject.core (result := result) (.callDirect callee) env)
      (.error (.ungueltigerRuf callee.name))
      (Den.callMissing (result := result) callee env missing) := by
  intro rest
  apply Den.coreErrorSound env (.callDirect callee) (.ungueltigerRuf callee.name) rest
    (mk env.toEnv (restCont (BBlock.done : BBlock result before before) rest)
      (.held (.ungueltigerRuf callee.name)) functions)
  · unfold startOfSubject
    change Option.getD (stepCore env.toEnv functions (.callDirect callee)
      (BBlock.done : BBlock result before before) rest)
      (mk env.toEnv BCont.nil .running functions) =
      mk env.toEnv (restCont (BBlock.done : BBlock result before before) rest)
        (.held (.ungueltigerRuf callee.name)) functions
    simp only [stepCore, missing, Option.getD, halt]
  · rfl

/-- A direct call whose arguments do not bind halts at the invalid-value reason. -/
theorem denSound_callBindFail {functions : List BFunction} {result : Option (Ty .value)}
    {before : Scope} (callee : DirectCall before) (env : DenEnv before) (fn : BFunction)
    (found : findFunction functions callee.name = some fn)
    (failed : bindArgsFor env.toEnv callee.args fn.parameters = none) :
    @DenSound functions (DenSubject.core (result := result) (.callDirect callee) env)
      (.error .ungueltigerWert)
      (Den.callBindFail (result := result) callee env fn found failed) := by
  intro rest
  apply Den.coreErrorSound env (.callDirect callee) .ungueltigerWert rest
    (mk env.toEnv (restCont (BBlock.done : BBlock result before before) rest)
      (.held .ungueltigerWert) functions)
  · unfold startOfSubject
    change Option.getD (stepCore env.toEnv functions (.callDirect callee)
      (BBlock.done : BBlock result before before) rest)
      (mk env.toEnv BCont.nil .running functions) =
      mk env.toEnv (restCont (BBlock.done : BBlock result before before) rest)
        (.held .ungueltigerWert) functions
    simp only [stepCore, found, Option.getD, enterDirect, failed, halt]
  · rfl

end Gabbro.Core.Base.Den

end
