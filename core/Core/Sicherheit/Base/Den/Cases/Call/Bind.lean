module

public import Core.Sicherheit.Base.Den.SoundProof

@[expose] public section

namespace Gabbro.Core.Base.Den

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Base.Impl

/-- A binding call whose name is absent halts at the invalid-call reason. -/
theorem denSound_bindMissing {functions : List BFunction} {result : Option (Ty .value)}
    {before : Scope} (name : Identifier)
    (ordinary : name.val ≠ "mut".toList ∧ ordinaryLocal name) (written : WrittenType)
    (valid : written.valid before) (call : DirectCall before) (env : DenEnv before)
    (missing : findFunction functions call.name = none) :
    DenSound (Den.bindMissing name ordinary written valid call env missing) := by
  intro rest
  apply Den.coreErrorSound env (.bindCall name ordinary written valid call)
    (.ungueltigerRuf call.name) rest
    (mk env.toEnv BCont.nil (.held (.ungueltigerRuf call.name)) functions)
  · unfold startOfSubject
    change Option.getD (stepCore env.toEnv functions (.bindCall name ordinary written valid call)
      (BBlock.done : BBlock result (written.binding name false false :: before)
        (written.binding name false false :: before)) rest)
      (mk env.toEnv BCont.nil .running functions) =
      mk env.toEnv BCont.nil (.held (.ungueltigerRuf call.name)) functions
    simp only [stepCore, findFunction, missing, Option.getD, mk]
  · rfl

/-- A binding call whose arguments do not bind halts at the invalid-value reason. -/
theorem denSound_bindFail {functions : List BFunction} {result : Option (Ty .value)}
    {before : Scope} (name : Identifier)
    (ordinary : name.val ≠ "mut".toList ∧ ordinaryLocal name) (written : WrittenType)
    (valid : written.valid before) (call : DirectCall before) (env : DenEnv before) (fn : BFunction)
    (found : findFunction functions call.name = some fn)
    (failed : bindArgsFor env.toEnv call.args fn.parameters = none) :
    DenSound (Den.bindFail name ordinary written valid call env fn found failed) := by
  intro rest
  apply Den.coreErrorSound env (.bindCall name ordinary written valid call)
    .ungueltigerWert rest
    (mk env.toEnv BCont.nil (.held .ungueltigerWert) functions)
  · unfold startOfSubject
    change Option.getD (stepCore env.toEnv functions (.bindCall name ordinary written valid call)
      (BBlock.done : BBlock result (written.binding name false false :: before)
        (written.binding name false false :: before)) rest)
      (mk env.toEnv BCont.nil .running functions) =
      mk env.toEnv BCont.nil (.held .ungueltigerWert) functions
    simp only [stepCore, findFunction, found, bindArgsFor, failed, Option.getD, mk]
  · rfl

end Gabbro.Core.Base.Den

end
