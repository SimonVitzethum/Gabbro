module

public import Core.Sicherheit.Base.Den.SoundProof
public import Core.Sicherheit.Base.Den.Cases.Branch.Compose

@[expose] public section

namespace Gabbro.Core.Base.Den

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Base.Impl

/-- A value call whose callee body finishes normally has no value to bind, so the caller halts at
     the invalid-value reason. The machine pops the call-return frame into that held configuration,
     which realises the error target. This is the `BindCallResult.fellThrough` case of `Den.bindOk`. -/
theorem denSound_bindOk_fellThrough {functions : List BFunction} {result : Option (Ty .value)}
    {before : Scope} (name : Identifier) (ordinary : name.val ≠ "mut".toList ∧ ordinaryLocal name)
    (written : WrittenType) (valid : written.valid before) (call : DirectCall before)
    (env : DenEnv before) (fn : BFunction) (calleeEnv : DenEnv fn.parameters.reverse)
    (found : findFunction functions call.name = some fn)
    (bound : bindArgsFor env.toEnv call.args fn.parameters =
      (some calleeEnv.toEnv : Option (Umgebung fn.parameters.reverse)))
    (innerEnv : DenEnv fn.parameters.reverse)
    (evalBody : Den functions (DenSubject.braced fn.body calleeEnv) (.normal innerEnv))
    (ih : DenSoundTop evalBody) :
    DenSoundTop (subject := DenSubject.core (.bindCall name ordinary written valid call) env)
      (out :=
      (.error .ungueltigerWert : Outcome result (written.binding name false false :: before)))
      (Den.bindOk (result := result) name ordinary written valid call env fn calleeEnv
        (.error .ungueltigerWert : Outcome result (written.binding name false false :: before)) found bound
        (.normal innerEnv : Outcome fn.result fn.parameters.reverse) evalBody
        (BindCallResult.fellThrough innerEnv)) := by
  intro rest
  let binding : Binding := written.binding name false false
  let callerRest : BCont (binding :: before) :=
    BCont.cons (BFrame.block (BBlock.done : BBlock result (binding :: before) (binding :: before))) rest
  let restBody : BCont fn.parameters.reverse :=
    BCont.cons (BFrame.callReturnBind env.toEnv binding
      (BBlock.done : BBlock result (binding :: before) (binding :: before)) rest) callerRest
  have hstart : startOfSubject (DenSubject.core (.bindCall name ordinary written valid call) env)
      rest functions = startOfSubject (DenSubject.braced fn.body calleeEnv) restBody functions := by
    change Option.getD
      (stepCore env.toEnv functions (.bindCall name ordinary written valid call)
        (BBlock.done : BBlock result (binding :: before) (binding :: before)) rest)
      (mk env.toEnv BCont.nil .running functions) =
      startOfSubject (DenSubject.braced fn.body calleeEnv) restBody functions
    simp only [stepCore]
    rw [found]
    simp only [enterDirect, bound, restCont, callerRest, restBody, binding, Option.getD]
    cases fn.body with
    | braces block =>
        rw [startOfSubject_braced]
        simp only [enterBraced]
  rw [hstart]
  rcases ih restBody with ⟨c, run, target⟩
  change c = mk innerEnv.toEnv restBody .running functions at target
  subst c
  let heldConfig : BaseConfig := mk env.toEnv .nil (.held .ungueltigerWert) functions
  refine ⟨heldConfig, ?_, ?_⟩
  · refine BaseSteps.trans run ?_
    apply BaseStep.steps
    unfold BaseStep baseStep stepFrameTotal stepFrame heldConfig restBody
    rfl
  · unfold heldConfig DenTarget Outcome.top baseStep
    constructor <;> rfl
/-- A binding call whose name is absent halts at the invalid-call reason. -/
theorem denSound_bindMissing {functions : List BFunction} {result : Option (Ty .value)}
    {before : Scope} (name : Identifier)
    (ordinary : name.val ≠ "mut".toList ∧ ordinaryLocal name) (written : WrittenType)
    (valid : written.valid before) (call : DirectCall before) (env : DenEnv before)
    (missing : findFunction functions call.name = none) :
    @DenSound functions
      (DenSubject.core (result := result) (.bindCall name ordinary written valid call) env)
      (.error (.ungueltigerRuf call.name))
      (Den.bindMissing (result := result) name ordinary written valid call env missing) := by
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
    simp only [stepCore, missing, Option.getD, mk]
  · rfl

/-- A binding call whose arguments do not bind halts at the invalid-value reason. -/
theorem denSound_bindFail {functions : List BFunction} {result : Option (Ty .value)}
    {before : Scope} (name : Identifier)
    (ordinary : name.val ≠ "mut".toList ∧ ordinaryLocal name) (written : WrittenType)
    (valid : written.valid before) (call : DirectCall before) (env : DenEnv before) (fn : BFunction)
    (found : findFunction functions call.name = some fn)
    (failed : bindArgsFor env.toEnv call.args fn.parameters = none) :
    @DenSound functions
      (DenSubject.core (result := result) (.bindCall name ordinary written valid call) env)
      (.error .ungueltigerWert)
      (Den.bindFail (result := result) name ordinary written valid call env fn found failed) := by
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
    simp only [stepCore, found, failed, Option.getD, mk]
  · rfl

end Gabbro.Core.Base.Den

end
