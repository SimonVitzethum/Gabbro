module

public import Core.Sicherheit.Base.Den.Cases.Branch.Compose

@[expose] public section

namespace Gabbro.Core.Base.Den

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Base.Impl

/-- A void call whose callee body finishes normally resumes the caller at its saved continuation:
     the machine pops the call-return frame and then the caller's trailing done block, reaching the
     normal target. This is the `VoidCallResult.normal` case of `Den.callOk`. -/
theorem denSound_callOk_normal {functions : List BFunction} {result : Option (Ty .value)}
    {before : Scope} (callee : DirectCall before) (env : DenEnv before)
    (fn : BFunction) (calleeEnv : DenEnv fn.parameters.reverse)
    (found : findFunction functions callee.name = some fn)
    (bound : bindArgsFor env.toEnv callee.args fn.parameters =
      (some calleeEnv.toEnv : Option (Umgebung fn.parameters.reverse)))
    (innerEnv : DenEnv fn.parameters.reverse)
    (evalBody : Den functions (DenSubject.braced fn.body calleeEnv) (.normal innerEnv))
    (ih : DenSoundTop evalBody) :
    DenSoundTop (subject := DenSubject.core (.callDirect callee) env)
      (out := (.normal env : Outcome result before))
      (Den.callOk (result := result) callee env fn calleeEnv
        (.normal env : Outcome result before) found bound
        (.normal innerEnv : Outcome fn.result fn.parameters.reverse) evalBody
        (VoidCallResult.normal innerEnv)) := by
  intro rest
  let callerRest : BCont before :=
    BCont.cons (BFrame.block (BBlock.done : BBlock result before before)) rest
  let restBody : BCont fn.parameters.reverse :=
    BCont.cons (BFrame.callReturnVoid env.toEnv callerRest) callerRest
  have hstart : startOfSubject (DenSubject.core (.callDirect callee) env) rest functions =
      startOfSubject (DenSubject.braced fn.body calleeEnv) restBody functions := by
    change Option.getD
      (stepCore env.toEnv functions (.callDirect callee)
        (BBlock.done : BBlock result before before) rest)
      (mk env.toEnv BCont.nil .running functions) =
      startOfSubject (DenSubject.braced fn.body calleeEnv) restBody functions
    simp only [stepCore]
    rw [found]
    simp only [enterDirect, bound, restCont, callerRest, restBody, Option.getD]
    cases fn.body with
    | braces block =>
        rw [startOfSubject_braced]
        simp only [enterBraced]
  rw [hstart]
  rcases ih restBody with ⟨c, run, target⟩
  change c = mk innerEnv.toEnv restBody .running functions at target
  subst c
  let afterCall : BaseConfig := mk env.toEnv callerRest .running functions
  let afterPop : BaseConfig := mk env.toEnv rest .running functions
  refine ⟨afterPop, ?_, ?_⟩
  · refine BaseSteps.trans run ?_
    have stepCall : BaseStep (mk innerEnv.toEnv restBody .running functions) afterCall := by
      unfold BaseStep baseStep stepFrameTotal stepFrame afterCall restBody
      rfl
    have stepPop : BaseStep afterCall afterPop := by
      unfold BaseStep baseStep stepFrameTotal stepFrame stepBlock afterPop afterCall callerRest
      rfl
    exact BaseSteps.trans (BaseStep.steps stepCall) (BaseStep.steps stepPop)
  · unfold afterPop DenTarget Outcome.top
    rfl

end Gabbro.Core.Base.Den

end
