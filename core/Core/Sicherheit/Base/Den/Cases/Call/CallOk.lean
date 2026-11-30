module

public import Core.Sicherheit.Base.Den.SoundProof

@[expose] public section

namespace Gabbro.Core.Base.Den

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Base.Impl

/-- Entering a well-formed direct call places the callee body below the call-return frame, which is
    exactly where the braced-body subject starts under that continuation. -/
theorem callDirect_start_eq_braced {functions : List BFunction} {result : Option (Ty .value)}
    {before : Scope} (callee : DirectCall before) (env : DenEnv before) (fn : BFunction)
    (calleeEnv : DenEnv fn.parameters.reverse)
    (found : findFunction functions callee.name = some fn)
    (bound : bindArgsFor env.toEnv callee.args fn.parameters =
      (some calleeEnv.toEnv : Option (Umgebung fn.parameters.reverse))) :
    ∀ rest : BCont before,
      startOfSubject (DenSubject.core (result := result) (.callDirect callee) env) rest functions =
      startOfSubject (DenSubject.braced fn.body calleeEnv)
        (BCont.cons (.callReturnVoid env.toEnv
          (restCont (BBlock.done : BBlock result before before) rest))
          (restCont (BBlock.done : BBlock result before before) rest)) functions := by
  intro rest
  cases hbody : fn.body with
  | braces block =>
      unfold startOfSubject
      simp only [stepCore, found, Option.getD, enterDirect, bound, enterBraced, mk, hbody]
      congr

/-- A direct call whose callee returns resumes the caller: the return search consumes the call frame
    and the trailing done block pops in one counted step. -/
theorem denSound_callOk_returned {functions : List BFunction} {result : Option (Ty .value)}
    {before : Scope} (callee : DirectCall before) (env : DenEnv before) (fn : BFunction)
    (calleeEnv : DenEnv fn.parameters.reverse)
    (found : findFunction functions callee.name = some fn)
    (bound : bindArgsFor env.toEnv callee.args fn.parameters =
      (some calleeEnv.toEnv : Option (Umgebung fn.parameters.reverse)))
    {value : Option DenValue}
    (evalBody : Den functions (DenSubject.braced fn.body calleeEnv) (.returned value))
    (evalBody_ih : ∀ rest : BCont fn.parameters.reverse,
      ∃ c, BaseSteps (startOfSubject (DenSubject.braced fn.body calleeEnv) rest functions) c ∧
        DenTarget functions rest (.returned value : Outcome fn.result fn.parameters.reverse) c) :
    ∀ rest : BCont before,
      ∃ c, BaseSteps (startOfSubject
          (DenSubject.core (result := result) (.callDirect callee) env) rest functions) c ∧
        DenTarget functions rest (.normal (DenEnv.ofEnv env.toEnv) : Outcome result before) c := by
  intro rest
  let calleeRest : BCont before := restCont (BBlock.done : BBlock result before before) rest
  let rest' : BCont fn.parameters.reverse :=
    BCont.cons (.callReturnVoid env.toEnv calleeRest) calleeRest
  have hstart := callDirect_start_eq_braced (functions := functions) (result := result)
    callee env fn calleeEnv found bound rest
  change startOfSubject (DenSubject.core (result := result) (.callDirect callee) env) rest functions =
    startOfSubject (DenSubject.braced fn.body calleeEnv) rest' functions at hstart
  rcases evalBody_ih rest' with ⟨c, run, target⟩
  rcases (by simpa only [DenTarget] using target :
      ∃ env' : Umgebung fn.parameters.reverse,
        c = (seekReturn value env' functions rest').getD
          (mk env' BCont.nil (.done value) functions)) with ⟨env', hc⟩
  have hc' : c = mk env.toEnv calleeRest .running functions := by
    rw [hc]
    simp only [rest', seekReturn, Option.getD]
  let final : BaseConfig := mk env.toEnv rest .running functions
  refine ⟨final, ?_, ?_⟩
  · rw [hstart]
    refine run.trans ?_
    rw [hc']
    apply BaseStep.steps
    unfold BaseStep
    change baseStep (mk env.toEnv
      (restCont (BBlock.done : BBlock result before before) rest) .running functions) = some final
    unfold final
    unfold baseStep stepFrameTotal stepFrame stepBlock restCont
    rfl
  · unfold final
    simp only [DenTarget]
    congr

end Gabbro.Core.Base.Den

end
