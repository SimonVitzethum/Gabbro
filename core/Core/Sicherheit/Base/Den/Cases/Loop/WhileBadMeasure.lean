module

public import Core.Sicherheit.Base.Den.SoundProof

@[expose] public section

namespace Gabbro.Core.Base.Den

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Base.Impl

/-- A non-descending `whileMeasure` iteration whose guard still holds at the body's exit halts at
    the invalid-value reason. The extra guard premise is required because the machine re-tests the
    guard at the loop frame. -/
theorem denSound_whileBadMeasure {functions : List BFunction} {before : Scope}
    {result : Option (Ty .value)} (condition : Expr before .bool) (measure : Measure before)
    (body : BBraced result before) (env envBody : DenEnv before)
    (holds : exprBool env.toEnv condition = true)
    (evalBody : Den functions (DenSubject.braced body env) (.normal envBody))
    (ihBody : DenSound evalBody)
    (bad : ¬ measureValue envBody.toEnv measure < measureValue env.toEnv measure)
    (still : exprBool envBody.toEnv condition = true) :
    DenSound (Den.whileBadMeasure (functions := functions) condition measure body env envBody
      holds evalBody bad) := by
  intro rest
  cases body with
  | braces block =>
      let loopRest : BCont before :=
        BCont.cons (BFrame.loop condition measure (.braces block) (measureValue env.toEnv measure))
          (BCont.cons (BFrame.block (BBlock.done : BBlock result before before)) rest)
      have start :
          startOfSubject (DenSubject.core (.whileMeasure condition measure (.braces block)) env)
              rest functions =
            startOfSubject (DenSubject.braced (.braces block) env) loopRest functions := by
        unfold startOfSubject
        simp only [stepCore, holds, Bool.not_true, if_false, advance, enterBraced, restCont]
        rfl
      rcases ihBody loopRest with ⟨cBody, runBody, rfl⟩
      let halted : BaseConfig :=
        mk envBody.toEnv (BCont.cons (BFrame.block (BBlock.done : BBlock result before before)) rest)
          (.held .ungueltigerWert) functions
      have stepHalt : BaseStep (mk envBody.toEnv loopRest .running functions) halted := by
        change baseStep (mk envBody.toEnv loopRest .running functions) = some halted
        have hge : measureValue envBody.toEnv measure >= measureValue env.toEnv measure := by omega
        simp only [baseStep, mk, stepFrameTotal, stepFrame, loopRest, halted, still,
          Bool.not_true, Bool.false_eq_true, hge, if_false, if_true, halt, Option.getD]
      refine ⟨halted, ?_, ?_⟩
      · rw [start]
        exact runBody.trans (BaseStep.steps stepHalt)
      · simp only [DenTarget, Outcome.top, halted, mk, baseStep]
        constructor <;> trivial

end Gabbro.Core.Base.Den

end
