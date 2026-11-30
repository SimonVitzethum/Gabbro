module

public import Core.Sicherheit.Base.Den.SoundProof

@[expose] public section

namespace Gabbro.Core.Base.Den

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Base.Impl

/-- A descending `whileMeasure` iteration. The body runs below the loop frame; that frame then
    either re-enters the body or pops itself, and in both cases the machine reaches exactly the
    start configuration of the recursive loop derivation at the outer continuation. -/
theorem denSound_whileNormal {functions : List BFunction} {before : Scope}
    {result : Option (Ty .value)} (condition : Expr before .bool) (measure : Measure before)
    (body : BBraced result before) (env envBody : DenEnv before) (outcome : Outcome result before)
    (holds : exprBool env.toEnv condition = true)
    (evalBody : Den functions (DenSubject.braced body env) (.normal envBody))
    (ihBody : DenSound evalBody)
    (descent : measureValue envBody.toEnv measure < measureValue env.toEnv measure)
    (loop : Den functions (DenSubject.core (.whileMeasure condition measure body) envBody) outcome)
    (ihLoop : DenSound loop) :
    DenSound (Den.whileNormal (functions := functions) condition measure body env envBody
      outcome holds evalBody descent loop) := by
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
      rcases ihBody loopRest with ⟨cBody, runBody, targetBody⟩
      have cBodyEq : cBody = mk envBody.toEnv loopRest .running functions := by
        simpa only [DenTarget] using targetBody
      subst cBody
      rcases ihLoop rest with ⟨cFinal, runFinal, targetFinal⟩
      refine ⟨cFinal, ?_, targetFinal⟩
      rw [start]
      by_cases here : exprBool envBody.toEnv condition = true
      · have stepReenter : BaseStep (mk envBody.toEnv loopRest .running functions)
            (startOfSubject
              (DenSubject.core (.whileMeasure condition measure (.braces block)) envBody)
              rest functions) := by
          change baseStep (mk envBody.toEnv loopRest .running functions) =
            some (startOfSubject
              (DenSubject.core (.whileMeasure condition measure (.braces block)) envBody)
              rest functions)
          unfold baseStep stepFrameTotal stepFrame startOfSubject
          simp only [here, Bool.not_true, if_false]
          have hge : ¬ measureValue envBody.toEnv measure >= measureValue env.toEnv measure := by omega
          simp only [hge, if_false, enterBraced, restCont]
          rfl
        exact runBody.trans ((BaseStep.steps stepReenter).trans runFinal)
      · have hereFalse : exprBool envBody.toEnv condition = false := by
          cases h : exprBool envBody.toEnv condition <;> simp_all
        have stepPop : BaseStep (mk envBody.toEnv loopRest .running functions)
            (startOfSubject
              (DenSubject.core (.whileMeasure condition measure (.braces block)) envBody)
              rest functions) := by
          change baseStep (mk envBody.toEnv loopRest .running functions) =
            some (startOfSubject
              (DenSubject.core (.whileMeasure condition measure (.braces block)) envBody)
              rest functions)
          unfold baseStep stepFrameTotal stepFrame startOfSubject
          simp only [hereFalse, Bool.not_false, if_true, advance, restCont]
          rfl
        exact runBody.trans ((BaseStep.steps stepPop).trans runFinal)

end Gabbro.Core.Base.Den

end
