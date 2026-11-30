module

public import Core.Sicherheit.Base.Den.SoundProof

@[expose] public section

namespace Gabbro.Core.Base.Den

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Base.Impl

/-- A break matching the label of a `forever` loop is consumed by its break mark: the machine
    restores the environment captured at loop entry and resumes the outer continuation after
    popping the trailing done block. -/
theorem denSound_foreverBreak {functions : List BFunction} {before : Scope}
    {result : Option (Ty .value)} (label : Identifier) (body : BBraced result before)
    (env : DenEnv before) (pack : EnvPack)
    (evalBody : Den functions (DenSubject.braced body env) ((.broke label pack) : Outcome result before))
    (ihBody : ∀ rest : BCont before,
      ∃ c, BaseSteps (startOfSubject (DenSubject.braced body env) rest functions) c ∧
        DenTarget functions rest ((.broke label pack) : Outcome result before) c) :
    DenSound (Den.foreverBreak (functions := functions) label body env pack evalBody) := by
  intro rest
  cases body with
  | braces block =>
      let innerRest : BCont (DenSubject.braced (.braces block) env).scope := BCont.cons (BFrame.foreverLoop (.braces block))
        (BCont.cons (BFrame.breakMark label env.toEnv)
          (BCont.cons (BFrame.block (BBlock.done : BBlock result before before)) rest))
      have start :
          startOfSubject (DenSubject.core (.forever (some label) (.braces block)) env) rest functions =
            startOfSubject (DenSubject.braced (.braces block) env) innerRest functions := by
        dsimp only [startOfSubject, stepCore, enterBraced, restCont, innerRest]
        rfl
      have seek : seekBreak label functions innerRest =
          some (mk env.toEnv (BCont.cons (BFrame.block (BBlock.done : BBlock result before before)) rest)
            .running functions) := by
        simp only [innerRest, seekBreak, beq_self_eq_true, if_true]
        rfl
      rcases ihBody innerRest with ⟨cBody, runBody, targetBody⟩
      simp only [DenTarget] at targetBody
      rcases targetBody with ⟨envS, hc⟩
      have cBodyEq : cBody =
          mk env.toEnv (BCont.cons (BFrame.block (BBlock.done : BBlock result before before)) rest)
            .running functions := by
        rw [hc]
        rw [seek]
        simp only [Option.getD]
      rw [cBodyEq] at runBody
      refine ⟨mk env.toEnv rest .running functions, ?_, ?_⟩
      · have tailRun : BaseSteps (startOfSubject (DenSubject.braced (.braces block) env)
            innerRest functions)
            (mk env.toEnv (BCont.cons (BFrame.block (BBlock.done : BBlock result before before)) rest)
              .running functions) := runBody
        have step : BaseStep
            (mk env.toEnv (BCont.cons (BFrame.block (BBlock.done : BBlock result before before)) rest)
              .running functions)
            (mk env.toEnv rest .running functions) := by
          change baseStep (mk env.toEnv
            (BCont.cons (BFrame.block (BBlock.done : BBlock result before before)) rest) .running functions) =
            some (mk env.toEnv rest .running functions)
          simp only [baseStep, mk, stepFrameTotal, stepFrame, stepBlock, Option.getD]
        simpa only [← start] using tailRun.trans (BaseStep.steps step)
      · simp only [DenTarget]
        rfl

end Gabbro.Core.Base.Den

end
