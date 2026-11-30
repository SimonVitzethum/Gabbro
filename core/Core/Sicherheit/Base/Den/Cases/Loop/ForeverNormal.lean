module

public import Core.Sicherheit.Base.Den.SoundProof

@[expose] public section

namespace Gabbro.Core.Base.Den

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Base.Impl

/-- A normally completing `forever` body re-enters through the forever frame. That frame's step
    reproduces exactly the start configuration of the recursive loop derivation at the outer
    continuation, so the recursive induction hypothesis closes the case. -/
theorem denSound_foreverNormal {functions : List BFunction} {before : Scope}
    {result : Option (Ty .value)} (label : Option Identifier) (body : BBraced result before)
    (env envBody : DenEnv before) (outcome : Outcome result before)
    (evalBody : Den functions (DenSubject.braced body env) (.normal envBody))
    (ihBody : DenSound evalBody)
    (loop : Den functions (DenSubject.core (.forever label body) envBody) outcome)
    (ihLoop : DenSound loop) :
    DenSound (Den.foreverNormal (functions := functions) label body env envBody outcome
      evalBody loop) := by
  intro rest
  cases body with
  | braces block =>
      let innerRest : BCont before :=
        match label with
        | some l => BCont.cons (BFrame.foreverLoop (.braces block))
            (BCont.cons (BFrame.breakMark l env.toEnv)
              (BCont.cons (BFrame.block (BBlock.done : BBlock result before before)) rest))
        | none => BCont.cons (BFrame.foreverLoop (.braces block))
            (BCont.cons (BFrame.block (BBlock.done : BBlock result before before)) rest)
      have start :
          startOfSubject (DenSubject.core (.forever label (.braces block)) env) rest functions =
            startOfSubject (DenSubject.braced (.braces block) env) innerRest functions := by
        dsimp only [startOfSubject, stepCore, enterBraced, restCont, innerRest]
        cases label <;> rfl
      rcases ihBody innerRest with ⟨cBody, runBody, rfl⟩
      rcases ihLoop rest with ⟨cFinal, runFinal, targetFinal⟩
      refine ⟨cFinal, ?_, targetFinal⟩
      have stepReenter : BaseStep (mk envBody.toEnv innerRest .running functions)
          (startOfSubject (DenSubject.core (.forever label (.braces block)) envBody) rest functions) := by
        change baseStep (mk envBody.toEnv innerRest .running functions) =
          some (startOfSubject (DenSubject.core (.forever label (.braces block)) envBody) rest functions)
        dsimp only [baseStep, mk, stepFrameTotal, stepFrame, startOfSubject, stepCore,
          enterBraced, restCont, innerRest]
        cases label <;> rfl
      simpa only [← start] using runBody.trans ((BaseStep.steps stepReenter).trans runFinal)

end Gabbro.Core.Base.Den

end
