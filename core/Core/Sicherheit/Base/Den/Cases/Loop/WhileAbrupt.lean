module

public import Core.Sicherheit.Base.Den.SoundProof

@[expose] public section

namespace Gabbro.Core.Base.Den

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Base.Impl

/-- An abrupt `whileMeasure` body unwinds through the loop frame: the body runs below that frame,
    and `seekReturn`/`seekBreak` skip it, so the reached configuration already realises the
    propagated outcome at the outer continuation. -/
theorem denSound_whileAbrupt {functions : List BFunction} {before : Scope}
    {result : Option (Ty .value)} (condition : Expr before .bool) (measure : Measure before)
    (body : BBraced result before) (env : DenEnv before) (abrupt outcome : Outcome result before)
    (holds : exprBool env.toEnv condition = true)
    (evalBody : Den functions (DenSubject.braced body env) abrupt)
    (ihBody : DenSound evalBody) (prop : Outcome.propagate abrupt outcome) :
    DenSound (Den.whileAbrupt (functions := functions) condition measure body env abrupt outcome
      holds evalBody prop) := by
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
      refine ⟨cBody, ?_, ?_⟩
      · rw [start]
        exact runBody
      · cases prop with
        | returned value =>
            rcases (by simpa only [DenTarget] using targetBody :
              ∃ envS : Umgebung before,
                cBody = (seekReturn value envS functions loopRest).getD
                  (mk envS BCont.nil (.done value) functions)) with ⟨envS, hc⟩
            refine ⟨envS, ?_⟩
            rw [hc]
            simp only [loopRest, seekReturn]
        | broke label pack =>
            rcases (by simpa only [DenTarget] using targetBody :
              ∃ envS : Umgebung before,
                cBody = (seekBreak label functions loopRest).getD
                  (halt envS loopRest functions (.ueberlauf (some label)))) with ⟨envS, hc⟩
            refine ⟨envS, ?_⟩
            rw [hc]
            simp only [loopRest, seekBreak, halt]
        | error kind =>
            simpa only [DenTarget] using targetBody

end Gabbro.Core.Base.Den

end
