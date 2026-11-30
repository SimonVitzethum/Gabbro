module

public import Core.Sicherheit.Base.Den.Cases.Loop.Marks
public import Core.Sicherheit.Base.Den.SoundProof

@[expose] public section

namespace Gabbro.Core.Base.Den

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Base.Impl

/-- A break below a continuation with no break mark reaches the top-level overflow error. This is
     the `Den.break` soundness case under the topped motive; a continuation that does contain a mark
     is excluded because the machine resumes at that mark instead of halting. -/
theorem denSound_break {functions : List BFunction} {result : Option (Ty .value)}
    {before : Scope} (label : Identifier) (env : DenEnv before)
    (rest : BCont before) (noMark : HasNoBreakMark rest) :
    ∃ c, BaseSteps (startOfSubject (DenSubject.core (BCore.break (result := result) label) env) rest functions) c ∧
      DenTarget functions rest
        (Outcome.top ((.broke label ⟨env.toEnv⟩) : Outcome result before)) c := by
  let cont : BCont before :=
    BCont.cons (BFrame.block (BBlock.done : BBlock result before before)) rest
  let held : BaseConfig := mk env.toEnv cont (.held (.ueberlauf (some label))) functions
  have hseek : seekBreak label functions
      (BCont.cons (BFrame.block (BBlock.done : BBlock result before before)) rest) = none := by
    simpa only [seekBreak] using
      (seekBreak_eq_none_of_hasNoBreakMark (functions := functions) label noMark)
  have hstart : startOfSubject (DenSubject.core (BCore.break (result := result) label) env)
      rest functions = held := by
    change Option.getD
      (stepCore env.toEnv functions (BCore.break (result := result) label)
        (BBlock.done : BBlock result before before) rest)
      (mk env.toEnv BCont.nil .running functions) = held
    simp only [stepCore, hseek, Option.getD, restCont, halt, held, cont, mk]
  refine ⟨held, ?_, ?_⟩
  · rw [hstart]
    exact .refl
  · unfold held DenTarget Outcome.top
    constructor <;> rfl

end Gabbro.Core.Base.Den

end
