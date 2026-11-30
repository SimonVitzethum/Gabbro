module

public import Core.Sicherheit.Base.Den.SoundProof

@[expose] public section

namespace Gabbro.Core.Base.Den

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Base.Impl

/-- An abrupt `whileMeasure` body unwinds through the loop frame: the body runs below that frame,
    and `seekReturn`/`seekBreak` skip it, so the reached configuration already realises the
    propagated outcome at the outer continuation. The `caught` premise is needed only for a break
    outcome: an unmatched break halts with the trailing block frame still in its continuation,
    while `DenTarget` records the bare continuation in its fallback. -/
theorem denSound_whileAbrupt {functions : List BFunction} {before : Scope}
    {result : Option (Ty .value)} (condition : Expr before .bool) (measure : Measure before)
    (body : BBraced result before) (env : DenEnv before) (abrupt outcome : Outcome result before)
    (holds : exprBool env.toEnv condition = true)
    (evalBody : Den functions (DenSubject.braced body env) abrupt)
    (ihBody : ∀ rest : BCont before,
      ∃ c, BaseSteps (startOfSubject (DenSubject.braced body env) rest functions) c ∧
        DenTarget functions rest abrupt c) (prop : Outcome.propagate abrupt outcome) :
    ∀ rest : BCont before,
      (∀ (label : Identifier) (pack : EnvPack), abrupt = .broke label pack →
        (seekBreak label functions rest).isSome = true) →
      ∃ c, BaseSteps (startOfSubject
        (DenSubject.core (.whileMeasure condition measure body) env) rest functions) c ∧
        DenTarget functions rest outcome c := by
  intro rest caught
  cases body with
  | braces block =>
      let loopRest : BCont (DenSubject.braced (.braces block) env).scope :=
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
            simp only [DenTarget] at targetBody
            rcases targetBody with ⟨envS, hc⟩
            refine ⟨envS, ?_⟩
            rw [hc]
            simp only [loopRest, seekReturn]
            rfl
        | broke label pack =>
            have sbSome : (seekBreak label functions rest).isSome = true := caught label pack rfl
            rcases Option.isSome_iff_exists.mp sbSome with ⟨next, hnext⟩
            have hnextLoop : seekBreak label functions loopRest = some next := by
              simpa only [loopRest, seekBreak] using hnext
            simp only [DenTarget] at targetBody
            rcases targetBody with ⟨envS, hc⟩
            refine ⟨envS, ?_⟩
            rw [hc]
            simpa only [hnextLoop, hnext, Option.getD]
        | error kind =>
            simpa only [DenTarget] using targetBody

end Gabbro.Core.Base.Den

end
