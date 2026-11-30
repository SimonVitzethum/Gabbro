module

public import Core.Sicherheit.Base.Den.SoundProof

@[expose] public section

namespace Gabbro.Core.Base.Den

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Base.Impl

/-- Advancing a target through the trailing done block of a core form: a configuration that realises
     an outcome below a done-block frame reaches one that realises it below the frame's continuation.
     Only a normal completion performs a step; abrupt and erroneous outcomes already have targets
     independent of that frame, because both searches skip block frames. -/
theorem DenTarget.popDone {functions : List BFunction} {scope : Scope}
    {result : Option (Ty .value)} {out : Outcome result scope}
    (rest : BCont scope) {c : BaseConfig}
    (target : DenTarget functions
      (BCont.cons (BFrame.block (BBlock.done : BBlock result scope scope)) rest) out c) :
    ∃ c', BaseSteps c c' ∧ DenTarget functions rest out c' := by
  cases out with
  | normal env' =>
      have hc : c = mk env'.toEnv
          (BCont.cons (BFrame.block (BBlock.done : BBlock result scope scope)) rest)
          .running functions := by
        simpa only [DenTarget] using target
      subst c
      refine ⟨mk env'.toEnv rest .running functions, ?_, ?_⟩
      · apply BaseStep.steps
        unfold BaseStep baseStep stepFrameTotal stepFrame stepBlock
        rfl
      · simp only [DenTarget]
        congr
  | error kind =>
      exact ⟨c, .refl, by simpa only [DenTarget] using target⟩
  | returned value =>
      refine ⟨c, .refl, ?_⟩
      rcases (by simpa only [DenTarget] using target :
        ∃ env : Umgebung scope,
          c = (seekReturn value env functions
            (BCont.cons (BFrame.block (BBlock.done : BBlock result scope scope)) rest)).getD
              (mk env BCont.nil (.done value) functions)) with ⟨env, hc⟩
      exact ⟨env, by simpa only [seekReturn] using hc⟩
  | broke label pack =>
      refine ⟨c, .refl, ?_⟩
      rcases (by simpa only [DenTarget] using target :
        ∃ env : Umgebung scope,
          c = (seekBreak label functions
            (BCont.cons (BFrame.block (BBlock.done : BBlock result scope scope)) rest)).getD
              (halt env rest functions (.ueberlauf (some label)))) with ⟨env, hc⟩
      exact ⟨env, by simpa only [seekBreak] using hc⟩

/-- Advancing a target through the scope-exit frame of a binding branch and the trailing done block:
     a configuration realising an inner outcome below both frames reaches one that realises the
     shrunken outcome below the outer continuation. A normal completion performs both machine steps;
     abrupt and erroneous outcomes pass through both frames unchanged. -/
theorem DenTarget.shrinkFrame {functions : List BFunction} {result : Option (Ty .value)}
    {before after : Scope} (bindings : List Binding) (identity : after = bindings ++ before)
    (rest : BCont before) {inner : Outcome result after} {c : BaseConfig}
    (target : DenTarget functions
      (BCont.cons (BFrame.braced bindings identity)
        (BCont.cons (BFrame.block (BBlock.done : BBlock result before before)) rest)) inner c) :
    ∃ c', BaseSteps c c' ∧ DenTarget functions rest (Outcome.shrink bindings identity inner) c' := by
  cases inner with
  | normal envInner =>
      have hc : c = mk envInner.toEnv
          (BCont.cons (BFrame.braced bindings identity)
            (BCont.cons (BFrame.block (BBlock.done : BBlock result before before)) rest))
          .running functions := by
        simpa only [DenTarget] using target
      subst c
      let innerEnv : Umgebung before :=
        Umgebung.schrumpfe bindings (transportEnv identity envInner.toEnv)
      refine ⟨mk innerEnv rest .running functions, ?_, ?_⟩
      · refine BaseSteps.trans ?first ?second
        · apply BaseStep.steps
          unfold BaseStep baseStep stepFrameTotal stepFrame
          unfold innerEnv
          rfl
        · apply BaseStep.steps
          unfold BaseStep baseStep stepFrameTotal stepFrame stepBlock
          rfl
      · simp only [DenTarget, Outcome.shrink]
        congr
  | error kind =>
      exact ⟨c, .refl, by simpa only [DenTarget, Outcome.shrink] using target⟩
  | returned value =>
      refine ⟨c, .refl, ?_⟩
      rcases (by simpa only [DenTarget] using target :
        ∃ env : Umgebung after,
          c = (seekReturn value env functions
            (BCont.cons (BFrame.braced bindings identity)
              (BCont.cons (BFrame.block (BBlock.done : BBlock result before before)) rest))).getD
                (mk env BCont.nil (.done value) functions)) with ⟨env, hc⟩
      refine ⟨env, ?_⟩
      simpa only [DenTarget, Outcome.shrink, seekReturn] using hc
  | broke label pack =>
      refine ⟨c, .refl, ?_⟩
      rcases (by simpa only [DenTarget] using target :
        ∃ env : Umgebung after,
          c = (seekBreak label functions
            (BCont.cons (BFrame.braced bindings identity)
              (BCont.cons (BFrame.block (BBlock.done : BBlock result before before)) rest))).getD
                (halt env rest functions (.ueberlauf (some label)))) with ⟨env, hc⟩
      refine ⟨env, ?_⟩
      simpa only [DenTarget, Outcome.shrink, seekBreak] using hc

end Gabbro.Core.Base.Den

end
