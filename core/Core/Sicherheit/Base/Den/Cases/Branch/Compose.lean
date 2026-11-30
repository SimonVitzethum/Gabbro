module

public import Core.Sicherheit.Base.Den.SoundProof

@[expose] public section

namespace Gabbro.Core.Base.Den

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Base.Impl

/-- Advance a topped target through the trailing done block of a core form. Only a normal completion
     performs a machine step; errors and returns already have frame-independent targets, and a break
     is normalised to an overflow error by `Outcome.top`. -/
theorem DenTarget.top_popDone {functions : List BFunction} {scope : Scope}
    {result : Option (Ty .value)} (out : Outcome result scope)
    (rest : BCont scope) {c : BaseConfig}
    (target : DenTarget functions
      (BCont.cons (BFrame.block (BBlock.done : BBlock result scope scope)) rest) (Outcome.top out) c) :
    ∃ c', BaseSteps c c' ∧ DenTarget functions rest (Outcome.top out) c' := by
  cases out with
  | broke label pack =>
      exact ⟨c, .refl, by simpa only [Outcome.top, DenTarget] using target⟩
  | normal env' =>
      have hc : c = mk env'.toEnv
          (BCont.cons (BFrame.block (BBlock.done : BBlock result scope scope)) rest)
          .running functions := by
        simpa only [Outcome.top, DenTarget] using target
      subst c
      refine ⟨mk env'.toEnv rest .running functions, ?_, ?_⟩
      · apply BaseStep.steps
        unfold BaseStep baseStep stepFrameTotal stepFrame stepBlock
        rfl
      · simp only [DenTarget]
  | error kind =>
      exact ⟨c, .refl, by simpa only [Outcome.top, DenTarget] using target⟩
  | returned value =>
      refine ⟨c, .refl, ?_⟩
      rcases (by simpa only [Outcome.top, DenTarget] using target :
        ∃ env : Umgebung scope,
          c = (seekReturn value env functions
            (BCont.cons (BFrame.block (BBlock.done : BBlock result scope scope)) rest)).getD
              (mk env BCont.nil (.done value) functions)) with ⟨env, hc⟩
      exact ⟨env, by simpa only [seekReturn] using hc⟩

/-- Advance a topped inner target through a scope-exit frame and the trailing done block. A normal
     completion performs both steps and its environment shrinks to the outer scope; an error, a
     return or a break passes through both frames and is topped at the outer scope. -/
theorem DenTarget.top_shrinkFrame {functions : List BFunction} {result : Option (Ty .value)}
    {before after : Scope} (bindings : List Binding) (identity : after = bindings ++ before)
    (rest : BCont before) (inner : Outcome result after) {c : BaseConfig}
    (target : DenTarget functions
      (BCont.cons (BFrame.braced bindings identity)
        (BCont.cons (BFrame.block (BBlock.done : BBlock result before before)) rest)) (Outcome.top inner) c) :
    ∃ c', BaseSteps c c' ∧ DenTarget functions rest (Outcome.top (Outcome.shrink bindings identity inner)) c' := by
  cases inner with
  | broke label pack =>
      exact ⟨c, .refl, by
        simpa only [Outcome.top, Outcome.shrink, DenTarget] using target⟩
  | normal envInner =>
      have hc : c = mk envInner.toEnv
          (BCont.cons (BFrame.braced bindings identity)
            (BCont.cons (BFrame.block (BBlock.done : BBlock result before before)) rest))
          .running functions := by
        simpa only [Outcome.top, DenTarget] using target
      subst c
      let innerEnv : Umgebung before :=
        Umgebung.schrumpfe bindings (transportEnv identity envInner.toEnv)
      let mid : BaseConfig := mk innerEnv
        (BCont.cons (BFrame.block (BBlock.done : BBlock result before before)) rest) .running functions
      let final : BaseConfig := mk innerEnv rest .running functions
      refine ⟨final, ?_, ?_⟩
      · refine .tail (next := mid) ?first (.tail (next := final) ?second .refl)
        · unfold BaseStep baseStep stepFrameTotal stepFrame mid innerEnv
          rfl
        · unfold BaseStep baseStep stepFrameTotal stepFrame stepBlock mid final
          rfl
      · simp only [Outcome.top, Outcome.shrink, DenTarget, final]
  | error kind =>
      exact ⟨c, .refl, by
        simpa only [Outcome.top, Outcome.shrink, DenTarget] using target⟩
  | returned value =>
      refine ⟨c, .refl, ?_⟩
      rcases (by simpa only [Outcome.top, DenTarget] using target :
        ∃ env : Umgebung after,
          c = (seekReturn value env functions
            (BCont.cons (BFrame.braced bindings identity)
              (BCont.cons (BFrame.block (BBlock.done : BBlock result before before)) rest))).getD
                (mk env BCont.nil (.done value) functions)) with ⟨env, hc⟩
      refine ⟨Umgebung.schrumpfe bindings (transportEnv identity env), ?_⟩
      simpa only [Outcome.top, Outcome.shrink, seekReturn] using hc

end Gabbro.Core.Base.Den

end
