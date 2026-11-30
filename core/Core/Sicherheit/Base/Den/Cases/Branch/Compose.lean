module

public import Core.Sicherheit.Base.Den.SoundProof

@[expose] public section

namespace Gabbro.Core.Base.Den

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Base.Impl

/-- The default of an option that already wraps a default is the wrapped default. -/
theorem Option.getD_match_some {α : Type} (o : Option α) (default' chosen : α) :
    (match o with | some next => some next | none => some chosen).getD default' =
      match o with | some next => next | none => chosen := by
  cases o <;> rfl

/-- The expanded form of the previous equation, used when `getD` has already been unfolded. -/
theorem Option.match_some_match {α : Type} (o : Option α) (default' chosen : α) :
    (match (match o with | some next => some next | none => some chosen) with
      | some next => next | none => default') =
      match o with | some next => next | none => chosen := by
  cases o <;> rfl

/-- Starting a braced subject is entering its block below a scope-exit frame. -/
theorem startOfSubject_braced {functions : List BFunction} {result : Option (Ty .value)}
    {before after : Scope} (block : BBlock result before after) (env : DenEnv before)
    (rest : BCont before) :
    startOfSubject (DenSubject.braced (.braces block) env) rest functions =
      mk env.toEnv
        (BCont.cons (BFrame.block block)
          (BCont.cons (BFrame.braced (BBlock.bindings block) (BBlock.bindings_append block)) rest))
        .running functions := by
  rfl

/-- Denotational soundness with the top-level normalisation of abrupt breaks: running the subject's
     operational counterpart below any continuation reaches a configuration realising the topped
     denotational outcome. -/
def DenSoundTop {functions : List BFunction} {subject : DenSubject}
    {out : Outcome subject.result subject.scope} (_ : Den functions subject out) : Prop :=
  ∀ rest : BCont subject.scope,
    ∃ c, BaseSteps (startOfSubject subject rest functions) c ∧ DenTarget functions rest (Outcome.top out) c

/-- Advance a topped target through a trailing done block of a core form. Only a normal completion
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
      · simp only [DenTarget, Outcome.top]
  | error kind =>
      exact ⟨c, .refl, by simpa only [Outcome.top, DenTarget] using target⟩
  | returned value =>
      refine ⟨c, .refl, ?_⟩
      rcases (by simpa only [Outcome.top, DenTarget] using target :
        ∃ pack : EnvPack,
          c = (seekReturn value pack.env functions
            (BCont.cons (BFrame.block (BBlock.done : BBlock result scope scope)) rest)).getD
              (mk pack.env BCont.nil (.done value) functions)) with ⟨pack, hc⟩
      exact ⟨pack, by simpa only [seekReturn] using hc⟩

/-- Advance a topped inner target through a scope-exit frame and the trailing done block. A normal
     completion performs both steps and its environment shrinks to the outer scope; an error, a
     return or a break passes through both frames and is topped at the outer scope. -/
theorem DenTarget.top_shrinkFrame {functions : List BFunction} {result : Option (Ty .value)}
    {before after : Scope} (bindings : List Binding) (identity : after = bindings ++ before)
    (rest : BCont before) (inner : Outcome result after) {c : BaseConfig}
    (hret : ¬ ∃ value, inner = .returned value)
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
        congr
  | error kind =>
      exact ⟨c, .refl, by
        simpa only [Outcome.top, Outcome.shrink, DenTarget] using target⟩
  | returned value =>
      exact (hret ⟨value, rfl⟩).elim

/-- A returned inner target passes through one scope-exit frame unchanged, as a variant arm does. -/
theorem DenTarget.top_bracedFrame_returned {functions : List BFunction} {result : Option (Ty .value)}
    {before after : Scope} (bindings : List Binding) (identity : after = bindings ++ before)
    (rest : BCont before) (value : Option DenValue) {c : BaseConfig}
    (target : DenTarget functions (BCont.cons (BFrame.braced bindings identity) rest)
      (Outcome.top (.returned value : Outcome result after)) c) :
    ∃ c', BaseSteps c c' ∧
      DenTarget functions rest (Outcome.top (.returned value : Outcome result before)) c' := by
  refine ⟨c, .refl, ?_⟩
  simp only [Outcome.top, DenTarget] at target ⊢
  rcases target with ⟨pack, hc⟩
  refine ⟨pack, ?_⟩
  rw [hc]
  simp only [seekReturn]

/-- A returned inner target passes through a scope-exit frame and a trailing done block unchanged:
     the return search skips both frames, and the witness is already scope-erased. -/
theorem DenTarget.top_shrinkFrame_returned {functions : List BFunction} {result : Option (Ty .value)}
    {before after : Scope} (bindings : List Binding) (identity : after = bindings ++ before)
    (rest : BCont before) (value : Option DenValue) {c : BaseConfig}
    (target : DenTarget functions
      (BCont.cons (BFrame.braced bindings identity)
        (BCont.cons (BFrame.block (BBlock.done : BBlock result before before)) rest))
      (Outcome.top (.returned value : Outcome result after)) c) :
    ∃ c', BaseSteps c c' ∧
      DenTarget functions rest (Outcome.top (.returned value : Outcome result before)) c' := by
  refine ⟨c, .refl, ?_⟩
  simp only [Outcome.top, DenTarget] at target ⊢
  rcases target with ⟨pack, hc⟩
  refine ⟨pack, ?_⟩
  rw [hc]
  simp only [seekReturn]

/-- Advance a topped inner target through a scope-exit frame without a trailing done block, as a
     variant-arm branch does. The normal completion takes one step; abrupt and erroneous outcomes
     pass through. A returned outcome needs a call frame in the continuation to erase the inner
     scope from the witness environment, so it is excluded here. -/
theorem DenTarget.top_bracedFrame {functions : List BFunction} {result : Option (Ty .value)}
    {before after : Scope} (bindings : List Binding) (identity : after = bindings ++ before)
    (rest : BCont before) (inner : Outcome result after) {c : BaseConfig}
    (hret : ¬ ∃ value, inner = .returned value)
    (target : DenTarget functions (BCont.cons (BFrame.braced bindings identity) rest) (Outcome.top inner) c) :
    ∃ c', BaseSteps c c' ∧ DenTarget functions rest (Outcome.top (Outcome.shrink bindings identity inner)) c' := by
  cases inner with
  | broke label pack =>
      exact ⟨c, .refl, by simpa only [Outcome.top, Outcome.shrink, DenTarget] using target⟩
  | normal envInner =>
      have hc : c = mk envInner.toEnv
          (BCont.cons (BFrame.braced bindings identity) rest) .running functions := by
        simpa only [Outcome.top, DenTarget] using target
      subst c
      let outerEnv : Umgebung before :=
        Umgebung.schrumpfe bindings (transportEnv identity envInner.toEnv)
      refine ⟨mk outerEnv rest .running functions, ?_, ?_⟩
      · apply BaseStep.steps
        unfold BaseStep baseStep stepFrameTotal stepFrame outerEnv
        rfl
      · simp only [Outcome.top, Outcome.shrink, DenTarget]
        congr
  | error kind =>
      exact ⟨c, .refl, by simpa only [Outcome.top, Outcome.shrink, DenTarget] using target⟩
  | returned value =>
      exact (hret ⟨value, rfl⟩).elim

end Gabbro.Core.Base.Den

end
