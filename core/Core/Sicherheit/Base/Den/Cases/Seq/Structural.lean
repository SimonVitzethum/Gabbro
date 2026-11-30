module

public import Core.Sicherheit.Base.Den.Sound

@[expose] public section

namespace Gabbro.Core.Base.Den

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Base.Impl

/-- The empty statement advances past itself and then pops its block frame. -/
theorem denSound_empty {functions : List BFunction} {result : Option (Ty .value)} {scope : Scope}
    (env : DenEnv scope) : DenSound (Den.empty (functions := functions) (result := result) env) := by
  intro rest
  let mid : BaseConfig := mk env.toEnv
    (BCont.cons (BFrame.block (BBlock.done : BBlock result scope scope)) rest)
    .running functions
  let final : BaseConfig := mk env.toEnv rest .running functions
  refine ⟨final, ?_, ?_⟩
  · refine .tail (next := mid) ?s1 (.tail (next := final) ?s2 .refl)
    · unfold BaseStep baseStep stepFrameTotal stepFrame stepBlock stepStmt advance startOfSubject mid
      rfl
    · unfold BaseStep baseStep stepFrameTotal stepFrame stepBlock mid final
      rfl
  · unfold final
    simp only [DenTarget, Outcome.top]
    rfl

/-- A statement wrapping a core form reaches its subject's start configuration in one deterministic
    step, so the induction hypothesis for the core derivation applies unchanged afterwards. -/
theorem denSound_core {functions : List BFunction} {result : Option (Ty .value)}
    {before after : Scope} (form : BCore result before after)
    (env : DenEnv before) (outcome : Outcome result after)
    (eval : Den functions (DenSubject.core form env) outcome)
    (ih : DenSound eval) : DenSound (Den.core (functions := functions) form env outcome eval) := by
  intro rest
  rcases ih rest with ⟨c, run, target⟩
  refine ⟨c, ?_, target⟩
  refine BaseStep.steps_trans ?step run
  unfold BaseStep baseStep stepFrameTotal stepFrame stepBlock stepStmt startOfSubject
  rfl

/-- A finished block pops its own frame in one deterministic step and leaves the written
    continuation in the environment the denotational outcome carries. -/
theorem denSound_done {functions : List BFunction} {result : Option (Ty .value)} {scope : Scope}
    (env : DenEnv scope) : DenSound (Den.done (functions := functions) (result := result) env) := by
  intro rest
  let final : BaseConfig := mk env.toEnv rest .running functions
  refine ⟨final, ?_, ?_⟩
  · refine .tail (next := final) ?step .refl
    unfold BaseStep baseStep stepFrameTotal stepFrame stepBlock startOfSubject
    unfold final
    rfl
  · unfold final
    simp only [DenTarget, Outcome.top]
    rfl

end Gabbro.Core.Base.Den

end
