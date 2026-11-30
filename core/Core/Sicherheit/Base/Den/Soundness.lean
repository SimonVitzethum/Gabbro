module

public import Core.Sicherheit.Base.Den.Determinism

@[expose] public section

namespace Gabbro.Core.Base.Den

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik
open Gabbro.Core.Base.Impl

/-- The empty statement's denotational outcome and its operational end configuration coincide. This
    is the base case of `impl_den`: the run needs two steps, one to advance past the statement and one
    to pop the block frame. -/
theorem Den.empty_sound {result : Option (Ty .value)} {scope : Scope}
    (env : Umgebung scope) (functions : List BFunction) :
    BaseStepsOfLength 2 (startOfStmt (.empty : BStmt result scope scope) env functions)
      (mk (scope := scope) env .nil .running functions) := by
  let mid : BaseConfig := mk (scope := scope) env
    (BCont.cons (BFrame.block (BBlock.done : BBlock result scope scope)) .nil) .running functions
  refine .tail (next := mid) ?step₁ ?rest
  · unfold BaseStep baseStep stepFrameTotal stepFrame stepBlock stepStmt startOfStmt
    rfl
  · refine .tail (next := mk (scope := scope) env .nil .running functions) ?step₂ .refl
    unfold BaseStep baseStep stepFrameTotal stepFrame stepBlock mid
    rfl

/-- Two counted deterministic runs from one configuration that both stop at a configuration with no
    successor end at the same configuration. The single-step function is deterministic, so a step
    mismatch is impossible; a run that stops early contradicts the other run's step; and equal
    successors let the induction continue. This is the operational uniqueness fact needed to turn
    two denotational soundness witnesses into one terminal configuration. -/
theorem BaseStepsOfLength.terminal_unique : ∀ {n₁ n₂ : Nat} {a b c : BaseConfig},
    BaseStepsOfLength n₁ a b → BaseStepsOfLength n₂ a c →
    baseStep b = none → baseStep c = none → b = c
  | 0, _, _, _, _, .refl, second, stoppedB, _ => by
      cases second with
      | refl => rfl
      | tail step _ =>
          unfold BaseStep at step
          rw [stoppedB] at step
          cases step
  | n₁ + 1, _, _, _, _, .tail step₁ rest₁, second, stoppedB, stoppedC => by
      cases second with
      | refl =>
          unfold BaseStep at step₁
          rw [stoppedC] at step₁
          cases step₁
      | tail step₂ rest₂ =>
          unfold BaseStep at step₁ step₂
          have nextEq := Option.some.inj (step₁.symm.trans step₂)
          cases nextEq
          exact BaseStepsOfLength.terminal_unique rest₁ rest₂ stoppedB stoppedC

/-- The interpreter form of terminal uniqueness: two fuel-limited runs that both return a
    configuration with no successor returned the same configuration. -/
theorem runSteps_terminal_unique {n₁ n₂ : Nat} {c c₁ c₂ : BaseConfig}
    (h₁ : runSteps n₁ c = some c₁) (h₂ : runSteps n₂ c = some c₂)
    (stopped₁ : baseStep c₁ = none) (stopped₂ : baseStep c₂ = none) : c₁ = c₂ :=
  BaseStepsOfLength.terminal_unique (runSteps_sound_length n₁ c c₁ h₁)
    (runSteps_sound_length n₂ c c₂ h₂) stopped₁ stopped₂

/-- The empty statement's final configuration reads back as its denotational outcome. -/
theorem Den.empty_sound_outcome {result : Option (Ty .value)} {scope : Scope}
    (env : Umgebung scope) (functions : List BFunction) :
    (Outcome.ofConfig (mk (scope := scope) env .nil .running functions) : Outcome result scope) =
      .normal (DenEnv.ofEnv env) := rfl

end Gabbro.Core.Base.Den

end
