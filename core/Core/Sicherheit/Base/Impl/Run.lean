module

public import Core.Sicherheit.Base.Impl.Step

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ast

/-- A fuel-limited deterministic interpreter: at most `n` successor steps from `c`. It is the
    executable counterpart of the step relation; the kernel never reduces a whole long run at
    once, only one small step per rewrite. -/
def runSteps : Nat → BaseConfig → Option BaseConfig
  | 0, c => some c
  | n + 1, c =>
      match baseStep c with
      | none => none
      | some next => runSteps n next

/-- Zero or more deterministic steps. -/
inductive BaseSteps : BaseConfig → BaseConfig → Prop where
  | refl : BaseSteps c c
  | tail : BaseStep c next → BaseSteps next target → BaseSteps c target

/-- A run of a written length: the length is a Prop index, never a computable witness. -/
inductive BaseStepsOfLength : Nat → BaseConfig → BaseConfig → Prop where
  | refl : BaseStepsOfLength 0 c c
  | tail : BaseStep c next → BaseStepsOfLength n next target →
      BaseStepsOfLength (n + 1) c target

/-- Forget the length of a counted run. -/
theorem BaseStepsOfLength.toSteps {n : Nat} {source target : BaseConfig}
    (run : BaseStepsOfLength n source target) : BaseSteps source target := by
  induction run with
  | refl => exact .refl
  | tail step rest ih => exact .tail step ih

/-- Transitivity of the step relation. -/
theorem BaseSteps.trans {a b c : BaseConfig} (left : BaseSteps a b) (right : BaseSteps b c) :
    BaseSteps a c := by
  induction left with
  | refl => exact right
  | tail step rest ih => exact .tail step (ih right)

/-- Soundness of the interpreter: a fuel-limited run that returns a configuration corresponds to
    a reflexive-transitive chain of single deterministic steps. -/
theorem runSteps_sound : ∀ (n : Nat) (c target : BaseConfig),
    runSteps n c = some target → BaseSteps c target
  | 0, c, target, run => by
      change some c = some target at run
      cases run
      exact .refl
  | n + 1, c, target, run => by
      cases stepped : baseStep c with
      | none =>
          simp only [runSteps, stepped] at run
          cases run
      | some next =>
          have recursed : runSteps n next = some target := by
            simpa only [runSteps, stepped] using run
          exact .tail stepped (runSteps_sound n next target recursed)

/-- The counted version of interpreter soundness. -/
theorem runSteps_sound_length : ∀ (n : Nat) (c target : BaseConfig),
    runSteps n c = some target → BaseStepsOfLength n c target
  | 0, c, target, run => by
      change some c = some target at run
      cases run
      exact .refl
  | n + 1, c, target, run => by
      cases stepped : baseStep c with
      | none =>
          simp only [runSteps, stepped] at run
          cases run
      | some next =>
          have recursed : runSteps n next = some target := by
            simpa only [runSteps, stepped] using run
          exact .tail stepped (runSteps_sound_length n next target recursed)

/-- Prepend one deterministic step to an interpreter run. -/
theorem runSteps_succ_of_step {c next target : BaseConfig} {n : Nat}
    (step : BaseStep c next) (rest : runSteps n next = some target) :
    runSteps (n + 1) c = some target := by
  unfold runSteps
  change baseStep c = some next at step
  rw [step]
  exact rest

/-- One interpreter step unfolds through the deterministic step function. -/
theorem runSteps_one (c next : BaseConfig) (step : BaseStep c next) :
    runSteps 1 c = some next := by
  exact runSteps_succ_of_step step rfl

end Gabbro.Core.Base.Impl
