module

public import Core.Sicherheit.Base.LoopRun.BodyProjection
public import Core.Sicherheit.Base.LoopRun.BodyStep

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik

/-! Run-level preservation of the active-loop invariant. The step-level obligation is the only place
    where a loop frame is exposed at the head; the run-level theorem threads the per-step exposure
    evidence through an arbitrary run. -/

/-- Every step of a run that exposes a loop frame at the head satisfies that frame's invariant. -/
def ExposedLoopInv (invs : (l : LoopSite) → LoopInv l) (x y : BaseConfig) : Prop :=
  ∀ {result : Option (Ty .value)} (condition : Expr y.scope .bool)
    (measure : Measure y.scope) (body : BBraced result y.scope) (remaining : Nat)
    (outer : BCont y.scope),
    y.rest = BCont.cons (BFrame.loop condition measure body remaining) outer →
    invs (.while condition measure body) y.env

/-- Run-level preservation from per-step exposure evidence. -/
def ActiveLoopsInvRunExposedAussage : Prop :=
  ∀ (invs : (l : LoopSite) → LoopInv l) (functions : List BFunction) {c target : BaseConfig},
    BaseSteps c target →
    ActiveLoopsInv invs c →
    (∀ {x y : BaseConfig}, BaseStep x y → ExposedLoopInv invs x y) →
    ActiveLoopsInv invs target

theorem activeLoopsInv_run_of_exposed : ActiveLoopsInvRunExposedAussage := by
  intro invs functions c target run hstart hexposed
  induction run with
  | refl => exact hstart
  | tail step rest ih =>
      apply ih
      · exact activeLoopsInv_step invs step hstart (hexposed step)
      · exact hexposed

/-- The premise bundle of the run-level theorem is jointly satisfiable. -/
def ActiveLoopsInvRunExposedPremisesAussage : Prop :=
  ∃ (invs : (l : LoopSite) → LoopInv l) (functions : List BFunction) (c : BaseConfig),
    ActiveLoopsInv invs c ∧
    (∀ {x y : BaseConfig}, BaseStep x y → ExposedLoopInv invs x y)

theorem activeLoopsInvRunExposed_erfuellbar : ActiveLoopsInvRunExposedPremisesAussage := by
  refine ⟨fun _ _ => True, [], mk leereUmgebung BCont.nil .running [], ?_, ?_⟩
  · simp only [ActiveLoopsInv, mk]
  · intro x y _ condition measure body remaining outer hrest
    trivial

end Gabbro.Core.Base.Impl

end
