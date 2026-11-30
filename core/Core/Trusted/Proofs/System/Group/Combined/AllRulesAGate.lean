module

public import Core.Trusted.Proofs.Ref.SimulationProofs
public import Core.Trusted.Proofs.System.Simulates
public import Core.Trusted.Proofs.System.Group.Combined.AllRulesRefines
public import Core.Trusted.Properties2

/-
  Being active over the combined rules. No rule premise mentions the scheduler, so the property
  cannot hold on rule level; instead every rule-using step carries the scheduler gate `ActiveGate`,
  which is exactly the step property. The run consequence therefore needs no rule premise beyond
  refinement.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ref

/-- Every rule-using step satisfies the scheduler gate, hence being active. -/
theorem rulesStep_activeOnly (rules : GroupRules) :
    VisibleSteps (RulesStep rules) BaseEvent.toRefOpt BaseSystem.toRef Ref.activeOnlyAt := by
  intro s e t hstep r he
  rcases hstep with ⟨sysStep, huses⟩
  cases huses with
  | «local» s t c cfg cfg' source target step otherContexts domain status shared =>
      simp only [BaseEvent.toRefOpt] at he
      cases he
  | memStep hrs name s t e rule active =>
      exact active r he
  | concStep hrs name s t e rule active =>
      exact active r he
  | extStep hrs name s t e rule active =>
      exact active r he
  | secStep hrs name s t e rule active =>
      exact active r he
  | error s t kind hrs name rule =>
      simp only [BaseEvent.toRefOpt, BaseEvent.toRef, errorToRef] at he
      cases he

/-- A run over the combined rules refines an active-only reference run. -/
def SystemRunActiveOnlyAllRulesAussage : Prop :=
  ∀ {s u : BaseSystem} {es : SysEvents} {hrun : SysRun s es u},
    SysRunUsesRules allRules hrun →
    ∃ steps : Ref.Run, u.toRef = Ref.State.after s.toRef steps ∧ Ref.ActiveOnly s.toRef steps

theorem systemRun_activeOnly_allRules : SystemRunActiveOnlyAllRulesAussage := by
  intro s u es hrun huses
  have hs := simulates_allSteps (rulesStep_simulates allRules allRules_refines)
    (rulesStep_activeOnly allRules) (sysRun_reaches allRules huses)
  simpa only [Ref.ActiveOnly] using hs

end Gabbro.Core.Base.Impl
