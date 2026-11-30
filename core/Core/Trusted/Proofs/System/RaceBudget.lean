module

public import Core.Trusted.Proofs.System.Simulates
public import Core.Trusted.Simulation
public import Core.Trusted.Proofs.Ref.SimulationProofs

/-
  The two properties that compare states rather than single steps: race freedom is a predicate on
  the final event list, and budgets are a predicate on every prefix. Both are obtained from the
  generic theorems of `Simulation`, with one explicit premise about the initial state. The step
  premises are the reference properties of `Simulation`, used directly on the projection.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ref

/-- A system run refines a reference run satisfying `RaceFree`. -/
def SystemRunRaceFreeAussage : Prop :=
  ∀ (rules : GroupRules), GroupRulesRefinesAussage rules →
    GroupRulesGuarantee raceStepProp rules →
    ∀ {s u : BaseSystem} {es : SysEvents} {hrun : SysRun s es u},
      SysRunUsesRules rules hrun →
      (∀ i j, ¬ Ref.Race s.toRef.events i j) →
      ∃ steps : Ref.Run, u.toRef = Ref.State.after s.toRef steps ∧ Ref.RaceFree s.toRef steps

theorem systemRun_raceFree : SystemRunRaceFreeAussage := by
  intro rules hrefs hg s u es hrun huses hinit
  exact simulates_raceFree (rulesStep_simulates rules hrefs)
    (rulesStep_visible (P := raceStepProp) hg hrefs) (sysRun_reaches rules huses) hinit

/-- A system run refines a reference run satisfying `BudgetsMet`. -/
def SystemRunBudgetsMetAussage : Prop :=
  ∀ (budget : Ref.Domain → Option Nat) (rules : GroupRules),
    GroupRulesRefinesAussage rules →
    GroupRulesGuarantee (budgetStepProp budget) rules →
    ∀ {s u : BaseSystem} {es : SysEvents} {hrun : SysRun s es u},
      SysRunUsesRules rules hrun →
      (∀ d b, budget d = some b → s.toRef.elapsed d ≤ b) →
      ∃ steps : Ref.Run, u.toRef = Ref.State.after s.toRef steps ∧ Ref.BudgetsMet budget s.toRef steps

theorem systemRun_budgetsMet : SystemRunBudgetsMetAussage := by
  intro budget rules hrefs hg s u es hrun huses hinit
  exact simulates_budgetsMet budget (rulesStep_simulates rules hrefs)
    (rulesStep_visible (P := budgetStepProp budget) hg hrefs) (sysRun_reaches rules huses) hinit

end Gabbro.Core.Base.Impl
