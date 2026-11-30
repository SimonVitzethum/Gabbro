module

public import Core.Sicherheit.Base.Impl.System.RaceBudget

/-
  The initial premises of the race and budget consequences. A start state carries an empty event
  log and zero elapsed time; both hold for every state built from `BaseSystem.empty`, so the run
  conclusions for empty-starting runs need no separate initial premise. No witness runs a compiler:
  the race premise is proved from the shape of the empty list and the budget premise from `zero_le`.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ref

/-- The initial premise bundle: no recorded events and no elapsed time in any domain. -/
def SysInitAussage (s : BaseSystem) : Prop :=
  s.shared.events = [] ∧ ∀ d : Ref.Domain, s.shared.elapsed d = 0

/-- The empty system is a start state. -/
theorem baseSystem_empty_init (coreOf : Ref.Ctx → Nat) : SysInitAussage (BaseSystem.empty coreOf) := by
  unfold SysInitAussage BaseSystem.empty Shared.empty
  exact ⟨rfl, fun d => rfl⟩

/-- An empty event list has no race at any pair of indices. -/
theorem raceFree_of_events_nil (es : List Ref.Event) (h : es = []) : ∀ i j, ¬ Ref.Race es i j := by
  subst es
  intro i j hr
  rcases hr with ⟨a, b, ha, hb, hc, hw, h1, h2⟩
  simp only [List.getElem?_nil] at ha
  cases ha

/-- The projection of a start state is race free. -/
theorem sysInit_raceFree (s : BaseSystem) (h : SysInitAussage s) :
    ∀ i j, ¬ Ref.Race s.toRef.events i j := by
  apply raceFree_of_events_nil
  simp only [BaseSystem.toRef]
  exact h.1

/-- The projection of a start state satisfies every budget. -/
theorem sysInit_budget (budget : Ref.Domain → Option Nat) (s : BaseSystem)
    (h : SysInitAussage s) : ∀ d b, budget d = some b → s.toRef.elapsed d ≤ b := by
  intro d b hb
  simp only [BaseSystem.toRef]
  rw [h.2 d]
  exact Nat.zero_le b

/-- A run from a start state refines a race-free reference run. -/
def SystemRunRaceFreeFromInitAussage : Prop :=
  ∀ (rules : GroupRules), GroupRulesRefinesAussage rules →
    GroupRulesGuarantee raceStepProp rules →
    ∀ {s u : BaseSystem} {es : SysEvents} {hrun : SysRun s es u},
      SysRunUsesRules rules hrun → SysInitAussage s →
      ∃ steps : Ref.Run, u.toRef = Ref.State.after s.toRef steps ∧ Ref.RaceFree s.toRef steps

theorem systemRun_raceFree_fromInit : SystemRunRaceFreeFromInitAussage := by
  intro rules hrefs hg s u es hrun huses hinit
  exact systemRun_raceFree rules hrefs hg huses (sysInit_raceFree s hinit)

/-- A run from a start state refines a budget-respecting reference run. -/
def SystemRunBudgetsMetFromInitAussage : Prop :=
  ∀ (budget : Ref.Domain → Option Nat) (rules : GroupRules),
    GroupRulesRefinesAussage rules →
    GroupRulesGuarantee (budgetStepProp budget) rules →
    ∀ {s u : BaseSystem} {es : SysEvents} {hrun : SysRun s es u},
      SysRunUsesRules rules hrun → SysInitAussage s →
      ∃ steps : Ref.Run, u.toRef = Ref.State.after s.toRef steps ∧ Ref.BudgetsMet budget s.toRef steps

theorem systemRun_budgetsMet_fromInit : SystemRunBudgetsMetFromInitAussage := by
  intro budget rules hrefs hg s u es hrun huses hinit
  exact systemRun_budgetsMet budget rules hrefs hg huses (sysInit_budget budget s hinit)

/-- Joint satisfiability of the initial-premise bundle: a concrete start state exists. -/
def SysInitErfuellbarAussage : Prop := ∃ s : BaseSystem, SysInitAussage s

theorem sysInit_erfuellbar : SysInitErfuellbarAussage := by
  exact ⟨BaseSystem.empty (fun _ => 0), baseSystem_empty_init _⟩

/-- The pin root of the initial-premise discharge. -/
def RaceBudgetInitDischargeAussage : Prop :=
  SysInitErfuellbarAussage ∧ SystemRunRaceFreeFromInitAussage ∧ SystemRunBudgetsMetFromInitAussage

theorem raceBudgetInit_discharge : RaceBudgetInitDischargeAussage := by
  exact ⟨sysInit_erfuellbar, systemRun_raceFree_fromInit, systemRun_budgetsMet_fromInit⟩

end Gabbro.Core.Base.Impl
