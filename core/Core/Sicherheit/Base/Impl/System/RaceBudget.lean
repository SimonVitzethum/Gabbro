module

public import Core.Sicherheit.Base.Impl.System.Safety

/-
  The two properties that compare states rather than single steps: race freedom is a predicate on
  the final event list, and budgets are a predicate on every prefix. Both are obtained from the
  same step premise as the trace guarantees, with one explicit premise about the initial state.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ref

/-- A step is race-free when the event list it produces has no race. -/
def raceStepProp (s : Ref.State) (step : Ref.Step) : Prop :=
  ∀ i j, ¬ Ref.Race (Ref.Step.apply s step).events i j

/-- The duration charged by a step never lowers any domain's elapsed time. -/
theorem elapsed_step_le (s : Ref.State) (step : Ref.Step) (d : Ref.Domain) :
    s.elapsed d ≤ (Ref.Step.apply s step).elapsed d := by
  cases step <;> simp only [Ref.Step.apply, Ref.State.charge, Ref.upd] <;>
    first | exact le_rfl | (split_ifs with h <;> first | (subst d; omega) | exact le_rfl)

/-- Elapsed time grows along every prefix of a reference run. -/
theorem elapsed_prefix_le (s : Ref.State) (steps : Ref.Run) (d : Ref.Domain) :
    ∀ k, s.elapsed d ≤ (Ref.State.after s (steps.take k)).elapsed d := by
  induction steps generalizing s with
  | nil =>
      intro k
      simp only [List.take_nil, Ref.State.after, List.foldl_nil]
      exact le_rfl
  | cons st rest ih =>
      intro k
      cases k with
      | zero =>
          simp only [List.take_zero, Ref.State.after, List.foldl_nil]
          exact le_rfl
      | succ k =>
          simp only [List.take, Ref.State.after, List.foldl_cons]
          exact Nat.le_trans (elapsed_step_le s st d) (ih (Ref.Step.apply s st) k)

/-- A system run refines a reference run satisfying `RaceFree`. -/
def SystemRunRaceFreeAussage : Prop :=
  ∀ (rules : GroupRules), GroupRulesRefinesAussage rules →
    GroupRulesGuarantee raceStepProp rules →
    ∀ {s u : BaseSystem} {es : SysEvents} {hrun : SysRun s es u},
      SysRunUsesRules rules hrun →
      (∀ i j, ¬ Ref.Race s.toRef.events i j) →
      ∃ steps : Ref.Run, u.toRef = Ref.State.after s.toRef steps ∧ Ref.RaceFree s.toRef steps

theorem systemRun_raceFree : SystemRunRaceFreeAussage := by
  intro rules hrefs hg s u es hrun huses
  induction huses with
  | nil s =>
      intro hinit
      exact ⟨[], rfl, by simpa only [Ref.RaceFree, Ref.State.after, List.foldl_nil] using hinit⟩
  | @cons s t u e es step hstep run hrun ih =>
      intro hinit
      have htInit : ∀ i j, ¬ Ref.Race t.toRef.events i j := by
        rcases sysStep_guarantee rules hrefs hg step hstep with hgood | hinv
        · rcases hgood with ⟨st, _, htref, hp⟩
          intro i j
          have h := hp i j
          rwa [← htref] at h
        · intro i j
          rw [hinv.2]
          exact hinit i j
      rcases ih htInit with ⟨steps, hfinal, hrf⟩
      rcases sysStep_refines rules hrefs step hstep with hgood | hinv
      · rcases hgood with ⟨st, _, htref⟩
        refine ⟨st :: steps, ?_, ?_⟩
        · simpa only [Ref.State.after, List.foldl_cons, htref] using hfinal
        · intro i j
          have h := hrf i j
          simpa only [Ref.State.after, List.foldl_cons, htref] using h
      · refine ⟨steps, ?_, ?_⟩
        · rw [hinv.2] at hfinal
          exact hfinal
        · intro i j
          have h := hrf i j
          rwa [hinv.2] at h

/-- The budget bound of every step, on the state before the step. -/
def budgetStepProp (budget : Ref.Domain → Option Nat) (s : Ref.State) (step : Ref.Step) : Prop :=
  ∀ d b, budget d = some b → (Ref.Step.apply s step).elapsed d ≤ b

/-- The final projected state of a run respects a budget when every step and the start do. -/
theorem sysRun_budgetFinal (rules : GroupRules) (hrefs : GroupRulesRefinesAussage rules)
    (budget : Ref.Domain → Option Nat) (hg : GroupRulesGuarantee (budgetStepProp budget) rules)
    {s u : BaseSystem} {es : SysEvents} {hrun : SysRun s es u}
    (huses : SysRunUsesRules rules hrun) :
    (∀ d b, budget d = some b → s.toRef.elapsed d ≤ b) →
    ∀ d b, budget d = some b → u.toRef.elapsed d ≤ b := by
  induction huses with
  | nil s => intro hinit; exact hinit
  | @cons s t u e es step hstep run hrun ih =>
      intro hinit d b hb
      have htInit : ∀ d b, budget d = some b → t.toRef.elapsed d ≤ b := by
        intro d' b' hb'
        rcases sysStep_guarantee rules hrefs hg step hstep with hgood | hinv
        · rcases hgood with ⟨st, _, htref, hp⟩
          have h := hp d' b' hb'
          rwa [← htref] at h
        · rw [hinv.2]
          exact hinit d' b' hb'
      exact ih htInit d b hb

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
  rcases impl_refines_ref rules hrefs huses with ⟨steps, hfinal, _⟩
  refine ⟨steps, hfinal, ?_⟩
  intro k d b hb
  have hdecomp : (s.toRef.after (steps.take k)).after (steps.drop k) = s.toRef.after steps := by
    calc
      (s.toRef.after (steps.take k)).after (steps.drop k)
          = List.foldl Ref.Step.apply s.toRef (steps.take k ++ steps.drop k) := by
              simp only [Ref.State.after, List.foldl_append]
      _ = s.toRef.after steps := by rw [List.take_append_drop]; rfl
  have hmono : (s.toRef.after (steps.take k)).elapsed d ≤ (s.toRef.after steps).elapsed d := by
    rw [← hdecomp]
    simpa only [List.take_length] using
      (elapsed_prefix_le (s.toRef.after (steps.take k)) (steps.drop k) d (steps.drop k).length)
  exact Nat.le_trans hmono (by
    rw [← hfinal]
    exact sysRun_budgetFinal rules hrefs budget hg huses hinit d b hb)

end Gabbro.Core.Base.Impl
