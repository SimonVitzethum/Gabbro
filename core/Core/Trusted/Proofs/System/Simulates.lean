module

public import Core.Trusted.Proofs.System.Refines
public import Core.Trusted.Simulation
public import Core.Trusted.Properties

/-
  The bridge from one rule record to the generic simulation notion of `Ref`. A step of a rule-using
  system either emits exactly the reference step its rule allows or is invisible; this is exactly
  `Simulates`. Adding a property premise gives `VisibleSteps`. The run induction then becomes the
  generic `Reaches` of the system's rule-using steps, so every guarantee follows from the generic
  theorems of `Simulation` instead of a second induction over system runs.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ref

/-- Every visible step of a rule satisfies the reference property `P`. -/
def GroupRuleGuarantee (P : Ref.State → Ref.Step → Prop) (rule : GroupRule) : Prop :=
  ∀ (s t : BaseSystem) (e : Option BaseEvent), rule s e t →
    match BaseEvent.toRefOpt e with
    | some step => P s.toRef step
    | none => True

/-- The property premise over every field of a rule record. -/
def GroupRulesGuarantee (P : Ref.State → Ref.Step → Prop) (rules : GroupRules) : Prop :=
  ∀ name : BName, GroupRuleGuarantee P (rules.rule name)

/-- A step carries the property of the reference step it emits. -/
theorem sysStep_guarantee (rules : GroupRules) (hrefs : GroupRulesRefinesAussage rules)
    {P : Ref.State → Ref.Step → Prop} (hg : GroupRulesGuarantee P rules)
    {s t : BaseSystem} {e : Option BaseEvent} (hstep : SysStep s e t)
    (huses : SysStepUsesRules rules hstep) :
    (∃ step : Ref.Step, BaseEvent.toRefOpt e = some step ∧
      t.toRef = Ref.Step.apply s.toRef step ∧ P s.toRef step) ∨
    (BaseEvent.toRefOpt e = none ∧ t.toRef = s.toRef) := by
  cases huses with
  | «local» s t c cfg cfg' source target step otherContexts domain status shared =>
      right
      exact ⟨rfl, SysStep.local_toRef source target step otherContexts domain status shared⟩
  | memStep hrs name s t e rule _ =>
      rw [hrs] at rule
      rcases hrefs name s t e rule with ⟨st, he, htref⟩ | hinv
      · left
        have hp := hg name s t e rule
        rw [he] at hp
        exact ⟨st, he, htref, hp⟩
      · right
        exact hinv
  | concStep hrs name s t e rule _ =>
      rw [hrs] at rule
      rcases hrefs name s t e rule with ⟨st, he, htref⟩ | hinv
      · left
        have hp := hg name s t e rule
        rw [he] at hp
        exact ⟨st, he, htref, hp⟩
      · right
        exact hinv
  | extStep hrs name s t e rule _ =>
      rw [hrs] at rule
      rcases hrefs name s t e rule with ⟨st, he, htref⟩ | hinv
      · left
        have hp := hg name s t e rule
        rw [he] at hp
        exact ⟨st, he, htref, hp⟩
      · right
        exact hinv
  | secStep hrs name s t e rule _ =>
      rw [hrs] at rule
      rcases hrefs name s t e rule with ⟨st, he, htref⟩ | hinv
      · left
        have hp := hg name s t e rule
        rw [he] at hp
        exact ⟨st, he, htref, hp⟩
      · right
        exact hinv
  | error s t kind hrs name rule =>
      rw [hrs] at rule
      rcases hrefs name s t (some (.error kind)) rule with hgood | hinv
      · rcases hgood with ⟨step, he, _⟩
        simp only [BaseEvent.toRefOpt, errorToRef] at he
        cases he
      · right
        exact hinv

/-- A system step of a rule record, exposed as a step of the generic simulation. -/
def RulesStep (rules : GroupRules) (s : BaseSystem) (e : Option BaseEvent) (t : BaseSystem) : Prop :=
  ∃ h : SysStep s e t, SysStepUsesRules rules h

/-- The rule-using steps of a system run form a finite `Reaches` run. -/
theorem sysRun_reaches (rules : GroupRules) {s u : BaseSystem} {es : SysEvents} {hrun : SysRun s es u}
    (huses : SysRunUsesRules rules hrun) : Reaches (RulesStep rules) s u := by
  induction huses with
  | nil s =>
      exact Reaches.refl s
  | @cons s t u e es step hstep run hrun ih =>
      exact Reaches.cons e ⟨step, hstep⟩ ih

/-- A rule-using step simulates `Ref`: it either emits exactly its reference step or is invisible. -/
theorem rulesStep_simulates (rules : GroupRules) (hrefs : GroupRulesRefinesAussage rules) :
    Simulates (RulesStep rules) BaseEvent.toRefOpt BaseSystem.toRef := by
  refine ⟨?_⟩
  intro s e t ⟨hstep, huses⟩
  exact sysStep_refines rules hrefs hstep huses

/-- Every visible rule-using step carries the reference property; an error step is invisible. -/
theorem rulesStep_visible {P : Ref.State → Ref.Step → Prop} (hg : GroupRulesGuarantee P rules)
    (hrefs : GroupRulesRefinesAussage rules) :
    VisibleSteps (RulesStep rules) BaseEvent.toRefOpt BaseSystem.toRef P := by
  intro s e t ⟨hstep, huses⟩ r he
  rcases sysStep_guarantee rules hrefs hg hstep huses with ⟨st, he', _, hp⟩ | ⟨he', _⟩
  · rw [he] at he'
    cases he'
    exact hp
  · rw [he] at he'
    cases he'

end Gabbro.Core.Base.Impl
