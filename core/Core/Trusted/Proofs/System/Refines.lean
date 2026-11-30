module

public import Core.Trusted.Proofs.System.ToRef
public import Core.Trusted.Proofs.System.Group.CommonRef
public import Core.Trusted.Proofs.System.Group.Memory.Core
public import Core.Trusted.Properties
public import Core.Trusted.Properties2

/-
  The system-level refinement theorem of PERFECT-MODEL §2.7. One uniform obligation per group rule
  says that a firing rule either emits a reference step and moves the projection exactly as `Ref`
  does, or is invisible and leaves the projection unchanged. The run induction collects the visible
  steps into a `Ref` run; local core steps and error steps are invisible. Groups whose rule is still
  the closed `noRule` satisfy the obligation vacuously.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ref

/-- One rule either performs exactly the reference step its event names, or is invisible to `Ref`. -/
def GroupRuleRefinesAussage (rule : GroupRule) : Prop :=
  ∀ (s t : BaseSystem) (e : Option BaseEvent), rule s e t →
    (∃ step : Ref.Step, BaseEvent.toRefOpt e = some step ∧
      t.toRef = Ref.Step.apply s.toRef step) ∨
    (BaseEvent.toRefOpt e = none ∧ t.toRef = s.toRef)

/-- The premise bundle of the system refinement: every field of a rule record refines. -/
def GroupRulesRefinesAussage (rules : GroupRules) : Prop :=
  ∀ name : BName, GroupRuleRefinesAussage (rules.rule name)

/-- A rule split into a reference-step case and an error case refines. -/
theorem stepRuleCase_refines {α : Type} {P : BaseSystem → α → Prop} {step : α → Ref.Step}
    {rule : GroupRule} (h : Group.StepRuleCase P step rule) : GroupRuleRefinesAussage rule := by
  intro s t e hr
  rcases h s t e hr with ⟨p, _, htref, he, _⟩ | ⟨_, he, ht⟩
  · left
    refine ⟨step p, ?_, htref⟩
    rw [he]
    rfl
  · right
    rw [he]
    refine ⟨rfl, ?_⟩
    rw [ht]

/-- A rule split into a silent success case and an error case refines. -/
theorem silentRuleCase_refines {α : Type} {P : BaseSystem → α → Prop} {rule : GroupRule}
    (h : Group.SilentRuleCase P rule) : GroupRuleRefinesAussage rule := by
  intro s t e hr
  rcases h s t e hr with ⟨_, _, ht, he⟩ | ⟨_, he, ht⟩
  · right
    rw [he]
    refine ⟨rfl, ?_⟩
    rw [ht]
  · right
    rw [he]
    refine ⟨rfl, ?_⟩
    rw [ht]

/-- The closed rule refines because it never fires. -/
theorem noRule_refines : GroupRuleRefinesAussage noRule := by
  intro s t e h
  cases h

/-- A memory-group rule has one success step and one error step; both cases refine. -/
theorem memRule_refines (shape : Ref.Step → Prop) (prop : BaseSystem → Ref.Step → Prop)
    (kind : BaseSystem → Ref.Step → ErrorKind) :
    GroupRuleRefinesAussage (Memory.memRule shape prop kind) := by
  intro s t e hr
  rcases hr with ⟨st, hr⟩
  rcases hr with ⟨_, he, ht⟩ | ⟨_, he, ht⟩
  · left
    refine ⟨st, ?_, ?_⟩
    · rw [he]
      rfl
    · rw [ht]
      exact Memory.applyRefStep_toRef s st
  · right
    rw [he]
    refine ⟨rfl, ?_⟩
    rw [ht]

/-- A silent memory-group rule refines. -/
theorem memSilentRule_refines : GroupRuleRefinesAussage Memory.silentRule := by
  intro s t e hr
  rcases hr with ⟨he, ht⟩
  right
  rw [he]
  refine ⟨rfl, ?_⟩
  rw [ht]

/-- The scheduler gate: only a running context performs an effect; status transitions and
    a crash are not effects. The `activeOnly` guarantee follows from the step, not from the rules. -/
def ActiveGate (s : BaseSystem) (e : Option BaseEvent) : Prop :=
  ∀ r, BaseEvent.toRefOpt e = some r → Ref.activeOnlyAt s.toRef r

/-- A step uses a rule record when it came from a field of that record; a local core step uses none.
    An inductive predicate is used here so that the constructors, not a stuck matcher, expose the
    equality of the embedded record with the fixed record. -/
inductive SysStepUsesRules (rules : GroupRules) :
    ∀ {s t : BaseSystem} {e : Option BaseEvent}, SysStep s e t → Prop where
  | local (s t : BaseSystem) (c : Ref.Ctx) (cfg cfg' : BaseConfig)
      (source : s.contexts c = some cfg) (target : t.contexts c = some cfg')
      (step : BaseStep cfg cfg') (otherContexts : ∀ d, d ≠ c → t.contexts d = s.contexts d)
      (domain : t.domain = s.domain) (status : t.status = s.status)
      (shared : t.shared = s.shared) :
      SysStepUsesRules rules (SysStep.local s t c cfg cfg' source target step
        otherContexts domain status shared)
  | memStep {rs : GroupRules} (hrs : rs = rules) (name : BName) (s t : BaseSystem)
      (e : Option BaseEvent) (rule : rs.rule name s e t) (active : ActiveGate s e) :
      SysStepUsesRules rules (SysStep.memStep rs name s t e rule)
  | concStep {rs : GroupRules} (hrs : rs = rules) (name : BName) (s t : BaseSystem)
      (e : Option BaseEvent) (rule : rs.rule name s e t) (active : ActiveGate s e) :
      SysStepUsesRules rules (SysStep.concStep rs name s t e rule)
  | extStep {rs : GroupRules} (hrs : rs = rules) (name : BName) (s t : BaseSystem)
      (e : Option BaseEvent) (rule : rs.rule name s e t) (active : ActiveGate s e) :
      SysStepUsesRules rules (SysStep.extStep rs name s t e rule)
  | secStep {rs : GroupRules} (hrs : rs = rules) (name : BName) (s t : BaseSystem)
      (e : Option BaseEvent) (rule : rs.rule name s e t) (active : ActiveGate s e) :
      SysStepUsesRules rules (SysStep.secStep rs name s t e rule)
  | error (s t : BaseSystem) (kind : ErrorKind) {rs : GroupRules} (hrs : rs = rules)
      (name : BName) (rule : rs.rule name s (some (.error kind)) t) :
      SysStepUsesRules rules (SysStep.error s t kind rs name rule)

/-- Every step of a run uses one rule record. -/
inductive SysRunUsesRules (rules : GroupRules) :
    ∀ {s u : BaseSystem} {es : SysEvents}, SysRun s es u → Prop where
  | nil (s : BaseSystem) : SysRunUsesRules rules (SysRun.nil s)
  | cons {s t u : BaseSystem} {e : Option BaseEvent} {es : SysEvents}
      (step : SysStep s e t) (hstep : SysStepUsesRules rules step)
      (run : SysRun t es u) (hrun : SysRunUsesRules rules run) :
      SysRunUsesRules rules (SysRun.cons step run)

/-- One system step either emits exactly the reference step, or is invisible. -/
theorem sysStep_refines (rules : GroupRules) (hrefs : GroupRulesRefinesAussage rules)
    {s t : BaseSystem} {e : Option BaseEvent} (h : SysStep s e t)
    (huses : SysStepUsesRules rules h) :
    (∃ step : Ref.Step, BaseEvent.toRefOpt e = some step ∧
      t.toRef = Ref.Step.apply s.toRef step) ∨
    (BaseEvent.toRefOpt e = none ∧ t.toRef = s.toRef) := by
  cases huses with
  | «local» s t c cfg cfg' source target step otherContexts domain status shared =>
      right
      exact ⟨rfl, SysStep.local_toRef source target step otherContexts domain status shared⟩
  | memStep hrs name s t e rule _ =>
      rw [hrs] at rule
      exact hrefs name s t e rule
  | concStep hrs name s t e rule _ =>
      rw [hrs] at rule
      exact hrefs name s t e rule
  | extStep hrs name s t e rule _ =>
      rw [hrs] at rule
      exact hrefs name s t e rule
  | secStep hrs name s t e rule _ =>
      rw [hrs] at rule
      exact hrefs name s t e rule
  | error s t kind hrs name rule =>
      rw [hrs] at rule
      rcases hrefs name s t (some (.error kind)) rule with hgood | hinv
      · rcases hgood with ⟨step, he, _⟩
        simp only [BaseEvent.toRefOpt, errorToRef] at he
        cases he
      · exact Or.inr hinv

/-- Terminal projection of a system run after collecting its visible reference steps. -/
theorem impl_refines_ref (rules : GroupRules) (hrefs : GroupRulesRefinesAussage rules)
    {s u : BaseSystem} {es : SysEvents} {hrun : SysRun s es u}
    (huses : SysRunUsesRules rules hrun) :
    ∃ steps : Ref.Run, u.toRef = Ref.State.after s.toRef steps ∧ steps.length ≤ es.length := by
  induction huses with
  | nil s =>
      exact ⟨[], rfl, by simp only [List.length_nil, le_refl]⟩
  | @cons s t u e es step hstep run hrun ih =>
      rcases ih with ⟨steps, hfinal, hlen⟩
      rcases sysStep_refines rules hrefs step hstep with hgood | hinv
      · rcases hgood with ⟨st, _, htref⟩
        refine ⟨st :: steps, ?_, ?_⟩
        · simp only [Ref.State.after, List.foldl_cons]
          rw [← htref]
          simpa only [Ref.State.after] using hfinal
        · simpa only [List.length_cons] using Nat.succ_le_succ hlen
      · refine ⟨steps, ?_, ?_⟩
        · rw [hinv.2] at hfinal
          exact hfinal
        · exact Nat.le_trans hlen (Nat.le_succ _)

/-- A prefix of a run keeps the rule-record premise. -/
theorem sysRun_take_uses (rules : GroupRules) {s u : BaseSystem} {es : SysEvents}
    {hrun : SysRun s es u} (huses : SysRunUsesRules rules hrun) :
    ∀ k, k ≤ es.length → ∃ (sK : BaseSystem) (hrunK : SysRun s (es.take k) sK),
      SysRunUsesRules rules hrunK := by
  induction huses with
  | nil s =>
      intro k hk
      simp only [List.length_nil] at hk
      have hk0 : k = 0 := by omega
      subst k
      exact ⟨s, SysRun.nil s, SysRunUsesRules.nil s⟩
  | @cons s t u e es step hstep run hrun ih =>
      intro k hk
      simp only [List.length_cons] at hk
      cases k with
      | zero => exact ⟨s, SysRun.nil s, SysRunUsesRules.nil s⟩
      | succ k =>
          have hk' : k ≤ es.length := by omega
          rcases ih k hk' with ⟨sK, hrunK, husesK⟩
          refine ⟨sK, ?_, ?_⟩
          · change SysRun s (e :: es.take k) sK
            exact SysRun.cons step hrunK
          · exact SysRunUsesRules.cons step hstep hrunK husesK

/-- At every cut of a system run there is a reference run ending at the projected cut state. -/
theorem impl_refines_ref_cuts (rules : GroupRules) (hrefs : GroupRulesRefinesAussage rules)
    {s u : BaseSystem} {es : SysEvents} {hrun : SysRun s es u}
    (huses : SysRunUsesRules rules hrun) :
    ∀ k, k ≤ es.length → ∃ (sK : BaseSystem) (steps : Ref.Run),
      SysRun s (es.take k) sK ∧ sK.toRef = Ref.State.after s.toRef steps := by
  intro k hk
  rcases sysRun_take_uses rules huses k hk with ⟨sK, hrunK, husesK⟩
  rcases impl_refines_ref rules hrefs husesK with ⟨steps, htail, _⟩
  exact ⟨sK, steps, hrunK, htail⟩

end Gabbro.Core.Base.Impl
