module

public import Core.Sicherheit.Base.Impl.System.Refines
public import Core.Sicherheit.Base.Impl.System.Group.Aussagen
public import Core.Sicherheit.Ref.Properties

/-
  Consequences of `impl_refines_ref` for the guarantees of PERFECT-MODEL §2.2. Each trace guarantee
  is obtained from one premise over the group rules: only steps that fire carry the property, and
  invisible steps carry none. Groups still at `noRule` contribute nothing, so an unproved group is a
  named premise and not a hidden assumption.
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
  | memStep hrs name s t e rule =>
      rw [hrs] at rule
      rcases hrefs name s t e rule with ⟨st, he, htref⟩ | hinv
      · left
        have hp := hg name s t e rule
        rw [he] at hp
        exact ⟨st, he, htref, hp⟩
      · right
        exact hinv
  | concStep hrs name s t e rule =>
      rw [hrs] at rule
      rcases hrefs name s t e rule with ⟨st, he, htref⟩ | hinv
      · left
        have hp := hg name s t e rule
        rw [he] at hp
        exact ⟨st, he, htref, hp⟩
      · right
        exact hinv
  | extStep hrs name s t e rule =>
      rw [hrs] at rule
      rcases hrefs name s t e rule with ⟨st, he, htref⟩ | hinv
      · left
        have hp := hg name s t e rule
        rw [he] at hp
        exact ⟨st, he, htref, hp⟩
      · right
        exact hinv
  | secStep hrs name s t e rule =>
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

/-- The run collects a reference run every step of which satisfies `P` before the step. -/
theorem sysRun_allSteps (rules : GroupRules) (hrefs : GroupRulesRefinesAussage rules)
    {P : Ref.State → Ref.Step → Prop} (hg : GroupRulesGuarantee P rules)
    {s u : BaseSystem} {es : SysEvents} {hrun : SysRun s es u}
    (huses : SysRunUsesRules rules hrun) :
    ∃ steps : Ref.Run, u.toRef = Ref.State.after s.toRef steps ∧
      Ref.AllSteps s.toRef steps P := by
  induction huses with
  | nil s =>
      refine ⟨[], rfl, ?_⟩
      intro k st h
      simp only [List.getElem?_nil] at h
      cases h
  | @cons s t u e es step hstep run hrun ih =>
      rcases ih with ⟨steps, hfinal, hall⟩
      rcases sysStep_guarantee rules hrefs hg step hstep with hgood | hinv
      · rcases hgood with ⟨st, _, htref, hp⟩
        refine ⟨st :: steps, ?_, ?_⟩
        · simp only [Ref.State.after, List.foldl_cons]
          rw [← htref]
          simpa only [Ref.State.after] using hfinal
        · intro k st' hk
          cases k with
          | zero =>
              simp only [List.getElem?_cons_zero] at hk
              injection hk with hst'
              subst st'
              simpa only [List.take_zero, Ref.State.after, List.foldl_nil] using hp
          | succ k =>
              have hk' : steps[k]? = some st' := by
                simpa only [List.getElem?_cons_succ] using hk
              have hprev := hall k st' hk'
              simpa only [List.take, Ref.State.after, List.foldl_cons, htref] using hprev
      · refine ⟨steps, ?_, ?_⟩
        · rw [hinv.2] at hfinal
          exact hfinal
        · rw [← hinv.2]
          exact hall

/-- A system run refines a reference run satisfying `MemorySafe`. -/
def SystemRunMemorySafeAussage : Prop :=
  ∀ (rules : GroupRules), GroupRulesRefinesAussage rules →
    GroupRulesGuarantee Ref.memorySafeAt rules →
    ∀ {s u : BaseSystem} {es : SysEvents} {hrun : SysRun s es u},
      SysRunUsesRules rules hrun →
      ∃ steps : Ref.Run, u.toRef = Ref.State.after s.toRef steps ∧ Ref.MemorySafe s.toRef steps

theorem systemRun_memorySafe : SystemRunMemorySafeAussage := by
  intro rules hrefs hg s u es hrun huses
  simpa only [Ref.MemorySafe] using sysRun_allSteps rules hrefs hg huses

/-- A system run refines a reference run satisfying `ToctouFree`. -/
def SystemRunToctouFreeAussage : Prop :=
  ∀ (rules : GroupRules), GroupRulesRefinesAussage rules →
    GroupRulesGuarantee Ref.toctouFreeAt rules →
    ∀ {s u : BaseSystem} {es : SysEvents} {hrun : SysRun s es u},
      SysRunUsesRules rules hrun →
      ∃ steps : Ref.Run, u.toRef = Ref.State.after s.toRef steps ∧ Ref.ToctouFree s.toRef steps

theorem systemRun_toctouFree : SystemRunToctouFreeAussage := by
  intro rules hrefs hg s u es hrun huses
  simpa only [Ref.ToctouFree] using sysRun_allSteps rules hrefs hg huses

/-- A system run refines a reference run satisfying `LeakFree`. -/
def SystemRunLeakFreeAussage : Prop :=
  ∀ (rules : GroupRules), GroupRulesRefinesAussage rules →
    GroupRulesGuarantee Ref.leakFreeAt rules →
    ∀ {s u : BaseSystem} {es : SysEvents} {hrun : SysRun s es u},
      SysRunUsesRules rules hrun →
      ∃ steps : Ref.Run, u.toRef = Ref.State.after s.toRef steps ∧ Ref.LeakFree s.toRef steps

theorem systemRun_leakFree : SystemRunLeakFreeAussage := by
  intro rules hrefs hg s u es hrun huses
  simpa only [Ref.LeakFree] using sysRun_allSteps rules hrefs hg huses

/-- A system run refines a reference run satisfying `NoDownFlow`. -/
def SystemRunNoDownFlowAussage : Prop :=
  ∀ (rules : GroupRules), GroupRulesRefinesAussage rules →
    GroupRulesGuarantee Ref.noDownFlowAt rules →
    ∀ {s u : BaseSystem} {es : SysEvents} {hrun : SysRun s es u},
      SysRunUsesRules rules hrun →
      ∃ steps : Ref.Run, u.toRef = Ref.State.after s.toRef steps ∧ Ref.NoDownFlow s.toRef steps

theorem systemRun_noDownFlow : SystemRunNoDownFlowAussage := by
  intro rules hrefs hg s u es hrun huses
  simpa only [Ref.NoDownFlow] using sysRun_allSteps rules hrefs hg huses

/-- A system run refines a reference run satisfying `CryptoHygienic`. -/
def SystemRunCryptoHygienicAussage : Prop :=
  ∀ (rules : GroupRules), GroupRulesRefinesAussage rules →
    GroupRulesGuarantee Ref.cryptoHygienicAt rules →
    ∀ {s u : BaseSystem} {es : SysEvents} {hrun : SysRun s es u},
      SysRunUsesRules rules hrun →
      ∃ steps : Ref.Run, u.toRef = Ref.State.after s.toRef steps ∧ Ref.CryptoHygienic s.toRef steps

theorem systemRun_cryptoHygienic : SystemRunCryptoHygienicAussage := by
  intro rules hrefs hg s u es hrun huses
  simpa only [Ref.CryptoHygienic] using sysRun_allSteps rules hrefs hg huses

/-- A system run refines a reference run satisfying `Erasure`. -/
def SystemRunErasureAussage : Prop :=
  ∀ (rules : GroupRules), GroupRulesRefinesAussage rules →
    GroupRulesGuarantee Ref.erasureAt rules →
    ∀ {s u : BaseSystem} {es : SysEvents} {hrun : SysRun s es u},
      SysRunUsesRules rules hrun →
      ∃ steps : Ref.Run, u.toRef = Ref.State.after s.toRef steps ∧ Ref.Erasure s.toRef steps

theorem systemRun_erasure : SystemRunErasureAussage := by
  intro rules hrefs hg s u es hrun huses
  simpa only [Ref.Erasure] using sysRun_allSteps rules hrefs hg huses

/-- A system run refines a reference run satisfying `Confinement`. -/
def SystemRunConfinementAussage : Prop :=
  ∀ (rules : GroupRules), GroupRulesRefinesAussage rules →
    GroupRulesGuarantee Ref.confinementAt rules →
    ∀ {s u : BaseSystem} {es : SysEvents} {hrun : SysRun s es u},
      SysRunUsesRules rules hrun →
      ∃ steps : Ref.Run, u.toRef = Ref.State.after s.toRef steps ∧ Ref.Confinement s.toRef steps

theorem systemRun_confinement : SystemRunConfinementAussage := by
  intro rules hrefs hg s u es hrun huses
  simpa only [Ref.Confinement] using sysRun_allSteps rules hrefs hg huses

end Gabbro.Core.Base.Impl
