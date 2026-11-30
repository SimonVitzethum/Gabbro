module

public import Core.Sicherheit.Base.Impl.System.Group.External.Common

/-
  Output channels. `emit` is a `Ref.Step.send` with `released = false`: its label must fit the
  channel and an answer that authorises it must still be newest. `release` is the declared
  declassification of a live object: a `send` with `released = true`, so the no-down-flow guarantee
  holds by declaration, and a missing or freed handle is the release error of §3.5.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

/-- A send may rest on an outside answer only while that answer is newest. -/
def emitPre (s : BaseSystem) (c : Ref.Ctx) (authBy : Option Ref.Msg) : Prop :=
  hasContext s c ∧ ∀ a, authBy = some a → Ref.NewestAnswer s.toRef a

/-- Emit on a channel whose label covers the data, or refuse an effect from an older answer. -/
def emitRuleAt (c : Ref.Ctx) : GroupRule := fun s e t =>
  (∃ (m : Ref.Msg) (channel : Ref.Label) (authBy : Option Ref.Msg),
      emitPre s c authBy ∧ m.label ≤ channel ∧
      e = some (BaseEvent.ref (Ref.Step.send c m channel false authBy)) ∧
      t = s.applyStep (Ref.Step.send c m channel false authBy))
  ∨ (¬ (∃ authBy : Option Ref.Msg, emitPre s c authBy) ∧
      e = some (BaseEvent.error ErrorKind.effectFromOlderAnswer) ∧ t = s)

/-- The emit rule lifted to act in any context. -/
def emitRule : GroupRule := inAnyContext emitRuleAt

/-- Fill only the emit field of a group rule record. -/
def emitRules (r : GroupRules) : GroupRules := { r with emit := emitRule }

/-- A released object still has a live handle held by the releasing context. -/
def releasePre (s : BaseSystem) (c : Ref.Ctx) (m : Ref.Msg) : Prop :=
  hasContext s c ∧ ∃ cap : Ref.Cap, cap.loc = m.payload ∧ Ref.Usable s.toRef c cap

/-- A declared release of a live object, or the release error for a freed or foreign object. -/
def releaseRuleAt (c : Ref.Ctx) : GroupRule := fun s e t =>
  (∃ (m : Ref.Msg) (channel : Ref.Label),
      releasePre s c m ∧
      e = some (BaseEvent.ref (Ref.Step.send c m channel true none)) ∧
      t = s.applyStep (Ref.Step.send c m channel true none))
  ∨ (¬ (∃ m : Ref.Msg, releasePre s c m) ∧
      e = some (BaseEvent.error ErrorKind.releaseOfFreedOrForeign) ∧ t = s)

/-- The release rule lifted to act in any context. -/
def releaseRule : GroupRule := inAnyContext releaseRuleAt

/-- Fill only the release field of a group rule record. -/
def releaseRules (r : GroupRules) : GroupRules := { r with release := releaseRule }

/-- The send steps of emit and release satisfy the common reference compatibility contract. -/
def ChannelToRefAussage : Prop :=
  (∀ s c e t, emitRuleAt c s e t → ToRefCompatAussage s t e) ∧
  (∀ s c e t, releaseRuleAt c s e t → ToRefCompatAussage s t e)

theorem channel_toRef : ChannelToRefAussage := by
  constructor
  · intro s c e t hrule
    constructor
    · intro st hst
      rcases hrule with hrule | ⟨hnot, herr, ht⟩
      · rcases hrule with ⟨m, channel, authBy, hpre, hlabel, heq, ht⟩
        rw [heq] at hst
        simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Option.some.injEq] at hst
        subst st
        subst t
        constructor
        · exact toRef_applyStep s (Ref.Step.send c m channel false authBy)
        · rcases hpre with ⟨hctx, hauth⟩
          have htoctou : Ref.toctouFreeAt s.toRef (Ref.Step.send c m channel false authBy) := by
            cases authBy with
            | none => simp only [Ref.toctouFreeAt]
            | some a => simpa only [Ref.toctouFreeAt] using hauth a rfl
          have hnoflow : Ref.noDownFlowAt s.toRef (Ref.Step.send c m channel false authBy) := by
            exact Or.inr hlabel
          simp only [Ref.memorySafeAt, Ref.toctouFreeAt, Ref.noDownFlowAt, Ref.confinementAt]
          exact ⟨True.intro, htoctou, hnoflow, True.intro⟩
      · rw [herr] at hst
        cases hst
    · intro k hk
      rcases hrule with hrule | ⟨hnot, herr, ht⟩
      · rcases hrule with ⟨m, channel, authBy, hpre, hlabel, heq, ht⟩
        rw [heq] at hk
        cases hk
      · rw [herr] at hk
        cases hk
        exact ht
  · intro s c e t hrule
    constructor
    · intro st hst
      rcases hrule with hrule | ⟨hnot, herr, ht⟩
      · rcases hrule with ⟨m, channel, hpre, heq, ht⟩
        rw [heq] at hst
        simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Option.some.injEq] at hst
        subst st
        subst t
        constructor
        · exact toRef_applyStep s (Ref.Step.send c m channel true none)
        · have hnoflow : Ref.noDownFlowAt s.toRef (Ref.Step.send c m channel true none) := by
            exact Or.inl rfl
          simp only [Ref.memorySafeAt, Ref.toctouFreeAt, Ref.noDownFlowAt, Ref.confinementAt]
          exact ⟨True.intro, True.intro, hnoflow, True.intro⟩
      · rw [herr] at hst
        cases hst
    · intro k hk
      rcases hrule with hrule | ⟨hnot, herr, ht⟩
      · rcases hrule with ⟨m, channel, hpre, heq, ht⟩
        rw [heq] at hk
        cases hk
      · rw [herr] at hk
        cases hk
        exact ht

/-- An error step occurs exactly when the success precondition of the rule fails. -/
def ChannelErrorIffAussage : Prop :=
  (∀ s c, (∃ e t, emitRuleAt c s e t ∧ ∃ k, e = some (BaseEvent.error k)) ↔
    ¬ (∃ authBy : Option Ref.Msg, emitPre s c authBy)) ∧
  (∀ s c, (∃ e t, releaseRuleAt c s e t ∧ ∃ k, e = some (BaseEvent.error k)) ↔
    ¬ (∃ m : Ref.Msg, releasePre s c m))

theorem channel_error_iff : ChannelErrorIffAussage := by
  constructor
  · intro s c
    constructor
    · rintro ⟨e, t, hrule, k, hk⟩
      rcases hrule with hrule | ⟨hnot, herr, ht⟩
      · rcases hrule with ⟨m, channel, authBy, hpre, hlabel, heq, ht⟩
        rw [heq] at hk
        cases hk
      · exact hnot
    · intro hnot
      refine ⟨some (BaseEvent.error ErrorKind.effectFromOlderAnswer), s, ?_, ?_⟩
      · exact Or.inr ⟨hnot, rfl, rfl⟩
      · exact ⟨ErrorKind.effectFromOlderAnswer, rfl⟩
  · intro s c
    constructor
    · rintro ⟨e, t, hrule, k, hk⟩
      rcases hrule with hrule | ⟨hnot, herr, ht⟩
      · rcases hrule with ⟨m, channel, hpre, heq, ht⟩
        rw [heq] at hk
        cases hk
      · exact hnot
    · intro hnot
      refine ⟨some (BaseEvent.error ErrorKind.releaseOfFreedOrForeign), s, ?_, ?_⟩
      · exact Or.inr ⟨hnot, rfl, rfl⟩
      · exact ⟨ErrorKind.releaseOfFreedOrForeign, rfl⟩

/-- A send changes only the fields that `Ref.Step.apply` records for sends (none of the shared state). -/
def ChannelFrameAussage : Prop :=
  (∀ s c e t, emitRuleAt c s e t → t.shared = s.shared ∧ t.contexts = s.contexts ∧
    t.status = s.status ∧ t.domain = s.domain) ∧
  (∀ s c e t, releaseRuleAt c s e t → t.shared = s.shared ∧ t.contexts = s.contexts ∧
    t.status = s.status ∧ t.domain = s.domain)

theorem channel_frame : ChannelFrameAussage := by
  constructor
  · intro s c e t hrule
    rcases hrule with hrule | ⟨hnot, herr, ht⟩
    · rcases hrule with ⟨m, channel, authBy, hpre, hlabel, heq, ht⟩
      subst t
      simp only [BaseSystem.applyStep, Shared.copyFrom, BaseSystem.toRef, Ref.Step.apply,
        Ref.State.charge, Ref.State.mk.injEq, true_and]
    · rw [ht]
      simp only [true_and]
  · intro s c e t hrule
    rcases hrule with hrule | ⟨hnot, herr, ht⟩
    · rcases hrule with ⟨m, channel, hpre, heq, ht⟩
      subst t
      simp only [BaseSystem.applyStep, Shared.copyFrom, BaseSystem.toRef, Ref.Step.apply,
        Ref.State.charge, Ref.State.mk.injEq, true_and]
    · rw [ht]
      simp only [true_and]

end Gabbro.Core.Base.Impl
