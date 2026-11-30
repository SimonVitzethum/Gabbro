module

public import Core.Sicherheit.Base.Impl.System.Group.External.DeviceControl

/-
  Proofs for the device control forms: reference compatibility, completeness of the error split and
  the frame of each success step. The phase transition emits `Ref.Step.devicePhase`; taking a handle
  back emits `Ref.Step.takeBack`. Both project onto their reference application.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

/-- The device control success steps satisfy the common reference compatibility contract. -/
def DeviceControlToRefAussage : Prop :=
  (∀ s c e t, deviceTransitionRuleAt c s e t →
    (∀ st, BaseEvent.toRefOpt e = some st →
      t.toRef = Ref.Step.apply s.toRef st ∧ Ref.devicePhaseAt s.toRef st) ∧
    (∀ k, e = some (BaseEvent.error k) → t = s)) ∧
  (∀ s c e t, deviceConsumeRuleAt c s e t → ToRefCompatAussage s t e) ∧
  (∀ s c e t, deviceLendRuleAt c s e t → ToRefCompatAussage s t e) ∧
  (∀ s c e t, deviceTakeBackRuleAt c s e t → ToRefCompatAussage s t e)

theorem deviceControl_toRef : DeviceControlToRefAussage := by
  constructor
  · intro s c e t hrule
    constructor
    · intro st hst
      rcases hrule with hrule | ⟨hnot, herr, ht⟩
      · rcases hrule with ⟨dev, next, hok, heq, ht⟩
        rw [heq] at hst
        simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Option.some.injEq] at hst
        subst st
        constructor
        · rw [ht]
          exact toRef_applyStep s _
        · simpa only [deviceTransitionStep] using deviceTransition_phase s c dev next hok
      · rw [herr] at hst
        cases hst
    · intro k hk
      rcases hrule with hrule | ⟨hnot, herr, ht⟩
      · rcases hrule with ⟨dev, next, hok, heq, ht⟩
        rw [heq] at hk
        cases hk
      · rw [herr] at hk
        cases hk
        exact ht
  constructor
  · intro s c e t hrule
    constructor
    · intro st hst
      rcases hrule with hrule | hrule | hrule
      · rcases hrule with ⟨dev, m, cap, hok, hloc, husable, heq, ht⟩
        rw [heq] at hst
        simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Option.some.injEq] at hst
        subst st
        subst t
        constructor
        · exact toRef_applyStep s _
        · rcases hok with ⟨hcapdev, hctx, hq, hmem, hnewest⟩
          refine ⟨devAccessSafe s c dev m.payload .read cap (Or.inl hcapdev) hloc husable ?_, ?_, ?_, ?_⟩
          · intro hfalse
            cases hfalse
          · simpa only [Ref.toctouFreeAt] using hnewest
          · simp only [Ref.noDownFlowAt]
          · simp only [Ref.confinementAt]
      · rcases hrule with ⟨hhandle, hnot, heq, ht⟩
        rw [heq] at hst
        cases hst
      · rcases hrule with ⟨hnohandle, heq, ht⟩
        rw [heq] at hst
        cases hst
    · intro k hk
      rcases hrule with hrule | hrule | hrule
      · rcases hrule with ⟨dev, m, cap, hok, hloc, husable, heq, ht⟩
        rw [heq] at hk
        cases hk
      · rcases hrule with ⟨hhandle, hnot, heq, ht⟩
        rw [heq] at hk
        cases hk
        exact ht
      · rcases hrule with ⟨hnohandle, heq, ht⟩
        rw [heq] at hk
        cases hk
        exact ht
  constructor
  · intro s c e t hrule
    constructor
    · intro st hst
      rcases hrule with hrule | ⟨hnot, herr, ht⟩
      · rcases hrule with ⟨d, cap, hok, heq, ht⟩
        rw [heq] at hst
        simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Option.some.injEq] at hst
        subst st
        subst t
        constructor
        · exact toRef_applyStep s _
        · rcases hok with ⟨hc, hd, husable⟩
          refine ⟨?_, ?_, ?_, ?_⟩
          · simp only [Ref.memorySafeAt]
          · simp only [Ref.toctouFreeAt]
          · simp only [Ref.noDownFlowAt]
          · simpa only [Ref.confinementAt, Ref.Step.ctx] using husable
      · rw [herr] at hst
        cases hst
    · intro k hk
      rcases hrule with hrule | ⟨hnot, herr, ht⟩
      · rcases hrule with ⟨d, cap, hok, heq, ht⟩
        rw [heq] at hk
        cases hk
      · rw [herr] at hk
        cases hk
        exact ht
  · intro s c e t hrule
    constructor
    · intro st hst
      rcases hrule with hrule | ⟨hnot, herr, ht⟩
      · rcases hrule with ⟨d, cap, hok, heq, ht⟩
        rw [heq] at hst
        simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Option.some.injEq] at hst
        subst st
        subst t
        constructor
        · exact toRef_applyStep s _
        · rcases hok with ⟨hc, hd, husable, herase⟩
          refine ⟨?_, ?_, ?_, ?_⟩
          · simpa only [deviceTakeBackStep, Ref.memorySafeAt] using husable
          · simp only [deviceTakeBackStep, Ref.toctouFreeAt]
          · simp only [deviceTakeBackStep, Ref.noDownFlowAt]
          · simp only [deviceTakeBackStep, Ref.confinementAt]
      · rw [herr] at hst
        cases hst
    · intro k hk
      rcases hrule with hrule | ⟨hnot, herr, ht⟩
      · rcases hrule with ⟨d, cap, hok, heq, ht⟩
        rw [heq] at hk
        cases hk
      · rw [herr] at hk
        cases hk
        exact ht

/-- A phase transition emits exactly its reference step; an error leaves the state unchanged. -/
def TransitionToRefAussage : Prop :=
  ∀ s c e t, deviceTransitionRuleAt c s e t →
    (∀ k, e = some (BaseEvent.error k) → t = s) →
    (∀ st, BaseEvent.toRefOpt e = some st → t.toRef = Ref.Step.apply s.toRef st)

theorem transition_toRef_same : TransitionToRefAussage := by
  intro s c e t hrule herr st hst
  rcases hrule with hrule | ⟨hnot, heq, ht⟩
  · rcases hrule with ⟨dev, next, hok, heq, ht⟩
    rw [heq] at hst
    simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Option.some.injEq] at hst
    subst st
    rw [ht]
    exact toRef_applyStep s _
  · rw [heq] at hst
    simp only [BaseEvent.toRefOpt, errorToRef] at hst
    cases hst

/-- An error step occurs exactly when the success precondition of a device control rule fails. -/
def DeviceControlErrorIffAussage : Prop :=
  (∀ s c, (∃ e t, deviceTransitionRuleAt c s e t ∧ ∃ k, e = some (BaseEvent.error k)) ↔
    ¬ (∃ dev, deviceTransitionOk s c dev)) ∧
  (∀ s c, (∃ e t, deviceConsumeRuleAt c s e t ∧ ∃ k, e = some (BaseEvent.error k)) ↔
    ¬ (∃ dev m, deviceConsumeOk s c dev m)) ∧
  (∀ s c, (∃ e t, deviceLendRuleAt c s e t ∧ ∃ k, e = some (BaseEvent.error k)) ↔
    ¬ (∃ d cap, deviceLendOk s c d cap)) ∧
  (∀ s c, (∃ e t, deviceTakeBackRuleAt c s e t ∧ ∃ k, e = some (BaseEvent.error k)) ↔
    ¬ (∃ d cap, deviceTakeBackOk s c d cap))

theorem deviceControl_error_iff : DeviceControlErrorIffAussage := by
  constructor
  · intro s c
    constructor
    · rintro ⟨e, t, hrule, k, hk⟩
      rcases hrule with hrule | ⟨hnot, heq, ht⟩
      · rcases hrule with ⟨dev, next, hok, heq, ht⟩
        rw [heq] at hk
        cases hk
      · exact hnot
    · intro hnot
      refine ⟨some (BaseEvent.error ErrorKind.accessWithoutHandle), s, ?_, ?_⟩
      · exact Or.inr ⟨hnot, rfl, rfl⟩
      · exact ⟨ErrorKind.accessWithoutHandle, rfl⟩
  constructor
  · intro s c
    constructor
    · rintro ⟨e, t, hrule, k, hk⟩
      rcases hrule with hrule | hrule | hrule
      · rcases hrule with ⟨dev, m, cap, hok, hloc, husable, heq, ht⟩
        rw [heq] at hk
        cases hk
      · rcases hrule with ⟨hhandle, hnot, heq, ht⟩
        exact hnot
      · rcases hrule with ⟨hnohandle, heq, ht⟩
        intro hgood
        rcases hgood with ⟨dev, m, hok⟩
        rcases hok with ⟨hcapdev, hctx, hq, hmem, hnewest⟩
        rcases hcapdev with ⟨cap, hloc, husable, cell⟩
        exact hnohandle ⟨dev, cap, hloc, husable⟩
    · intro hnot
      by_cases hhandle : deviceHasHandle s c
      · refine ⟨some (BaseEvent.error ErrorKind.effectFromOlderAnswer), s, ?_, ?_⟩
        · exact Or.inr (Or.inl ⟨hhandle, hnot, rfl, rfl⟩)
        · exact ⟨ErrorKind.effectFromOlderAnswer, rfl⟩
      · refine ⟨some (BaseEvent.error ErrorKind.accessWithoutHandle), s, ?_, ?_⟩
        · exact Or.inr (Or.inr ⟨hhandle, rfl, rfl⟩)
        · exact ⟨ErrorKind.accessWithoutHandle, rfl⟩
  constructor
  · intro s c
    constructor
    · rintro ⟨e, t, hrule, k, hk⟩
      rcases hrule with hrule | ⟨hnot, heq, ht⟩
      · rcases hrule with ⟨d, cap, hok, heq, ht⟩
        rw [heq] at hk
        cases hk
      · exact hnot
    · intro hnot
      refine ⟨some (BaseEvent.error ErrorKind.releaseOfFreedOrForeign), s, ?_, ?_⟩
      · exact Or.inr ⟨hnot, rfl, rfl⟩
      · exact ⟨ErrorKind.releaseOfFreedOrForeign, rfl⟩
  · intro s c
    constructor
    · rintro ⟨e, t, hrule, k, hk⟩
      rcases hrule with hrule | ⟨hnot, heq, ht⟩
      · rcases hrule with ⟨d, cap, hok, heq, ht⟩
        rw [heq] at hk
        cases hk
      · exact hnot
    · intro hnot
      refine ⟨some (BaseEvent.error ErrorKind.releaseOfFreedOrForeign), s, ?_, ?_⟩
      · exact Or.inr ⟨hnot, rfl, rfl⟩
      · exact ⟨ErrorKind.releaseOfFreedOrForeign, rfl⟩

/-- A successful device control step changes only the documented part of `Shared`. -/
def DeviceControlFrameAussage : Prop :=
  (∀ s c e t, deviceTransitionRuleAt c s e t →
    t.contexts = s.contexts ∧ t.status = s.status ∧ t.domain = s.domain ∧
    t.shared.cells = s.shared.cells ∧ t.shared.word = s.shared.word ∧
    t.shared.held = s.shared.held ∧ t.shared.events = s.shared.events ∧
    t.shared.answered = s.shared.answered ∧ t.shared.elapsed = s.shared.elapsed ∧
    t.shared.noncesSeen = s.shared.noncesSeen ∧ t.shared.ended = s.shared.ended ∧
    t.shared.lockOwner = s.shared.lockOwner ∧ t.shared.lockQueue = s.shared.lockQueue ∧
    t.shared.questions = s.shared.questions ∧ t.shared.devices = s.shared.devices ∧
    t.shared.coreOf = s.shared.coreOf) ∧
  (∀ s c e t, deviceConsumeRuleAt c s e t →
    t.contexts = s.contexts ∧ t.status = s.status ∧ t.domain = s.domain ∧
    t.shared.cells = s.shared.cells ∧ t.shared.word = s.shared.word ∧
    t.shared.held = s.shared.held ∧ t.shared.answered = s.shared.answered ∧
    t.shared.elapsed = s.shared.elapsed ∧ t.shared.noncesSeen = s.shared.noncesSeen ∧
    t.shared.ended = s.shared.ended ∧ t.shared.lockOwner = s.shared.lockOwner ∧
    t.shared.lockQueue = s.shared.lockQueue ∧ t.shared.questions = s.shared.questions ∧
    t.shared.devices = s.shared.devices ∧ t.shared.coreOf = s.shared.coreOf) ∧
  (∀ s c e t, deviceLendRuleAt c s e t →
    t.contexts = s.contexts ∧ t.status = s.status ∧ t.domain = s.domain ∧
    t.shared.cells = s.shared.cells ∧ t.shared.word = s.shared.word ∧
    t.shared.events = s.shared.events ∧ t.shared.answered = s.shared.answered ∧
    t.shared.elapsed = s.shared.elapsed ∧ t.shared.noncesSeen = s.shared.noncesSeen ∧
    t.shared.ended = s.shared.ended ∧ t.shared.lockOwner = s.shared.lockOwner ∧
    t.shared.lockQueue = s.shared.lockQueue ∧ t.shared.questions = s.shared.questions ∧
    t.shared.devices = s.shared.devices ∧ t.shared.coreOf = s.shared.coreOf) ∧
  (∀ s c e t, deviceTakeBackRuleAt c s e t →
    t.contexts = s.contexts ∧ t.status = s.status ∧ t.domain = s.domain ∧
    t.shared.events = s.shared.events ∧ t.shared.answered = s.shared.answered ∧
    t.shared.elapsed = s.shared.elapsed ∧ t.shared.noncesSeen = s.shared.noncesSeen ∧
    t.shared.ended = s.shared.ended ∧ t.shared.lockOwner = s.shared.lockOwner ∧
    t.shared.lockQueue = s.shared.lockQueue ∧ t.shared.questions = s.shared.questions ∧
    t.shared.devices = s.shared.devices ∧ t.shared.coreOf = s.shared.coreOf)

theorem deviceControl_frame : DeviceControlFrameAussage := by
  constructor
  · intro s c e t hrule
    rcases hrule with hrule | ⟨hnot, heq, ht⟩
    · rcases hrule with ⟨dev, next, hok, heq, ht⟩
      subst t
      simp only [BaseSystem.applyStep, Shared.copyFrom, BaseSystem.toRef, Ref.Step.apply,
        deviceTransitionStep, Ref.State.charge, Ref.State.mk.injEq, true_and]
    · rw [ht]
      simp only [BaseSystem.mk.injEq, Shared.mk.injEq, true_and]

  constructor
  · intro s c e t hrule
    rcases hrule with hrule | hrule | hrule
    · rcases hrule with ⟨dev, m, cap, hok, hloc, husable, heq, ht⟩
      subst t
      simp only [BaseSystem.applyStep, Shared.copyFrom, BaseSystem.toRef, Ref.Step.apply,
        Ref.State.charge, Ref.State.mk.injEq, devEvent, Ref.AccessKind.writes, Ref.upd,
        Nat.add_zero, eq_self_iff_true, reduceCtorEq, if_true, if_false, refUpd_self, true_and]
    · rcases hrule with ⟨hhandle, hnot, heq, ht⟩
      rw [ht]
      simp only [BaseSystem.mk.injEq, Shared.mk.injEq, true_and]
    · rcases hrule with ⟨hnohandle, heq, ht⟩
      rw [ht]
      simp only [BaseSystem.mk.injEq, Shared.mk.injEq, true_and]
  constructor
  · intro s c e t hrule
    rcases hrule with hrule | ⟨hnot, heq, ht⟩
    · rcases hrule with ⟨d, cap, hok, heq, ht⟩
      subst t
      simp only [BaseSystem.applyStep, Shared.copyFrom, BaseSystem.toRef, Ref.Step.apply,
        Ref.State.charge, Ref.State.mk.injEq, true_and]
    · rw [ht]
      simp only [BaseSystem.mk.injEq, Shared.mk.injEq, true_and]
  · intro s c e t hrule
    rcases hrule with hrule | ⟨hnot, heq, ht⟩
    · rcases hrule with ⟨d, cap, hok, heq, ht⟩
      subst t
      simp only [BaseSystem.applyStep, Shared.copyFrom, BaseSystem.toRef, Ref.Step.apply,
        deviceTakeBackStep, Ref.State.charge, Ref.State.mk.injEq, true_and]
    · rw [ht]
      simp only [BaseSystem.mk.injEq, Shared.mk.injEq, true_and]

end Gabbro.Core.Base.Impl
