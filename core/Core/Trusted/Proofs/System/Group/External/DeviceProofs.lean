module

public import Core.Trusted.Proofs.System.Group.External.Device

/-
  Proofs for the three device access forms: reference compatibility of every success event,
  completeness of the error case split, and the frame of each success step.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

/-- Updating a function at a point with its own value is the identity. -/
theorem refUpd_self {α β : Type} [DecidableEq α] (f : α → β) (a : α) :
    Ref.upd f a (f a) = f := by
  funext x
  by_cases h : x = a
  · subst x
    simp only [Ref.upd, if_pos rfl, if_true]
  · simp only [Ref.upd, if_neg h]

/-- A device access through a usable handle of a non-empty allocation is memory safe. -/
theorem devAccessSafe (s : BaseSystem) (c : Ref.Ctx) (dev : Nat) (value : Nat)
    (kind : Ref.AccessKind) (cap : Ref.Cap)
    (hcap : devCap s c dev ∨ devCapWrite s c dev) (hcaploc : cap.loc = dev)
    (husable : Ref.Usable s.toRef c cap) (hwrite : kind.writes = true → cap.write = true) :
    Ref.memorySafeAt s.toRef
      (Ref.Step.access c cap (devEvent c dev value kind) none 0) := by
  have hcell : ∃ cell, s.shared.cells dev = some cell ∧ 0 < cell.size := by
    rcases hcap with ⟨_, _, _, cell, hc, hs, _⟩ | ⟨_, _, _, _, cell, hc, hs, _⟩
    · exact ⟨cell, hc, hs⟩
    · exact ⟨cell, hc, hs⟩
  rcases hcell with ⟨cell, hcells, hsize⟩
  simp only [Ref.memorySafeAt]
  refine ⟨husable, cell, ?_, ?_, ?_, ?_⟩
  · simpa only [BaseSystem.toRef, hcaploc] using hcells
  · simp only [devEvent, hcaploc]
    exact le_rfl
  · simp only [devEvent, hcaploc]
    exact Nat.lt_add_of_pos_right hsize
  · exact hwrite

/-- A device access through a usable handle of a device-kind allocation never touches a key cell. -/
theorem devAccessCrypto (s : BaseSystem) (c : Ref.Ctx) (dev : Nat) (value : Nat)
    (kind : Ref.AccessKind) (cap : Ref.Cap)
    (hcap : devCap s c dev ∨ devCapWrite s c dev) (hcaploc : cap.loc = dev) :
    Ref.cryptoHygienicAt s.toRef
      (Ref.Step.access c cap (devEvent c dev value kind) none 0) := by
  have hcell : ∃ cell, s.shared.cells dev = some cell ∧ cell.kind = .device := by
    rcases hcap with ⟨_, _, _, cell, hc, _, hk⟩ | ⟨_, _, _, _, cell, hc, _, hk⟩
    · exact ⟨cell, hc, hk⟩
    · exact ⟨cell, hc, hk⟩
  rcases hcell with ⟨cell, hc, hk⟩
  simp only [Ref.cryptoHygienicAt]
  intro cell' hcell'
  have h : s.shared.cells dev = some cell' := by
    simpa only [BaseSystem.toRef, hcaploc] using hcell'
  rw [hc] at h
  injection h with h
  have hk' : cell'.kind = .device := h ▸ hk
  intro hkey
  rw [hk'] at hkey
  cases hkey

/-- The racy, missing-handle and success cases of a device read form a complete partition. -/
def DeviceErrorIffAussage : Prop :=
  (∀ s c, (∃ e t, deviceReadRuleAt c s e t ∧ ∃ k, e = some (BaseEvent.error k)) ↔
    ¬ (∃ dev, deviceReadOk s c dev)) ∧
  (∀ s c, (∃ e t, deviceWriteRuleAt c s e t ∧ ∃ k, e = some (BaseEvent.error k)) ↔
    ¬ (∃ dev, deviceWriteOk s c dev)) ∧
  (∀ s c, (∃ e t, deviceFallibleReadRuleAt c s e t ∧ ∃ k, e = some (BaseEvent.error k)) ↔
    ¬ (∃ dev, deviceReadOk s c dev))

theorem device_error_iff : DeviceErrorIffAussage := by
  constructor
  · intro s c
    constructor
    · rintro ⟨e, t, hrule, k, hk⟩
      rcases hrule with hrule | hrule | hrule
      · rcases hrule with ⟨dev, cap, hok, hloc, husable, heq, ht⟩
        rw [heq] at hk
        cases hk
      · rcases hrule with ⟨hracy, heq, ht⟩
        intro hgood
        rcases hgood with ⟨dev, hntrace, hcap⟩
        exact hntrace hracy
      · rcases hrule with ⟨hntrace, hnocap, heq, ht⟩
        intro hgood
        rcases hgood with ⟨dev, _, hcap⟩
        exact hnocap ⟨dev, hcap⟩
    · intro hnot
      by_cases hracy : racyPast s c
      · refine ⟨some (BaseEvent.error ErrorKind.racyNonAtomicAccess), s, ?_, ?_⟩
        · exact Or.inr (Or.inl ⟨hracy, rfl, rfl⟩)
        · exact ⟨ErrorKind.racyNonAtomicAccess, rfl⟩
      · have hnocap : ¬ (∃ dev, devCap s c dev) := by
          intro h
          rcases h with ⟨dev, hcap⟩
          exact hnot ⟨dev, hracy, hcap⟩
        refine ⟨some (BaseEvent.error ErrorKind.accessWithoutHandle), s, ?_, ?_⟩
        · exact Or.inr (Or.inr ⟨hracy, hnocap, rfl, rfl⟩)
        · exact ⟨ErrorKind.accessWithoutHandle, rfl⟩
  constructor
  · intro s c
    constructor
    · rintro ⟨e, t, hrule, k, hk⟩
      rcases hrule with hrule | hrule | hrule
      · rcases hrule with ⟨dev, value, cap, hok, hloc, hwrite, husable, heq, ht⟩
        rw [heq] at hk
        cases hk
      · rcases hrule with ⟨hracy, heq, ht⟩
        intro hgood
        rcases hgood with ⟨dev, hntrace, hcap⟩
        exact hntrace hracy
      · rcases hrule with ⟨hntrace, hnocap, heq, ht⟩
        intro hgood
        rcases hgood with ⟨dev, _, hcap⟩
        exact hnocap ⟨dev, hcap⟩
    · intro hnot
      by_cases hracy : racyPast s c
      · refine ⟨some (BaseEvent.error ErrorKind.racyNonAtomicAccess), s, ?_, ?_⟩
        · exact Or.inr (Or.inl ⟨hracy, rfl, rfl⟩)
        · exact ⟨ErrorKind.racyNonAtomicAccess, rfl⟩
      · have hnocap : ¬ (∃ dev, devCapWrite s c dev) := by
          intro h
          rcases h with ⟨dev, hcap⟩
          exact hnot ⟨dev, hracy, hcap⟩
        refine ⟨some (BaseEvent.error ErrorKind.accessWithoutHandle), s, ?_, ?_⟩
        · exact Or.inr (Or.inr ⟨hracy, hnocap, rfl, rfl⟩)
        · exact ⟨ErrorKind.accessWithoutHandle, rfl⟩
  · intro s c
    constructor
    · rintro ⟨e, t, hrule, k, hk⟩
      rcases hrule with hrule | hrule | hrule | hrule
      · rcases hrule with ⟨dev, cap, hok, hloc, husable, heq, ht⟩
        rw [heq] at hk
        cases hk
      · rcases hrule with ⟨dev, hok, heq, ht⟩
        rw [heq] at hk
        cases hk
      · rcases hrule with ⟨hracy, heq, ht⟩
        intro hgood
        rcases hgood with ⟨dev, hntrace, hcap⟩
        exact hntrace hracy
      · rcases hrule with ⟨hntrace, hnocap, heq, ht⟩
        intro hgood
        rcases hgood with ⟨dev, _, hcap⟩
        exact hnocap ⟨dev, hcap⟩
    · intro hnot
      by_cases hracy : racyPast s c
      · refine ⟨some (BaseEvent.error ErrorKind.racyNonAtomicAccess), s, ?_, ?_⟩
        · exact Or.inr (Or.inr (Or.inl ⟨hracy, rfl, rfl⟩))
        · exact ⟨ErrorKind.racyNonAtomicAccess, rfl⟩
      · have hnocap : ¬ (∃ dev, devCap s c dev) := by
          intro h
          rcases h with ⟨dev, hcap⟩
          exact hnot ⟨dev, hracy, hcap⟩
        refine ⟨some (BaseEvent.error ErrorKind.accessWithoutHandle), s, ?_, ?_⟩
        · exact Or.inr (Or.inr (Or.inr ⟨hracy, hnocap, rfl, rfl⟩))
        · exact ⟨ErrorKind.accessWithoutHandle, rfl⟩

/-- Every reference-visible device access satisfies the common compatibility contract. -/
def DeviceToRefAussage : Prop :=
  (∀ s c e t, deviceReadRuleAt c s e t → ToRefCompatAussage s t e) ∧
  (∀ s c e t, deviceWriteRuleAt c s e t → ToRefCompatAussage s t e) ∧
  (∀ s c e t, deviceFallibleReadRuleAt c s e t → ToRefCompatAussage s t e)

theorem device_toRef : DeviceToRefAussage := by
  constructor
  · intro s c e t hrule
    constructor
    · intro st hst
      rcases hrule with hrule | hrule | hrule
      · rcases hrule with ⟨dev, cap, hok, hloc, husable, heq, ht⟩
        rw [heq] at hst
        simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Option.some.injEq] at hst
        subst st
        subst t
        constructor
        · exact toRef_applyStep s _
        · rcases hok with ⟨hntrace, hcap⟩
          refine ⟨devAccessSafe s c dev (s.shared.devices dev) .read cap (Or.inl hcap) hloc husable ?_, ?_, ?_, ?_⟩
          · intro hfalse
            cases hfalse
          · simp only [Ref.toctouFreeAt]
          · simp only [Ref.noDownFlowAt]
          · simp only [Ref.confinementAt]
      · rcases hrule with ⟨hracy, heq, ht⟩
        rw [heq] at hst
        cases hst
      · rcases hrule with ⟨hntrace, hnocap, heq, ht⟩
        rw [heq] at hst
        cases hst
    · intro k hk
      rcases hrule with hrule | hrule | hrule
      · rcases hrule with ⟨dev, cap, hok, hloc, husable, heq, ht⟩
        rw [heq] at hk
        cases hk
      · rcases hrule with ⟨hracy, heq, ht⟩
        rw [heq] at hk
        cases hk
        exact ht
      · rcases hrule with ⟨hntrace, hnocap, heq, ht⟩
        rw [heq] at hk
        cases hk
        exact ht
  constructor
  · intro s c e t hrule
    constructor
    · intro st hst
      rcases hrule with hrule | hrule | hrule
      · rcases hrule with ⟨dev, value, cap, hok, hloc, hwrite, husable, heq, ht⟩
        rw [heq] at hst
        simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Option.some.injEq] at hst
        subst st
        subst t
        constructor
        · simp only [BaseSystem.toRef, BaseSystem.applyStep, Shared.copyFrom, Ref.Step.apply,
            Ref.State.charge, Ref.State.mk.injEq, true_and]
        · rcases hok with ⟨hntrace, hcap⟩
          refine ⟨devAccessSafe s c dev value .write cap (Or.inr hcap) hloc husable ?_, ?_, ?_, ?_⟩
          · intro h
            exact hwrite
          · simp only [Ref.toctouFreeAt]
          · simp only [Ref.noDownFlowAt]
          · simp only [Ref.confinementAt]
      · rcases hrule with ⟨hracy, heq, ht⟩
        rw [heq] at hst
        cases hst
      · rcases hrule with ⟨hntrace, hnocap, heq, ht⟩
        rw [heq] at hst
        cases hst
    · intro k hk
      rcases hrule with hrule | hrule | hrule
      · rcases hrule with ⟨dev, value, cap, hok, hloc, hwrite, husable, heq, ht⟩
        rw [heq] at hk
        cases hk
      · rcases hrule with ⟨hracy, heq, ht⟩
        rw [heq] at hk
        cases hk
        exact ht
      · rcases hrule with ⟨hntrace, hnocap, heq, ht⟩
        rw [heq] at hk
        cases hk
        exact ht
  · intro s c e t hrule
    constructor
    · intro st hst
      rcases hrule with hrule | hrule | hrule | hrule
      · rcases hrule with ⟨dev, cap, hok, hloc, husable, heq, ht⟩
        rw [heq] at hst
        simp only [BaseEvent.toRefOpt, BaseEvent.toRef, Option.some.injEq] at hst
        subst st
        subst t
        constructor
        · exact toRef_applyStep s _
        · rcases hok with ⟨hntrace, hcap⟩
          refine ⟨devAccessSafe s c dev (s.shared.devices dev) .read cap (Or.inl hcap) hloc husable ?_, ?_, ?_, ?_⟩
          · intro hfalse
            cases hfalse
          · simp only [Ref.toctouFreeAt]
          · simp only [Ref.noDownFlowAt]
          · simp only [Ref.confinementAt]
      · rcases hrule with ⟨dev, hok, heq, ht⟩
        rw [heq] at hst
        cases hst
      · rcases hrule with ⟨hracy, heq, ht⟩
        rw [heq] at hst
        cases hst
      · rcases hrule with ⟨hntrace, hnocap, heq, ht⟩
        rw [heq] at hst
        cases hst
    · intro k hk
      rcases hrule with hrule | hrule | hrule | hrule
      · rcases hrule with ⟨dev, cap, hok, hloc, husable, heq, ht⟩
        rw [heq] at hk
        cases hk
      · rcases hrule with ⟨dev, hok, heq, ht⟩
        rw [heq] at hk
        cases hk
      · rcases hrule with ⟨hracy, heq, ht⟩
        rw [heq] at hk
        cases hk
        exact ht
      · rcases hrule with ⟨hntrace, hnocap, heq, ht⟩
        rw [heq] at hk
        cases hk
        exact ht

/-- A successful device access changes only the event list (and the device register on a write). -/
def DeviceFrameAussage : Prop :=
  (∀ s c e t, deviceReadRuleAt c s e t →
    t.contexts = s.contexts ∧ t.status = s.status ∧ t.domain = s.domain ∧
    t.shared.cells = s.shared.cells ∧ t.shared.word = s.shared.word ∧
    t.shared.held = s.shared.held ∧ t.shared.answered = s.shared.answered ∧
    t.shared.elapsed = s.shared.elapsed ∧ t.shared.noncesSeen = s.shared.noncesSeen ∧
    t.shared.ended = s.shared.ended ∧ t.shared.lockOwner = s.shared.lockOwner ∧
    t.shared.lockQueue = s.shared.lockQueue ∧ t.shared.questions = s.shared.questions ∧
    t.shared.devices = s.shared.devices ∧ t.shared.coreOf = s.shared.coreOf) ∧
  (∀ s c e t, deviceWriteRuleAt c s e t →
    t.contexts = s.contexts ∧ t.status = s.status ∧ t.domain = s.domain ∧
    t.shared.cells = s.shared.cells ∧
    t.shared.held = s.shared.held ∧
    t.shared.answered = s.shared.answered ∧ t.shared.elapsed = s.shared.elapsed ∧
    t.shared.noncesSeen = s.shared.noncesSeen ∧ t.shared.ended = s.shared.ended ∧
    t.shared.lockOwner = s.shared.lockOwner ∧ t.shared.lockQueue = s.shared.lockQueue ∧
    t.shared.questions = s.shared.questions ∧ t.shared.coreOf = s.shared.coreOf) ∧
  (∀ s c e t, deviceFallibleReadRuleAt c s e t →
    t.contexts = s.contexts ∧ t.status = s.status ∧ t.domain = s.domain ∧
    t.shared.cells = s.shared.cells ∧ t.shared.word = s.shared.word ∧
    t.shared.held = s.shared.held ∧ t.shared.answered = s.shared.answered ∧
    t.shared.elapsed = s.shared.elapsed ∧ t.shared.noncesSeen = s.shared.noncesSeen ∧
    t.shared.ended = s.shared.ended ∧ t.shared.lockOwner = s.shared.lockOwner ∧
    t.shared.lockQueue = s.shared.lockQueue ∧ t.shared.questions = s.shared.questions ∧
    t.shared.devices = s.shared.devices ∧ t.shared.coreOf = s.shared.coreOf)

theorem device_frame : DeviceFrameAussage := by
  constructor
  · intro s c e t hrule
    rcases hrule with hrule | hrule | hrule
    · rcases hrule with ⟨dev, cap, hok, hloc, husable, heq, ht⟩
      subst t
      simp only [BaseSystem.applyStep, Shared.copyFrom, BaseSystem.toRef, Ref.Step.apply,
        Ref.State.charge, Ref.State.mk.injEq, devEvent, Ref.AccessKind.writes, Ref.upd,
        Nat.add_zero, eq_self_iff_true, reduceCtorEq, if_true, if_false, refUpd_self, true_and]
    · rcases hrule with ⟨hracy, heq, ht⟩
      rw [ht]
      simp only [BaseSystem.mk.injEq, Shared.mk.injEq, true_and]
    · rcases hrule with ⟨hntrace, hnocap, heq, ht⟩
      rw [ht]
      simp only [BaseSystem.mk.injEq, Shared.mk.injEq, true_and]
  constructor
  · intro s c e t hrule
    rcases hrule with hrule | hrule | hrule
    · rcases hrule with ⟨dev, value, cap, hok, hloc, hwrite, husable, heq, ht⟩
      subst t
      simp only [BaseSystem.applyStep, Shared.copyFrom, BaseSystem.toRef, Ref.Step.apply,
        Ref.State.charge, Ref.State.mk.injEq, devEvent, Ref.AccessKind.writes, Ref.upd,
        Nat.add_zero, eq_self_iff_true, reduceCtorEq, if_true, if_false, refUpd_self, true_and]
    · rcases hrule with ⟨hracy, heq, ht⟩
      rw [ht]
      simp only [BaseSystem.mk.injEq, Shared.mk.injEq, true_and]
    · rcases hrule with ⟨hntrace, hnocap, heq, ht⟩
      rw [ht]
      simp only [BaseSystem.mk.injEq, Shared.mk.injEq, true_and]
  · intro s c e t hrule
    rcases hrule with hrule | hrule | hrule | hrule
    · rcases hrule with ⟨dev, cap, hok, hloc, husable, heq, ht⟩
      subst t
      simp only [BaseSystem.applyStep, Shared.copyFrom, BaseSystem.toRef, Ref.Step.apply,
        Ref.State.charge, Ref.State.mk.injEq, devEvent, Ref.AccessKind.writes, Ref.upd,
        Nat.add_zero, eq_self_iff_true, reduceCtorEq, if_true, if_false, refUpd_self, true_and]
    · rcases hrule with ⟨dev, hok, heq, ht⟩
      rw [ht]
      simp only [BaseSystem.mk.injEq, Shared.mk.injEq, true_and]
    · rcases hrule with ⟨hracy, heq, ht⟩
      rw [ht]
      simp only [BaseSystem.mk.injEq, Shared.mk.injEq, true_and]
    · rcases hrule with ⟨hntrace, hnocap, heq, ht⟩
      rw [ht]
      simp only [BaseSystem.mk.injEq, Shared.mk.injEq, true_and]

end Gabbro.Core.Base.Impl
