module

public import Core.Sicherheit.Base.Impl.System.Group.External.DeviceProofs
public import Core.Sicherheit.Base.Impl.System.Group.CommonRef
public import Core.Sicherheit.Ref.Properties2
public import Core.Sicherheit.Base.Impl.Satisfiable

/-
  Device control forms. A phase transition emits `Ref.Step.devicePhase` from a writable device
  handle, so `Ref.devicePhaseAt` applies. Consuming a device answer is a `Ref.access` authorised by
  the answer. Lending moves the handle with `Ref.Step.grant`; taking it back emits
  `Ref.Step.takeBack` and requires the high cell to be erased before it is quarantined.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Base.Impl.Group

/-- A phase transition needs a writable handle to a cell of device kind. -/
def deviceTransitionOk (s : BaseSystem) (c : Ref.Ctx) (dev : Nat) : Prop :=
  devCapWrite s c dev ∧ ∃ cell, s.shared.cells dev = some cell ∧ cell.kind = .device

/-- The reference step of a phase transition. -/
def deviceTransitionStep (c : Ref.Ctx) (dev next : Nat) : Ref.Step :=
  Ref.Step.devicePhase c dev next

/-- Move a device to its next phase, or refuse an access without a usable device handle. -/
def deviceTransitionRuleAt (c : Ref.Ctx) : GroupRule := fun s e t =>
  (∃ (dev next : Nat),
      deviceTransitionOk s c dev ∧
      e = some (.ref (deviceTransitionStep c dev next)) ∧
      t = s.applyStep (deviceTransitionStep c dev next))
  ∨ (¬ (∃ dev, deviceTransitionOk s c dev) ∧
      e = some (BaseEvent.error ErrorKind.accessWithoutHandle) ∧ t = s)

/-- The transition rule lifted to act in any context. -/
def deviceTransitionRule : GroupRule := inAnyContext deviceTransitionRuleAt

/-- Fill only the deviceTransition field of a group rule record. -/
def deviceTransitionRules (r : GroupRules) : GroupRules :=
  { r with deviceTransition := deviceTransitionRule }

/-- The transition premise gives exactly the reference device-phase guarantee. -/
theorem deviceTransition_phase (s : BaseSystem) (c dev next : Nat)
    (h : deviceTransitionOk s c dev) :
    Ref.devicePhaseAt s.toRef (deviceTransitionStep c dev next) := by
  rcases h with ⟨⟨cap, hloc, hwrite, husable, _⟩, hkind⟩
  rcases husable with ⟨hin, cell, hcell, _, _⟩
  rcases hkind with ⟨dcell, hdcell, hdkind⟩
  refine ⟨cap, hin, dcell, ?_, hdkind, hloc, hwrite⟩
  simpa only [BaseSystem.toRef, hloc] using hdcell

/-- A successful phase transition emits the reference step, projects onto its application and
    satisfies `Ref.devicePhaseAt`; an error leaves the state unchanged. -/
def DeviceTransitionAussage : Prop :=
  ∀ s c e t, deviceTransitionRuleAt c s e t →
    (∃ dev next, deviceTransitionOk s c dev ∧
      e = some (.ref (deviceTransitionStep c dev next)) ∧
      t.toRef = Ref.Step.apply s.toRef (deviceTransitionStep c dev next) ∧
      Ref.devicePhaseAt s.toRef (deviceTransitionStep c dev next) ∧
      RefGuarantees s.toRef (deviceTransitionStep c dev next)) ∨
    (∃ k : ErrorKind, e = some (.error k) ∧ t = s)

theorem deviceTransition : DeviceTransitionAussage := by
  intro s c e t hr
  rcases hr with ⟨dev, next, hok, he, ht⟩ | ⟨_, he, ht⟩
  · left
    refine ⟨dev, next, hok, he, ?_, deviceTransition_phase s c dev next hok, ?_⟩
    · rw [ht]
      exact toRef_applyStep s _
    · simp only [deviceTransitionStep, RefGuarantees, Ref.memorySafeAt, Ref.toctouFreeAt,
        Ref.leakFreeAt, Ref.noDownFlowAt, Ref.cryptoHygienicAt, Ref.erasureAt, Ref.confinementAt,
        and_self]
  · exact Or.inr ⟨ErrorKind.accessWithoutHandle, he, ht⟩

/-- The transition premise is jointly satisfiable: a live writer holds a device cell. -/
theorem deviceTransition_erfuellbar : ∃ (s : BaseSystem) (c dev : Nat),
    deviceTransitionOk s c dev := by
  let cell : Ref.Cell :=
    { size := 1, owner := 0, gen := 0, label := 0, kind := .device, purpose := 0, state := .live }
  let s : BaseSystem :=
    { contexts := fun c => if c = 0 then some c0 else none
      domain := fun c => c
      status := fun _ => .running
      shared := { (Shared.empty (fun c => c)) with
        cells := fun b => if b = 10 then some cell else none
        held := fun c => if c = 0 then [({ loc := 10, gen := 0, write := true } : Ref.Cap)] else [] } }
  refine ⟨s, 0, 10, ?_⟩
  refine ⟨?_, ?_⟩
  · refine ⟨10, rfl, rfl, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · simp only [s, BaseSystem.toRef, if_pos, List.mem_singleton]
      · refine ⟨cell, ?_, ?_, ?_⟩
        · simp only [s, BaseSystem.toRef, if_pos]
        · simp only [cell]
        · simp only [cell]
    · refine ⟨cell, ?_, ?_⟩
      · simp only [s, if_pos]
      · simp only [cell]
  · exact ⟨cell, by simp only [s, if_pos], by simp only [cell]⟩

/-- A device answer may be consumed only for its own question and while it is newest. -/
def deviceConsumeOk (s : BaseSystem) (c : Ref.Ctx) (dev : Nat) (m : Ref.Msg) : Prop :=
  devCap s c dev ∧ hasContext s c ∧
  (∃ q : BQuestion, q ∈ s.shared.questions ∧ q.ctx = c ∧ q.qid = m.qid) ∧
  m ∈ s.shared.answered ∧ Ref.NewestAnswer s.toRef m

/-- Some usable handle exists. -/
def deviceHasHandle (s : BaseSystem) (c : Ref.Ctx) : Prop :=
  ∃ (dev : Nat) (cap : Ref.Cap), cap.loc = dev ∧ Ref.Usable s.toRef c cap

/-- Consume a newest device answer through a usable handle; a stale answer or a missing handle is
    an explicit error step. -/
def deviceConsumeRuleAt (c : Ref.Ctx) : GroupRule := fun s e t =>
  (∃ (dev : Nat) (m : Ref.Msg) (cap : Ref.Cap),
      deviceConsumeOk s c dev m ∧ cap.loc = dev ∧ Ref.Usable s.toRef c cap ∧
      e = some (BaseEvent.ref (Ref.Step.access c cap
        (devEvent c dev m.payload .read) (some m) 0)) ∧
      t = s.applyStep (Ref.Step.access c cap (devEvent c dev m.payload .read) (some m) 0))
  ∨ (deviceHasHandle s c ∧ ¬ (∃ dev m, deviceConsumeOk s c dev m) ∧
      e = some (BaseEvent.error ErrorKind.effectFromOlderAnswer) ∧ t = s)
  ∨ (¬ deviceHasHandle s c ∧
      e = some (BaseEvent.error ErrorKind.accessWithoutHandle) ∧ t = s)

/-- The consume rule lifted to act in any context. -/
def deviceConsumeRule : GroupRule := inAnyContext deviceConsumeRuleAt

/-- Fill only the deviceConsume field of a group rule record. -/
def deviceConsumeRules (r : GroupRules) : GroupRules := { r with deviceConsume := deviceConsumeRule }

/-- Lending passes a usable handle from one live context to another. -/
def deviceLendOk (s : BaseSystem) (c d : Ref.Ctx) (cap : Ref.Cap) : Prop :=
  hasContext s c ∧ hasContext s d ∧ Ref.Usable s.toRef c cap

/-- Lend a device handle under a revocation contract: a checked grant, or the release error for a
    handle that is freed or foreign. -/
def deviceLendRuleAt (c : Ref.Ctx) : GroupRule := fun s e t =>
  (∃ (d : Ref.Ctx) (cap : Ref.Cap),
      deviceLendOk s c d cap ∧
      e = some (BaseEvent.ref (Ref.Step.grant c d cap none)) ∧
      t = s.applyStep (Ref.Step.grant c d cap none))
  ∨ (¬ (∃ d cap, deviceLendOk s c d cap) ∧
      e = some (BaseEvent.error ErrorKind.releaseOfFreedOrForeign) ∧ t = s)

/-- The lend rule lifted to act in any context. -/
def deviceLendRule : GroupRule := inAnyContext deviceLendRuleAt

/-- Fill only the deviceLend field of a group rule record. -/
def deviceLendRules (r : GroupRules) : GroupRules := { r with deviceLend := deviceLendRule }

/-- Taking back requires the recipient to hold a usable handle and a high cell already erased. -/
def deviceTakeBackOk (s : BaseSystem) (c d : Ref.Ctx) (cap : Ref.Cap) : Prop :=
  hasContext s c ∧ hasContext s d ∧ Ref.Usable s.toRef d cap ∧
    (∀ cell, s.shared.cells cap.loc = some cell → 0 < cell.label → s.shared.word cap.loc = 0)

/-- The reference step of a take-back: erase, then quarantine, through the holder's handle. -/
def deviceTakeBackStep (d : Ref.Ctx) (cap : Ref.Cap) : Ref.Step := Ref.Step.takeBack d cap

/-- Reclaim a lent handle with the real `Ref.Step.takeBack`, or report the release error for an
    absent handle. -/
def deviceTakeBackRuleAt (c : Ref.Ctx) : GroupRule := fun s e t =>
  (∃ (d : Ref.Ctx) (cap : Ref.Cap),
      deviceTakeBackOk s c d cap ∧
      e = some (.ref (deviceTakeBackStep d cap)) ∧
      t = s.applyStep (deviceTakeBackStep d cap))
  ∨ (¬ (∃ d cap, deviceTakeBackOk s c d cap) ∧
      e = some (BaseEvent.error ErrorKind.releaseOfFreedOrForeign) ∧ t = s)

/-- The take-back rule lifted to act in any context. -/
def deviceTakeBackRule : GroupRule := inAnyContext deviceTakeBackRuleAt

/-- Fill only the deviceTakeBack field of a group rule record. -/
def deviceTakeBackRules (r : GroupRules) : GroupRules :=
  { r with deviceTakeBack := deviceTakeBackRule }

/-- A successful take-back satisfies the reference erasure-order guarantee. -/
theorem deviceTakeBack_order (s : BaseSystem) (c d : Ref.Ctx) (cap : Ref.Cap)
    (h : deviceTakeBackOk s c d cap) :
    Ref.takeBackOrderAt s.toRef (deviceTakeBackStep d cap) := by
  rcases h with ⟨_, _, husable, herase⟩
  rcases husable with ⟨_, cell, hcell, _, _⟩
  simp only [BaseSystem.toRef] at hcell
  simp only [deviceTakeBackStep, Ref.takeBackOrderAt]
  intro cell' hcell'
  rw [hcell] at hcell'
  injection hcell' with hc'
  subst cell'
  exact herase cell hcell

/-- A successful take-back emits the reference step, projects onto its application and satisfies
    `Ref.takeBackOrderAt`; an error leaves the state unchanged. -/
def DeviceTakeBackAussage : Prop :=
  ∀ s c e t, deviceTakeBackRuleAt c s e t →
    (∃ d cap, deviceTakeBackOk s c d cap ∧
      e = some (.ref (deviceTakeBackStep d cap)) ∧
      t.toRef = Ref.Step.apply s.toRef (deviceTakeBackStep d cap) ∧
      Ref.takeBackOrderAt s.toRef (deviceTakeBackStep d cap) ∧
      RefGuarantees s.toRef (deviceTakeBackStep d cap)) ∨
    (∃ k : ErrorKind, e = some (.error k) ∧ t = s)

theorem deviceTakeBack : DeviceTakeBackAussage := by
  intro s c e t hr
  rcases hr with ⟨d, cap, hok, he, ht⟩ | ⟨_, he, ht⟩
  · left
    refine ⟨d, cap, hok, he, ?_, deviceTakeBack_order s c d cap hok, ?_⟩
    · rw [ht]
      exact toRef_applyStep s _
    · rcases hok with ⟨_, _, husable, _⟩
      unfold RefGuarantees
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa only [deviceTakeBackStep, Ref.memorySafeAt] using husable
      · simp only [deviceTakeBackStep, Ref.toctouFreeAt]
      · simp only [deviceTakeBackStep, Ref.leakFreeAt]
      · simp only [deviceTakeBackStep, Ref.noDownFlowAt]
      · simp only [deviceTakeBackStep, Ref.cryptoHygienicAt]
      · simp only [deviceTakeBackStep, Ref.erasureAt]
      · simp only [deviceTakeBackStep, Ref.confinementAt]
  · exact Or.inr ⟨ErrorKind.releaseOfFreedOrForeign, he, ht⟩

/-- The take-back premise is jointly satisfiable: two live contexts, an erased high handle. -/
theorem deviceTakeBack_erfuellbar : ∃ (s : BaseSystem) (c d : Ref.Ctx) (cap : Ref.Cap),
    deviceTakeBackOk s c d cap := by
  let cell : Ref.Cell :=
    { size := 1, owner := 0, gen := 0, label := 1, kind := .data, purpose := 0, state := .live }
  let cap : Ref.Cap := { loc := 10, gen := 0, write := true }
  let s : BaseSystem :=
    { contexts := fun c => if c = 0 then some c0 else if c = 1 then some c0 else none
      domain := fun c => c
      status := fun _ => .running
      shared := { (Shared.empty (fun c => c)) with
        cells := fun b => if b = 10 then some cell else none
        held := fun c => if c = 1 then [cap] else [] } }
  refine ⟨s, 0, 1, cap, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (if (0 : Nat) = 0 then some c0 else if 0 = 1 then some c0 else none) ≠ none
    rw [if_pos rfl]
    exact Option.some_ne_none c0
  · change (if (1 : Nat) = 0 then some c0 else if 1 = 1 then some c0 else none) ≠ none
    rw [if_neg (by omega), if_pos rfl]
    exact Option.some_ne_none c0
  · refine ⟨?_, ?_⟩
    · simp only [s, BaseSystem.toRef, if_pos, cap, List.mem_singleton]
    · refine ⟨cell, ?_, ?_, ?_⟩
      · simp only [s, BaseSystem.toRef, cap, if_pos]
      · simp only [cell]
      · simp only [cap, cell]
  · intro cell' hcell'
    simp only [s, if_pos] at hcell'
    injection hcell' with hc
    subst cell'
    simp only [s, Shared.empty]

end Gabbro.Core.Base.Impl
