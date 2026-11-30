module

public import Core.Sicherheit.Base.Impl.System.Group.External.DeviceProofs

/-
  Device control forms. A phase transition changes only the device register, a gap field of
  `Shared`, so it emits no reference step and is marked invisible to `Ref`. Consuming a device
  answer is a `Ref.access` authorised by the answer, so `toctouFreeAt` applies. Lending and taking
  back move the handle with `Ref.Step.grant`, with confinement at the granting context.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

/-- A phase transition needs a writable device handle. -/
def deviceTransitionOk (s : BaseSystem) (c : Ref.Ctx) (dev : Nat) : Prop :=
  devCapWrite s c dev

/-- Move a device to its next phase, or refuse an access without a usable handle. The reference
    machine has no device step: this event is invisible to `Ref` and the gap is reported. -/
def deviceTransitionRuleAt (c : Ref.Ctx) : GroupRule := fun s e t =>
  (∃ (dev next : Nat),
      deviceTransitionOk s c dev ∧ e = none ∧
      t = { s with shared := { s.shared with devices := Ref.upd s.shared.devices dev next } })
  ∨ (¬ (∃ dev, deviceTransitionOk s c dev) ∧
      e = some (BaseEvent.error ErrorKind.accessWithoutHandle) ∧ t = s)

/-- The transition rule lifted to act in any context. -/
def deviceTransitionRule : GroupRule := inAnyContext deviceTransitionRuleAt

/-- Fill only the deviceTransition field of a group rule record. -/
def deviceTransitionRules (r : GroupRules) : GroupRules :=
  { r with deviceTransition := deviceTransitionRule }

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

/-- Taking back requires the recipient to hold a usable handle. -/
def deviceTakeBackOk (s : BaseSystem) (c d : Ref.Ctx) (cap : Ref.Cap) : Prop :=
  hasContext s c ∧ hasContext s d ∧ Ref.Usable s.toRef d cap

/-- Reclaim a lent handle: a checked grant back, or the release error for an absent handle. -/
def deviceTakeBackRuleAt (c : Ref.Ctx) : GroupRule := fun s e t =>
  (∃ (d : Ref.Ctx) (cap : Ref.Cap),
      deviceTakeBackOk s c d cap ∧
      e = some (BaseEvent.ref (Ref.Step.grant d c cap none)) ∧
      t = s.applyStep (Ref.Step.grant d c cap none))
  ∨ (¬ (∃ d cap, deviceTakeBackOk s c d cap) ∧
      e = some (BaseEvent.error ErrorKind.releaseOfFreedOrForeign) ∧ t = s)

/-- The take-back rule lifted to act in any context. -/
def deviceTakeBackRule : GroupRule := inAnyContext deviceTakeBackRuleAt

/-- Fill only the deviceTakeBack field of a group rule record. -/
def deviceTakeBackRules (r : GroupRules) : GroupRules :=
  { r with deviceTakeBack := deviceTakeBackRule }

end Gabbro.Core.Base.Impl
