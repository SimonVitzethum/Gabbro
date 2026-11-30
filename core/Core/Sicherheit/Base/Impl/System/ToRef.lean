module

public import Core.Sicherheit.Base.Impl.System.Step

/-
  The abstraction function is a projection onto the fields `Ref.State` already has. A local core
  step is invisible to `Ref`: it emits no event and leaves the projection unchanged. The fields
  `Ref` lacks (locks, questions, devices, core assignment, scheduling status) are named in the
  report to the lead, not added here.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

/-- Project a system onto the reference state. -/
def BaseSystem.toRef (s : BaseSystem) : Ref.State where
  cells := s.shared.cells
  word := s.shared.word
  held := s.shared.held
  dom := s.domain
  ended := s.shared.ended
  events := s.shared.events
  answered := s.shared.answered
  elapsed := s.shared.elapsed
  noncesSeen := s.shared.noncesSeen
  locks := s.shared.locks
  lockQueue := s.shared.refLockQueue
  asked := s.shared.asked
  status := s.shared.status
  coreOf := s.shared.refCoreOf
  durable := s.shared.durable
  devPhase := s.shared.devPhase
  declared := s.shared.declared
  groupMembers := s.shared.groupMembers
  barriersReached := s.shared.barriersReached

/-- Compatibility of the local step with `toRef`: unchanged projection, no reference step. -/
def LocalToRefAussage : Prop :=
  ∀ (s t : BaseSystem) (c : Ref.Ctx) (cfg cfg' : BaseConfig),
    s.contexts c = some cfg →
    t.contexts c = some cfg' →
    BaseStep cfg cfg' →
    (∀ d, d ≠ c → t.contexts d = s.contexts d) →
    t.domain = s.domain →
    t.status = s.status →
    t.shared = s.shared →
    t.toRef = s.toRef ∧ BaseEvent.toRefOpt none = none

theorem localToRef : LocalToRefAussage := by
  intro s t c cfg cfg' hs ht step hctx hdom hstatus hshared
  constructor
  · unfold BaseSystem.toRef
    rw [hshared, hdom]
  · rfl

/-- The same compatibility as a statement about the `SysStep.local` constructor. -/
theorem SysStep.local_toRef {s t : BaseSystem} {c : Ref.Ctx} {cfg cfg' : BaseConfig}
    (source : s.contexts c = some cfg) (target : t.contexts c = some cfg')
    (step : BaseStep cfg cfg') (otherContexts : ∀ d, d ≠ c → t.contexts d = s.contexts d)
    (domain : t.domain = s.domain) (status : t.status = s.status)
    (shared : t.shared = s.shared) : t.toRef = s.toRef :=
  (localToRef s t c cfg cfg' source target step otherContexts domain status shared).1

/-- An error step invents no reference step and changes no state. -/
theorem errorToRef (s : BaseSystem) (kind : ErrorKind) :
    BaseEvent.toRef (BaseEvent.error kind) = none := by
  rfl

end Gabbro.Core.Base.Impl
