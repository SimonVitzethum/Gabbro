module

public import Core.Sicherheit.Base.Impl.System.ToRef
public import Core.Sicherheit.Ref.Properties

/-
  Shared helpers for the external group rules. `BaseSystem.applyStep` copies a reference step onto
  the system and leaves the fields `Ref` does not project (locks, questions, devices, core
  assignment, scheduling status) alone. Those gap fields are owned by the system layer.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

/-- A context exists in the system. -/
def hasContext (s : BaseSystem) (c : Ref.Ctx) : Prop := ∃ cfg, s.contexts c = some cfg

/-- Remove one question from the question list. -/
def dropQuestion (questions : List BQuestion) (q : BQuestion) : List BQuestion :=
  questions.filter fun q' => q' ≠ q

/-- Overwrite the projected fields of a shared state with those of a reference state. -/
def Shared.copyFrom (sh : Shared) (rs : Ref.State) : Shared :=
  { sh with
    cells := rs.cells, word := rs.word, held := rs.held, ended := rs.ended,
    events := rs.events, answered := rs.answered, elapsed := rs.elapsed, noncesSeen := rs.noncesSeen,
    locks := rs.locks, refLockQueue := rs.lockQueue, asked := rs.asked, status := rs.status,
    refCoreOf := rs.coreOf, durable := rs.durable, devPhase := rs.devPhase, declared := rs.declared,
    groupMembers := rs.groupMembers, barriersReached := rs.barriersReached }

/-- Apply a reference step to a system; the gap fields survive unchanged. -/
def BaseSystem.applyStep (s : BaseSystem) (st : Ref.Step) : BaseSystem :=
  let rs' := Ref.Step.apply s.toRef st
  { s with domain := rs'.dom, shared := s.shared.copyFrom rs' }

/-- The projection after a copied step is exactly the reference step applied to the projection. -/
theorem toRef_applyStep (s : BaseSystem) (st : Ref.Step) :
    (s.applyStep st).toRef = Ref.Step.apply s.toRef st := by
  cases st <;> simp only [BaseSystem.applyStep, Shared.copyFrom, BaseSystem.toRef,
    Ref.Step.apply, Ref.State.charge, Ref.State.mk.injEq]

/-- A copied step leaves every gap field of `Shared` unchanged. -/
theorem applyStep_gap (sh : Shared) (rs : Ref.State) :
    let sh' := sh.copyFrom rs
    sh'.lockOwner = sh.lockOwner ∧ sh'.lockQueue = sh.lockQueue ∧
    sh'.questions = sh.questions ∧ sh'.devices = sh.devices ∧ sh'.coreOf = sh.coreOf := by
  dsimp only [Shared.copyFrom]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The compatibility obligation of an external rule: a reference event rewrites the projection as
    `Ref.Step.apply` and satisfies the trace guarantees; an error event invents no reference step and
    changes no state. -/
def ToRefCompatAussage (s t : BaseSystem) (e : Option BaseEvent) : Prop :=
  (∀ st, BaseEvent.toRefOpt e = some st →
     t.toRef = Ref.Step.apply s.toRef st ∧
     Ref.memorySafeAt s.toRef st ∧ Ref.toctouFreeAt s.toRef st ∧
     Ref.noDownFlowAt s.toRef st ∧ Ref.confinementAt s.toRef st) ∧
  (∀ k, e = some (BaseEvent.error k) → t = s)

/-- Lift a rule at one context into a rule that may act in any context. -/
def inAnyContext (f : Ref.Ctx → GroupRule) : GroupRule := fun s e t => ∃ c, f c s e t

/-- The projection of an error event is empty. -/
theorem error_toRef_none (kind : ErrorKind) :
    BaseEvent.toRef (BaseEvent.error kind) = none := by
  rfl

end Gabbro.Core.Base.Impl
