module

public import Core.Sicherheit.Base.Impl.System.ToRef
public import Core.Sicherheit.Ref.Properties

/-
  Shared helpers for the external group rules. `Shared.applyStep` copies the effect of a reference
  step into the shared state and leaves the fields that `Ref` does not project alone. The gap
  fields (locks, questions, devices, core assignment) stay owned by the system layer.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

/-- A context exists in the system. -/
def hasContext (s : BaseSystem) (c : Ref.Ctx) : Prop := ∃ cfg, s.contexts c = some cfg

/-- Remove one question from the question list. -/
def dropQuestion (questions : List BQuestion) (q : BQuestion) : List BQuestion :=
  questions.filter fun q' => q' ≠ q

/-- Copy a reference step onto a shared state. Only the fields `Ref.State` projects are rewritten. -/
def Shared.applyStep (sh : Shared) (dom : Ref.Ctx → Ref.Domain) (st : Ref.Step) : Shared :=
  let rs : Ref.State :=
    { cells := sh.cells, word := sh.word, held := sh.held, dom := dom, ended := sh.ended,
      events := sh.events, answered := sh.answered, elapsed := sh.elapsed, noncesSeen := sh.noncesSeen }
  let rs' := Ref.Step.apply rs st
  { sh with
    cells := rs'.cells, word := rs'.word, held := rs'.held, ended := rs'.ended,
    events := rs'.events, answered := rs'.answered, elapsed := rs'.elapsed,
    noncesSeen := rs'.noncesSeen }

/-- The projection after a copied step is exactly the reference step applied to the projection. -/
theorem toRef_applyStep (s : BaseSystem) (st : Ref.Step) :
    ({ s with shared := s.shared.applyStep s.domain st } : BaseSystem).toRef =
      Ref.Step.apply s.toRef st := by
  cases st <;> simp only [Shared.applyStep, BaseSystem.toRef, Ref.Step.apply, Ref.State.charge, Ref.State.mk.injEq]

/-- A copied step leaves every gap field of `Shared` unchanged. -/
theorem applyStep_gap (sh : Shared) (dom : Ref.Ctx → Ref.Domain) (st : Ref.Step) :
    let sh' := sh.applyStep dom st
    sh'.lockOwner = sh.lockOwner ∧ sh'.lockQueue = sh.lockQueue ∧
    sh'.questions = sh.questions ∧ sh'.devices = sh.devices ∧ sh'.coreOf = sh.coreOf := by
  dsimp only [Shared.applyStep]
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
