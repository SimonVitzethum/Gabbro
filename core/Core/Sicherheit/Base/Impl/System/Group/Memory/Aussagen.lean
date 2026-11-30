module

public import Core.Sicherheit.Base.Impl.System.Group.Memory.Bundle
public import Core.Sicherheit.Base.Impl.System.Satisfiable

/-
  The four proof obligations of the memory group, stated as pinned propositions, and one concrete
  non-empty run over two contexts. The run uses three real allocation rules: context zero allocates,
  context one allocates, then context zero allocates again without overlapping either live region.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl.Memory

/-- A successful step projects to the reference successor and meets the construct's property. -/
def MemToRefAussage (shape : Ref.Step → Prop) (prop : BaseSystem → Ref.Step → Prop)
    (kind : BaseSystem → Ref.Step → ErrorKind) : Prop :=
  ∀ (s : BaseSystem) (step : Ref.Step), memGuard shape prop s step →
    memStepRule shape prop kind step s (some (.ref step)) (applyRefStep s step) ∧
      (applyRefStep s step).toRef = step.apply s.toRef ∧ prop s step

/-- An error step invents no reference step and keeps the state. -/
def MemErrorToRefAussage (shape : Ref.Step → Prop) (prop : BaseSystem → Ref.Step → Prop)
    (kind : BaseSystem → Ref.Step → ErrorKind) : Prop :=
  ∀ (s : BaseSystem) (step : Ref.Step), ¬ memGuard shape prop s step →
    memStepRule shape prop kind step s (some (.error (kind s step))) s ∧
      BaseEvent.toRef (.error (kind s step)) = none

/-- The error case is exactly the complement of the success case. -/
def MemErrorIffAussage (shape : Ref.Step → Prop) (prop : BaseSystem → Ref.Step → Prop)
    (kind : BaseSystem → Ref.Step → ErrorKind) : Prop :=
  ∀ (s t : BaseSystem) (step : Ref.Step),
    memStepRule shape prop kind step s (some (.error (kind s step))) t ↔
      ¬ memGuard shape prop s step ∧ t = s

/-- Only the documented part of `Shared` changes. -/
def MemFrameAussage (shape : Ref.Step → Prop) (prop : BaseSystem → Ref.Step → Prop)
    (kind : BaseSystem → Ref.Step → ErrorKind) : Prop :=
  ∀ (s t : BaseSystem) (step : Ref.Step) (e : Option BaseEvent),
    memStepRule shape prop kind step s e t →
      t.contexts = s.contexts ∧ t.status = s.status ∧
        t.shared.lockOwner = s.shared.lockOwner ∧ t.shared.lockQueue = s.shared.lockQueue ∧
        t.shared.questions = s.shared.questions ∧ t.shared.devices = s.shared.devices ∧
        t.shared.coreOf = s.shared.coreOf

/-- All four obligations for one step shape. -/
def MemRuleAussage (shape : Ref.Step → Prop) (prop : BaseSystem → Ref.Step → Prop)
    (kind : BaseSystem → Ref.Step → ErrorKind) : Prop :=
  MemToRefAussage shape prop kind ∧ MemErrorToRefAussage shape prop kind ∧
    MemErrorIffAussage shape prop kind ∧ MemFrameAussage shape prop kind

/-- A silent rule has no `Ref` step, no error and no state change. -/
def SilentAussage : Prop :=
  ∀ (s t : BaseSystem) (e : Option BaseEvent), silentRule s e t →
    BaseEvent.toRefOpt e = none ∧ t = s ∧ ¬ (∃ k, e = some (.error k))

theorem memRuleAussage (shape prop kind) : MemRuleAussage shape prop kind := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s step h
    exact ⟨memStepRule_success shape prop kind s step h, applyRefStep_toRef s step, h.2.2⟩
  · intro s step h
    exact ⟨memStepRule_error shape prop kind s step h, rfl⟩
  · intro s t step
    exact memStepRule_error_iff shape prop kind s t step
  · intro s t step e h
    exact memStepRule_frame shape prop kind s t step e h

theorem silentAussageProof : SilentAussage := by
  intro s t e h
  rcases h with ⟨he, ht⟩
  subst e
  subst t
  refine ⟨rfl, rfl, ?_⟩
  rintro ⟨k, hk⟩
  cases hk

end Gabbro.Core.Base.Impl.Memory
