module

public import Core.Sicherheit.Base.Impl.System.ToRef
public import Core.Sicherheit.Ref.Properties

/-
  Shared machinery for the memory group: writing a reference step back into the projection, one
  guarded rule shape, and its generic proofs (toRef compatibility, an error channel with no `Ref`
  step, completeness of the two-case split, and a frame statement over `Shared`). Every memory rule
  is an instance of `memStepRule`; only its step shape, property and error-kind selector differ.

  An error step is invisible to `Ref` (it invents no reference step). It marks the reference step that
  would violate the property, or a construct `Ref` has no step for at all; it never changes state.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl.Memory

open Gabbro.Core.Ref

/-- Apply a reference step to the projection of a base system and write every `Ref` field back. Fields
    `Ref` has no vocabulary for (contexts, scheduling status, locks, questions, devices, core
    assignment) are carried over unchanged. -/
def applyRefStep (s : BaseSystem) (step : Ref.Step) : BaseSystem :=
  let st' := step.apply s.toRef
  { s with
    domain := st'.dom
    shared := { s.shared with
      cells := st'.cells
      word := st'.word
      held := st'.held
      events := st'.events
      answered := st'.answered
      elapsed := st'.elapsed
      noncesSeen := st'.noncesSeen
      ended := st'.ended
      locks := st'.locks
      refLockQueue := st'.lockQueue
      asked := st'.asked
      status := st'.status
      refCoreOf := st'.coreOf
      durable := st'.durable
      devPhase := st'.devPhase
      declared := st'.declared
      groupMembers := st'.groupMembers
      barriersReached := st'.barriersReached } }

/-- The projection after a written-back step is exactly the reference successor. -/
theorem applyRefStep_toRef (s : BaseSystem) (step : Ref.Step) :
    (applyRefStep s step).toRef = step.apply s.toRef := by
  rfl

/-- The acting context of the step still exists. -/
def contextAlive (s : BaseSystem) (step : Ref.Step) : Prop :=
  ∃ cfg, s.contexts (step.ctx) = some cfg

/-- Memory safety of the step in the state before it. -/
def stepMemorySafe (s : BaseSystem) (step : Ref.Step) : Prop :=
  Ref.memorySafeAt s.toRef step

/-- Race freedom of the events already recorded before the step. -/
def stepRaceFree (s : BaseSystem) (step : Ref.Step) : Prop :=
  ∀ i j, ¬ Ref.Race s.shared.events i j

/-- An effect never rests on an answer that a newer answer has replaced. -/
def stepToctouFree (s : BaseSystem) (step : Ref.Step) : Prop :=
  Ref.toctouFreeAt s.toRef step

/-- A data access never touches a cell of key material. -/
def stepCryptoHygienic (s : BaseSystem) (step : Ref.Step) : Prop :=
  Ref.cryptoHygienicAt s.toRef step

/-- A grant passes only a handle the granting context can use. -/
def stepConfinement (s : BaseSystem) (step : Ref.Step) : Prop :=
  Ref.confinementAt s.toRef step

/-- Access property: memory safe, no recorded race, an answer-supported access uses the newest answer,
    and no key cell is read or written as data. -/
def accessProp (s : BaseSystem) (step : Ref.Step) : Prop :=
  stepMemorySafe s step ∧ stepRaceFree s step ∧ stepToctouFree s step ∧ stepCryptoHygienic s step

/-- Region property: a new allocation overlaps no live one, a release uses a usable handle, and no
    recorded race is present. -/
def regionProp (s : BaseSystem) (step : Ref.Step) : Prop :=
  stepMemorySafe s step ∧ stepRaceFree s step

/-- Transfer property: memory safe, newest answer, confined. -/
def transferProp (s : BaseSystem) (step : Ref.Step) : Prop :=
  stepMemorySafe s step ∧ stepToctouFree s step ∧ stepConfinement s step

/-- The success precondition: a live acting context, the construct's step shape and its property. -/
def memGuard (shape : Ref.Step → Prop) (prop : BaseSystem → Ref.Step → Prop)
    (s : BaseSystem) (step : Ref.Step) : Prop :=
  contextAlive s step ∧ shape step ∧ prop s step

/-- A non-atomic access reports a race; an atomic one without a usable handle reports missing authority. -/
def accessErrorKind : BaseSystem → Ref.Step → ErrorKind
  | _, .access _ _ ev _ _ =>
      match ev.order with
      | .na => .racyNonAtomicAccess
      | _ => .accessWithoutHandle
  | _, _ => .accessWithoutHandle

/-- `Ref` has no alloc-overlap error kind; the closest named error is missing authority. -/
def allocErrorKind : BaseSystem → Ref.Step → ErrorKind := fun _ _ => .accessWithoutHandle

/-- Releasing a freed or foreign object. -/
def releaseErrorKind : BaseSystem → Ref.Step → ErrorKind := fun _ _ => .releaseOfFreedOrForeign

/-- An effect authorised by an answer reports a stale answer when the transfer fails; authority
    otherwise. -/
def transferErrorKind : BaseSystem → Ref.Step → ErrorKind
  | _, .grant _ _ _ (some _) => .effectFromOlderAnswer
  | _, _ => .accessWithoutHandle

/-- One guarded rule for a fixed reference step. Success writes the step back and emits it; failure
    emits an error and leaves the system unchanged. These are the only two cases. -/
def memStepRule (shape : Ref.Step → Prop) (prop : BaseSystem → Ref.Step → Prop)
    (kind : BaseSystem → Ref.Step → ErrorKind) (step : Ref.Step) : GroupRule :=
  fun s e t =>
    (memGuard shape prop s step ∧ e = some (.ref step) ∧ t = applyRefStep s step) ∨
    (¬ memGuard shape prop s step ∧ e = some (.error (kind s step)) ∧ t = s)

/-- A rule over any step of the construct's shape. -/
def memRule (shape : Ref.Step → Prop) (prop : BaseSystem → Ref.Step → Prop)
    (kind : BaseSystem → Ref.Step → ErrorKind) : GroupRule :=
  fun s e t => ∃ step, memStepRule shape prop kind step s e t

/-- A silent rule for a construct `Ref` has no step for: no event, no state change. -/
def silentRule : GroupRule := fun s e t => e = none ∧ t = s

theorem memStepRule_success (shape prop kind) (s : BaseSystem) (step : Ref.Step)
    (h : memGuard shape prop s step) :
    memStepRule shape prop kind step s (some (.ref step)) (applyRefStep s step) :=
  Or.inl ⟨h, rfl, rfl⟩

theorem memStepRule_error (shape prop kind) (s : BaseSystem) (step : Ref.Step)
    (h : ¬ memGuard shape prop s step) :
    memStepRule shape prop kind step s (some (.error (kind s step))) s :=
  Or.inr ⟨h, rfl, rfl⟩

/-- The error step occurs exactly when the success precondition is violated; there is no third case. -/
theorem memStepRule_error_iff (shape prop kind) (s t : BaseSystem) (step : Ref.Step) :
    memStepRule shape prop kind step s (some (.error (kind s step))) t ↔
      ¬ memGuard shape prop s step ∧ t = s := by
  constructor
  · intro h
    rcases h with h | h
    · cases h.2.1
    · exact ⟨h.1, h.2.2⟩
  · intro h
    exact Or.inr ⟨h.1, rfl, h.2⟩

/-- A successful step projects to the reference successor and satisfies the construct's property. -/
theorem memStepRule_toRef (shape : Ref.Step → Prop) (prop : BaseSystem → Ref.Step → Prop)
    (_kind : BaseSystem → Ref.Step → ErrorKind) (s : BaseSystem) (step : Ref.Step)
    (h : memGuard shape prop s step) :
    (applyRefStep s step).toRef = step.apply s.toRef ∧
      BaseEvent.toRef (.ref step) = some step ∧ prop s step :=
  ⟨applyRefStep_toRef s step, rfl, h.2.2⟩

/-- An error step invents no reference step; it marks the violating step and keeps the state. -/
theorem memStepRule_error_toRef (shape prop kind) (s : BaseSystem) (step : Ref.Step)
    (h : ¬ memGuard shape prop s step) :
    memStepRule shape prop kind step s (some (.error (kind s step))) s ∧
      BaseEvent.toRef (.error (kind s step)) = none := by
  exact ⟨memStepRule_error shape prop kind s step h, rfl⟩

/-- Frame: only the `Ref` fields of `Shared` change; contexts, status and the other shared fields do not. -/
theorem memStepRule_frame (shape prop kind) (s t : BaseSystem) (step : Ref.Step)
    (e : Option BaseEvent) (h : memStepRule shape prop kind step s e t) :
    t.contexts = s.contexts ∧ t.status = s.status ∧
      t.shared.lockOwner = s.shared.lockOwner ∧ t.shared.lockQueue = s.shared.lockQueue ∧
      t.shared.questions = s.shared.questions ∧ t.shared.devices = s.shared.devices ∧
      t.shared.coreOf = s.shared.coreOf := by
  rcases h with h | h
  · rw [h.2.2]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [h.2.2]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Gabbro.Core.Base.Impl.Memory
