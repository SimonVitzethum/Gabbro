module

public import Core.Sicherheit.Base.Impl.System.State

/-
  Events use `Ref.Step` itself, not a second set of constructor names. An error is the only extra
  event: it is invisible to `Ref` because the reference machine is a trace semantics without error
  steps (PERFECT-MODEL §3.5 asks `Impl` for them; §2.7 defines the guarantees on `Ref` only).
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

/-- The error steps of PERFECT-MODEL §3.5. -/
inductive ErrorKind where
  | accessWithoutHandle
  | racyNonAtomicAccess
  | releaseOfFreedOrForeign
  | effectFromOlderAnswer
  | brokenLockDiscipline
  deriving DecidableEq

/-- A system event: a reference step, or an error step. -/
inductive BaseEvent where
  | ref (step : Ref.Step)
  | error (kind : ErrorKind)

/-- The reference step of an event, if it has one; an error invents no reference step. -/
def BaseEvent.toRef : BaseEvent → Option Ref.Step
  | .ref step => some step
  | .error _ => none

/-- The reference step of an optional event. -/
def BaseEvent.toRefOpt : Option BaseEvent → Option Ref.Step
  | none => none
  | some event => event.toRef

end Gabbro.Core.Base.Impl
