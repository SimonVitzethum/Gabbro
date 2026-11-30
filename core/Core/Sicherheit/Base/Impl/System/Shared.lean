module

public import Core.Sicherheit.Ref.Machine

/-
  The state shared by every context of the base implementation. Its memory, authority, event and time
  fields use the vocabulary of `Gabbro.Core.Ref`, so `BaseSystem.toRef` is a projection and never a
  second translation of the same concepts. Locks, outside questions, devices and core assignment are
  named here because the group rules need them; `Ref.State` does not carry them yet, which is reported
  as a gap to the lead-owned reference draft.
-/

@[expose] public section

namespace Gabbro.Core.Base.Impl

/-- An outside question: the asking context, the question id and the label of its data. -/
structure BQuestion where
  ctx : Ref.Ctx
  qid : Nat
  label : Ref.Label
  deriving DecidableEq

/-- The one state shared by all contexts. -/
structure Shared where
  cells : Ref.Loc → Option Ref.Cell
  word : Ref.Loc → Nat
  held : Ref.Ctx → List Ref.Cap
  events : List Ref.Event
  answered : List Ref.Msg
  elapsed : Ref.Domain → Nat
  noncesSeen : List (Ref.Loc × Nat)
  ended : Ref.Ctx → Bool
  lockOwner : Nat → Option Ref.Ctx
  lockQueue : Nat → List Ref.Ctx
  questions : List BQuestion
  devices : Nat → Nat
  coreOf : Ref.Ctx → Nat

/-- The empty shared state: no memory, no authority, no effects, no locks and no questions. -/
def Shared.empty (coreOf : Ref.Ctx → Nat) : Shared where
  cells := fun _ => none
  word := fun _ => 0
  held := fun _ => []
  events := []
  answered := []
  elapsed := fun _ => 0
  noncesSeen := []
  ended := fun _ => false
  lockOwner := fun _ => none
  lockQueue := fun _ => []
  questions := []
  devices := fun _ => 0
  coreOf := coreOf

end Gabbro.Core.Base.Impl
