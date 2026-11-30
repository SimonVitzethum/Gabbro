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
  locks : Ref.Lock → Option (Ref.Ctx × Nat)
  refLockQueue : Ref.Lock → List Ref.Ctx
  refCoreOf : Ref.Ctx → Nat
  asked : List Nat
  status : Ref.Ctx → Ref.Status
  durable : Ref.Loc → Nat
  devPhase : Ref.Dev → Ref.Phase
  declared : List Nat
  groupMembers : Ref.GroupId → List Ref.Ctx
  barriersReached : Ref.GroupId → List Ref.Ctx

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
  locks := fun _ => none
  refLockQueue := fun _ => []
  refCoreOf := fun _ => 0
  asked := []
  status := fun _ => Ref.Status.running
  durable := fun _ => 0
  devPhase := fun _ => 0
  declared := []
  groupMembers := fun _ => []
  barriersReached := fun _ => []

end Gabbro.Core.Base.Impl
