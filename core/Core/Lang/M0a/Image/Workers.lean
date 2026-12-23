module

public import Core.Lang.M0a.Image.Shape

/-
  Where the code of a worker begins. The rule for a form sees the text of that form alone, and a start needs the address
  of the code it starts; so the first form is the header with the code of context `0`, which sees every entry line and
  its own length, only context `0` starts others, and the code of each worker is filled up to `workerRoom` instructions.
  All three are limits of this stage: `accepts` keeps them by the refusals `start-in-worker` and `worker-too-long`, and
  no theorem has them as a premise.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core

/-- The instructions every worker has room for. -/
def workerRoom : Nat := 2 ^ 12

/-- The code `c` filled up to `workerRoom` with instructions no run reaches. -/
def padded (c : SCode) : SCode := c ++ plain (List.replicate (workerRoom - c.length) (.movRI .rax 0))

/-- The address of the code at entry line `l`, where the first form has `own` instructions and lines up to `first`. -/
def workerAddress (own first l : Nat) : Nat := own + workerRoom * (l - first)

theorem padded_length {c : SCode} (h : c.length ≤ workerRoom) : (padded c).length = workerRoom := by
  rw [padded, plain, List.length_append, List.length_map, List.length_replicate]
  exact Nat.add_sub_cancel' h

/-- The declaration is no worker, or one whose code starts no context. -/
def Item.startsNone (i : Item) : Bool := i.kind != .worker || !i.body.starts

/-- The declaration is no worker, or one whose code has room; `num` gives the numbers of channels and questions. -/
def Item.fits (num : Name → Nat) (i : Item) : Bool :=
  i.kind != .worker || decide (((i.body.low num [] 0).1.app (.atom .stop .done)).fullImage.length ≤ workerRoom)

end Gabbro.Core.Lang.M0a
