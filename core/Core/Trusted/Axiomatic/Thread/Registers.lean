module
public import Core.Trusted.Axiomatic.Vocabulary
public import Core.Trusted.Platform.Hardware
/- The registers of a context in B, and what the environment decides at an event that the event does not show. -/
@[expose] public section
namespace Gabbro.Core.Axiomatic
open Gabbro.Core.Ref
/-- What an executed instruction still owes: its tick, which charges the duration the instruction takes from
    the state `w` its domain's timing cell `cell` had when it ran (read once, at its event or, without one, at its
    context's next event: its tick, or an answer that reaches the context before it), and then its touch, which
    changes the state found there; `ticked` after the tick. -/
structure Pending where
  ins : Instr
  view : View
  touch : Touch
  cell : Nat
  w : Nat
  ticked : Bool
/-- The control of one context in B: its address and registers; a message register holds the event
    index of an answer together with the answer. -/
structure TCtl where
  pc : Nat
  reg : Reg → Nat
  cap : Reg → Handle
  msg : Reg → Option (Nat × Message)
  /-- The label of the value in each number register. -/
  lab : Reg → Nat
  capLab : Reg → Nat := fun _ => 0
  msgLab : Reg → Nat := fun _ => 0
  ctl : List (Nat × Nat) := []
  /-- The number register holds the direct result of a release function. -/
  rel : Reg → Bool
  /-- What the last instruction owes while its tick or its touch has not come yet. -/
  owed : Option Pending
/-- What the environment decides at an event that the event does not show, where an execution records it: the controls
    it leaves the contexts with (at a crash the ones they start again from, at a transient run the ones its samples of
    another context's registers find), and at a tick how many answers reached its context after the instruction ran. -/
structure Free where
  ctl : Ctx → TCtl
  late : Nat
end Gabbro.Core.Axiomatic
