module

public import Core.Trusted.Ideal
public import Core.Trusted.Axiomatic.Behaviour

/-
  Machine B as the ideal construction reads it, without machine A. A state is the events that have happened,
  in the order of their indices; a step adds the next event of an execution of the program that starts with
  them, labelled without its duration and clock value and with whether it is visible. A step is the
  environment's when its event is (an answer arriving, a fault, a crash, an event of an outside party), and
  visible when the environment makes it or, as in A (`visibleTo`), another context or the outside can see
  it: every event but a plain access to a cell no share has passed on, the creation of a cell, the release of
  a cell no share has passed on, the check of a clause and a tick.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- A share among the events `evs` passed on the cell at `loc`. -/
def sharedIn (evs : List Ev) (loc : Nat) : Bool :=
  evs.any fun e => match e with
    | .share _ _ h => h.base == loc
    | _ => false

/-- Another context or the outside can see the event after the events `evs`, as A's `visibleTo`. -/
def visibleAfter (evs : List Ev) : Ev → Bool
  | .access h e _ _ => e.order.atomic || sharedIn evs h.base
  | .alloc .. => false
  | .free _ h _ => sharedIn evs h.base
  | .clause .. => false
  | .tick .. => false
  | _ => true

/-- The event is the environment's: an answer arriving, a fault, a crash or an event of an outside party. -/
def Ev.ofEnv (outside : Ctx → Bool) : Ev → Bool
  | .recv .. => true
  | .fault .. => true
  | .crash => true
  | e => outside e.ctx

/-- The first events of `x`, in the order of their indices, are `evs`. -/
def Execution.StartsWith (x : Execution) (evs : List Ev) : Prop :=
  evs.length ≤ x.size ∧ ∀ i, i < evs.length → x.event i = evs[i]?

/-- The executions `E` with outside parties `outside` as an implementation machine of the ideal
    construction: a step adds the next event of an execution in `E` that starts with the events so far. -/
def implB (E : Execution → Prop) (outside : Ctx → Bool) : IdealRun.Impl where
  State := List Ev
  Label := Ev × Bool
  step evs l evs' := ∃ e x, E x ∧ x.StartsWith (evs ++ [e]) ∧ evs' = evs ++ [e] ∧
    l = some (e.untimed, e.ofEnv outside || visibleAfter evs e)
  actor _ l := match l with
    | some (e, _) => if e.ofEnv outside then none else some e.ctx
    | none => none
  visible l := match l with
    | some (_, v) => v
    | none => false
  error _ := False

end Gabbro.Core.Axiomatic
