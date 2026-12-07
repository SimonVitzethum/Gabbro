module

public import Core.Trusted.Ideal
public import Core.Trusted.Axiomatic.Behaviour

/-
  Machine B as the ideal construction reads it, without machine A. A state is the events that have happened,
  in the order of their indices; a step adds the next event of an execution of the program that starts with
  them, labelled without its duration and clock value and with whether it is visible. A step is the
  environment's when its event is (an answer arriving, a fault, a crash, a transient run, a touch of the
  outside, a write-back of the cache, an event of an outside party; an answer for a context of the program is
  that context's, inside its unit), and visible when the environment makes it, a transient run and a fault
  excepted, or, as in A, another context or the outside can see it or it reads what others write: every event
  but a plain access to a cell no share has passed on, the check of a clause, a tick and a touch.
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
  | .clause .. => false
  | .tick .. => false
  | .touch .. => false
  | .spec .. => false
  | _ => true

/-- The event is the environment's: an answer arriving, a fault, a crash, a transient run of the hardware, a
    touch of the outside, a write-back of the cache or an event of an outside party. -/
def Ev.ofEnv (outside : Ctx → Bool) : Ev → Bool
  | .recv .. => true
  | .fault .. => true
  | .crash => true
  | .spec .. => true
  | .noise .. => true
  | .writeBack .. => true
  | e => outside e.ctx

/-- The step adding the event after the events `evs` is visible, as in A: a step of the environment but a
    transient run, which nobody sees, and a step of the program that another context or the outside can
    see (`implB` hides faults and the answers to contexts of the program). -/
def Ev.shown (outside : Ctx → Bool) (evs : List Ev) : Ev → Bool
  | .spec .. => false
  | e => e.ofEnv outside || visibleAfter evs e

/-- The first events of `x`, in the order of their indices, are `evs`. -/
def Execution.StartsWith (x : Execution) (evs : List Ev) : Prop :=
  evs.length ≤ x.size ∧ ∀ i, i < evs.length → x.event i = evs[i]?

/-- The executions `E` with outside parties `outside` as an implementation machine of the ideal
    construction: a step adds the next event of an execution in `E` that starts with the events so far; an
    answer arriving for a context of the program is a step of that context, inside its unit (a take reads it); a
    fault is an error step of the environment, which may strike inside a unit; the ideal run takes the same. -/
def implB (E : Execution → Prop) (outside : Ctx → Bool) : IdealRun.Impl where
  State := List Ev
  Label := Ev × Bool
  step evs l evs' := ∃ e x, E x ∧ x.StartsWith (evs ++ [e]) ∧ evs' = evs ++ [e] ∧
    l = some (e.untimed, e.shown outside evs)
  actor _ l := match l with
    | some (.recv c _, _) => if outside c then none else some c
    | some (e, _) => if e.ofEnv outside then none else some e.ctx
    | none => none
  visible l := match l with
    | some (.fault .., _) => false
    | some (.recv c _, _) => outside c
    | some (_, v) => v
    | none => false
  error l := match l with
    | some (.fault .., _) => true
    | _ => false

end Gabbro.Core.Axiomatic
