module

public import Core.Trusted.Ideal
public import Core.Trusted.Axiomatic.Behaviour

/-
  Machine B as the ideal construction reads it, without machine A. A state is the events that have happened,
  in the order of their indices; a step adds the next event of an execution of the program that starts with
  them, labelled without its duration and with whether it is visible. A step is the
  environment's when its event is (an answer arriving, a fault, a crash, a transient run, a touch of the
  outside, a write-back of the cache, an event of an outside party), and visible when the environment makes
  it, a transient run and a fault excepted, or, as in A, another context or the outside can see it or it reads what others write: every event
  but a plain access to a cell no share has passed on (a store to the durable region excepted), the check of a
  clause, a touch, and a tick before which
  nothing another party wrote reached its context.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- A share, a grant or a forced exit among the events `evs` passed on the cell at `loc`, as A's
    `sharedCells`: by address, through later cells there and through a crash, since a party keeps a mapping it was
    given. -/
def sharedIn (evs : List Ev) (loc : Nat) : Bool :=
  evs.any fun e => match e with
    | .share _ _ h => h.base == loc
    | .grant _ _ h _ => h.base == loc
    | .preempt _ _ hs => hs.any fun h => h.base == loc
    | _ => false

/-- Since the last tick of context `c` among the events `evs` an answer, a granted or a shared handle, or the
    handles of a context it forced out reached `c`: what a `take` or a `pick` reads, which another party wrote. -/
def arrivedSince (evs : List Ev) (c : Ctx) : Bool :=
  (evs.reverse.takeWhile fun e => match e with
    | .tick c' _ => c' != c
    | _ => true).any fun e => match e with
    | .recv c' _ => c' == c
    | .grant _ d _ _ => d == c
    | .share _ d _ => d == c
    | .preempt c₀ _ _ => c₀ == c
    | _ => false

/-- The word `l` lies in the durable region `dur`, as A's `State.inDurable`. -/
def inDurableB (dur : Option (Nat × Nat)) (l : Nat) : Bool :=
  match dur with
  | some (b, n) => decide (b ≤ l ∧ l < b + n)
  | none => false

/-- Another context or the outside can see the event after the events `evs`, as A's `visibleTo`, and a store
    to the durable region `dur` is visible, as A shows it (`readsOthers`: the cache and a crash read it); the tick of
    an instruction of `c` is visible when something another party wrote reached `c` since its last tick, as
    A shows a step that reads what others write (`readsOthers`): a `take` or a `pick` never reads, inside one
    unit of the ideal run, an answer or a handle that arrived after the unit began. -/
def visibleAfter (dur : Option (Nat × Nat)) (evs : List Ev) : Ev → Bool
  | .access h e _ _ => e.order.atomic || sharedIn evs h.base || (e.kind.writes && inDurableB dur e.loc)
  | .clause .. => false
  | .glitch .. => false
  | .tick c _ => arrivedSince evs c
  | .touch .. => false
  | .spec .. => false
  | _ => true

/-- The event is the environment's: an answer arriving, a fault of memory or of a register, a crash, a
    transient run of the hardware, a touch of the outside, a write-back of the cache or an event of an outside
    party. -/
def Ev.ofEnv (outside : Ctx → Bool) : Ev → Bool
  | .recv .. => true
  | .fault .. => true
  | .crash => true
  | .spec .. => true
  | .noise .. => true
  | .writeBack .. => true
  | .glitch .. => true
  | e => outside e.ctx

/-- The step adding the event after the events `evs` is visible, as in A: a step of the environment but a
    transient run, which nobody sees, and a step of the program that another context or the outside can
    see (`implB` hides faults). -/
def Ev.shown (outside : Ctx → Bool) (dur : Option (Nat × Nat)) (evs : List Ev) : Ev → Bool
  | .spec .. => false
  | e => e.ofEnv outside || visibleAfter dur evs e

/-- The first events of `x`, in the order of their indices, are `evs`. -/
def Execution.StartsWith (x : Execution) (evs : List Ev) : Prop :=
  evs.length ≤ x.size ∧ ∀ i, i < evs.length → x.event i = evs[i]?

/-- An event creates, ends or accesses the cell or word at `a`. -/
def Ev.touchesAt : Ev → Nat → Bool
  | .alloc _ base size .., a => decide (base ≤ a ∧ a < base + size)
  | .free _ h _, a => h.base == a
  | .access h e _ _, a => e.loc == a
  | .erase _ h, a => h.base == a
  | .endCtx _, _ => true
  | .fault l _, a => l == a
  | .writeBack l, a => l == a
  | _, _ => false

/-- The executions `E` with outside parties `outside` and durable region `dur` as an implementation machine of the ideal
    construction: a step adds the next event of an execution in `E` that starts with the events so far; a
    fault of memory or of a register is an error step of the environment, which may strike inside a unit; a
    transient run is a probe of its context; a forced exit and a crash are visible; two states are equivalent
    when they hold the same events as multisets (the ideal run reorders whole units). -/
def implB (E : Execution → Prop) (outside : Ctx → Bool) (dur : Option (Nat × Nat)) : IdealRun.Impl where
  State := List Ev
  Label := Ev × Bool
  step evs l evs' := ∃ e x, E x ∧ x.StartsWith (evs ++ [e]) ∧ evs' = evs ++ [e] ∧
    l = some (e.untimed, e.shown outside dur evs)
  actor _ l := match l with
    | some (e, _) => if e.ofEnv outside then none else some e.ctx
    | none => none
  visible l := match l with
    | some (.fault .., _) => false
    | some (.glitch .., _) => false
    | some (.preempt .., _) => true
    | some (.crash, _) => true
    | some (_, v) => v
    | none => false
  error l := match l with
    | some (.fault .., _) => true
    | some (.glitch .., _) => true
    | _ => false
  probe l := match l with
    | some (.spec c .., _) => some c
    | _ => none
  equiv a b := a.Perm b
  equiv_refl _ := List.Perm.refl _
  faultLoc l := match l with
    | some (.fault a _, _) => some a
    | _ => none
  touches l a := match l with
    | some (e, _) => e.touchesAt a
    | none => false
  strikes l := match l with
    | some (.glitch c .., _) => some c
    | _ => none
  forces l := match l with
    | some (.preempt _ c' _, _) => some c'
    | _ => none
  endsAll l := match l with
    | some (.crash, _) => true
    | _ => false
  forces_visible := by
    intro l c h
    cases l with
    | none => cases h
    | some p =>
        obtain ⟨e, v⟩ := p
        cases e <;> first | rfl | cases h
  endsAll_visible := by
    intro l h
    cases l with
    | none => cases h
    | some p =>
        obtain ⟨e, v⟩ := p
        cases e <;> first | rfl | cases h

end Gabbro.Core.Axiomatic
