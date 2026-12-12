module

public import Core.Trusted.Ideal
public import Core.Trusted.Axiomatic.Behaviour

/-
  Machine B as the ideal construction reads it, without machine A. A state is the events that have happened,
  in index order; a step adds the next event of an execution starting with them, labelled untimed with its
  visibility. Environment steps are answers, faults, crashes, transient runs, outside touches, write-backs
  and outside parties' events; visibility follows A (`visibleAfter`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- A share, grant or forced exit among `evs` passed on the cell at `loc`, as A's `sharedCells`. -/
def sharedIn (evs : List Ev) (loc : Nat) : Bool :=
  evs.any fun e => match e with
    | .share _ _ h => h.base == loc
    | .grant _ _ h _ => h.base == loc
    | .preempt _ _ hs => hs.any fun h => h.base == loc
    | _ => false

/-- Since `c`'s last tick an answer, grant, share or forced-out handles reached `c` (what take/pick reads). -/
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

/-- Another context or the outside can see the event after `evs`, as A's `visibleTo` (a durable store
    counts, as A's `readsOthers`); the tick of `c` is visible when something another party wrote reached
    `c` since its last tick, so a `take`/`pick` never reads inside one unit what arrived after it began. -/
def visibleAfter (dur : Option (Nat × Nat)) (evs : List Ev) : Ev → Bool
  | .access h e _ _ => e.order.atomic || sharedIn evs h.base || (e.kind.writes && inDurableB dur e.loc)
  | .clause .. => false
  | .glitch .. => false
  | .tick c _ => arrivedSince evs c
  | .touch .. => false
  | .spec .. => false
  | _ => true

/-- The event is the environment's: answer, fault, crash, transient run, outside touch, write-back, or an
    outside party's event. -/
def Ev.ofEnv (outside : Ctx → Bool) : Ev → Bool
  | .recv .. => true
  | .fault .. => true
  | .crash => true
  | .spec .. => true
  | .noise .. => true
  | .writeBack .. => true
  | .glitch .. => true
  | e => outside e.ctx

/-- The step adding the event after `evs` is shown, as in A (transient runs and faults hidden here;
    `implB` shows transient runs as probes). -/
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

/-- Executions `E` as an implementation machine: a step adds the next event of an execution starting with
    the events so far; faults are error steps, transient runs probes; states equivalent as event multisets. -/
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
    intro l c h; cases l with
    | none => cases h
    | some p => obtain ⟨e, v⟩ := p; cases e <;> first | rfl | cases h
  endsAll_visible := by
    intro l h; cases l with
    | none => cases h
    | some p => obtain ⟨e, v⟩ := p; cases e <;> first | rfl | cases h

end Gabbro.Core.Axiomatic
