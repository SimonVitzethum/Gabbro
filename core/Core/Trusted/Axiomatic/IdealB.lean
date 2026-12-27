module
public import Core.Trusted.Ideal
public import Core.Trusted.Axiomatic.Behaviour
/- Machine B as the refinement reads it. -/
@[expose] public section
namespace Gabbro.Core.Axiomatic
open Gabbro.Core.Ref
/-- A share, grant or forced exit among `evs` passed on the cell at `loc`, as A's `sharedCells`. -/
def sharedIn (evs : List Ev) (loc : Nat) : Bool :=
  evs.any fun e => match e with
    | .share _ _ h _ => h.base == loc
    | .grant _ _ h _ _ => h.base == loc
    | .preempt _ _ hs shp => hs.any fun h => h.base == loc
    | _ => false
/-- The word `l` lies in the durable region `dur`, as A's `State.inDurable`. -/
def inDurableB (dur : Option (Nat × Nat)) (l : Nat) : Bool :=
  match dur with
  | some (b, n) => decide (b ≤ l ∧ l < b + n)
  | none => false
/-- As A's `visibleTo` after `evs` (durable stores count): an access or an erasure of a cell that was ever shared, a
    wrap of or into a shared cell, a constant-time check on shared cells and a cryptographic step on shared cells are
    visible; those on cells only their context holds are private; the erasure of a revoked cell is visible. As on A
    (`readsOthers`) an access or a cryptographic step that cites an answer is visible, and so is whatever changes or
    reads the memory shape: a creation, a refused creation or start, a free, a quarantine, a revocation, a
    protection. A tick is visible exactly when its instruction reads. -/
def visibleAfter (dur : Option (Nat × Nat)) (evs : List Ev) : Ev → Bool
  | .access h e auth _ => auth.isSome || e.order.atomic || sharedIn evs h.base || (e.kind.writes && inDurableB dur
      e.loc)
  | .erase _ h => sharedIn evs h.base || evs.any fun e => match e with
      | .revoke _ h' _ => h'.base == h.base && h'.gen == h.gen | _ => false
  | .wrap _ key dest => sharedIn evs key.base || sharedIn evs dest
  | .ctEq _ a b _ _ _ _ => sharedIn evs a.base || sharedIn evs b.base
  | .crypto _ key nonce _ auth _ _ =>
      auth.isSome || sharedIn evs key.base || (match nonce with | some (l, _) => sharedIn evs l | none => false)
  | .tick _ _ rd => rd
  | .clause .. | .glitch .. | .glitchPc .. | .touch .. | .spec .. => false
  | _ => true
/-- The event is the environment's, as on A: an answer, an event of the hardware or of an undeclared party
    (`Ev.ofHw`), a transient run, a register fault, a reset, or an event of an outside party. -/
def Ev.ofEnv (outside : Ctx → Bool) : Ev → Bool
  | .recv .. | .spec .. | .glitch .. | .glitchPc .. | .undSet .. | .resetDev .. => true
  | e => e.ofHw || outside e.ctx
/-- Shown after `evs`, as in A: a transient run is hidden. -/
def Ev.shown (outside : Ctx → Bool) (dur : Option (Nat × Nat)) (evs : List Ev) : Ev → Bool
  | .spec .. => false
  | e => e.ofEnv outside || visibleAfter dur evs e
/-- The first events of `x`, read untimed, are `evs` read untimed. -/
def Execution.StartsWithUntimed (x : Execution) (evs : List Ev) : Prop :=
  ∀ i, i < evs.length → (x.event i).map Ev.untimed = (evs[i]?.map Ev.untimed)
/-- An event after `evs` creates, ends, passes on or accesses the word at `a`: the extent of the cell for an event on
    a whole cell. False for what holds no word and for the hardware's own events, which other legs judge: a fault, a
    write-back, transient runs, the bare observations of rows 25 and 26. -/
def Ev.touchesAt (evs : List Ev) (e : Ev) (a : Nat) : Bool :=
  match e with
  | .alloc _ base size .. | .allocFresh _ base size .. => decide (base ≤ a ∧ a < base + size)
  | .free _ h .. | .erase _ h | .persist _ h | .quarantine _ h _ | .revoke _ h _ | .protect _ h _
    | .grant _ _ h .. | .share _ _ h _ => coversIn evs h a
  | .access _ ev .. | .devWrite _ ev | .drainDevTo _ ev _ => ev.loc == a
  | .crypto _ key nonce .. => coversIn evs key a || nonce.any fun n => n.1 == a
  | .wrap _ key dest => coversIn evs key a || dest == a
  | .ctEq _ x y .. => x.base == a || y.base == a
  | .drainDev l | .undRead l _ | .undWrite l _ => l == a
  | .resetDev _ => true
  | _ => false
/-- Executions `E` of a code as a machine: a step adds the next event of an execution. A preempt forces its context
    out, a crash ends every context, and so does a restore, which puts each back where the snapshot left it. An
    instruction's effect, tick and touch are separate events of one unit. -/
def implB (E : Execution → Prop) (outside : Ctx → Bool) (dur : Option (Nat × Nat)) : IdealRun.Impl where
  State := List Ev
  Label := Ev × Bool
  step evs l evs' := ∃ e x, E x ∧ x.StartsWithUntimed (evs ++ [e]) ∧ evs' = evs ++ [e] ∧
    l = some (e, e.shown outside dur evs)
  actor l := l.bind fun p => if p.1.ofEnv outside then none else some p.1.ctx
  visible l := match l with
    | some (.fault .., _) | some (.glitch .., _) | some (.glitchPc .., _) => false
    | some (.preempt .., _) | some (.crash, _) | some (.crashWarm, _) => true
    | some (_, v) => v | none => false
  ends l c := match l with
    | some (.crash, _) | some (.crashWarm, _) | some (.restore .., _) => true
    | some (.preempt _ c' .., _) | some (.resetDev c', _) => c' == c
    | _ => false
  touches evs l a := match l with | some (e, _) => e.touchesAt evs a | none => false
end Gabbro.Core.Axiomatic
