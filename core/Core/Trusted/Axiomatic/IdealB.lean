module
public import Core.Trusted.Ideal
public import Core.Trusted.Axiomatic.Behaviour
/- Machine B as the ideal construction reads it. -/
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
/-- An answer, grant, share or forced exit reaches `c`. -/
def Ev.arrivesTo (c : Ctx) : Ev → Bool
  | .recv c' _ => c' == c | .grant _ d _ _ => d == c | .share _ d _ => d == c
  | .preempt c₀ _ _ => c₀ == c | _ => false
/-- `e` is the effect of an instruction of `c`: no tick, touch, answer, transient run or hardware event. -/
def Ev.effectsOf (c : Ctx) : Ev → Bool
  | .tick .. | .touch .. | .recv .. | .spec .. | .glitch .. => false | e => e.ctx == c && !e.ofHw
/-- `e` is `c`'s tick. -/
def Ev.tickFor (c : Ctx) : Ev → Bool | .tick c' _ => c' == c | _ => false
/-- `e` is `c`'s touch. -/
def Ev.touchOf (c : Ctx) : Ev → Bool | .touch c' _ _ => c' == c | _ => false
/-- The backward scan for `arrivedSince`: mode `0` skips the middle of the open instruction, mode `1` counts
arrivals after the previous instruction's tick, mode `3` holds arrivals past that tick until the previous
effect decides, mode `2` is done. -/
def arrivedStep (c : Ctx) : (Nat × Bool × Bool) → Ev → (Nat × Bool × Bool)
  | (2, a, b), _ => (2, a, b)
  | (_, a, b), .crash => (2, a, b)
  | (0, a, _), e => if e.effectsOf c then (1, false, false)
    else if e.touchOf c then (1, a, false) else if e.arrivesTo c then (0, true, false) else (0, a, false)
  | (1, a, _), e => if e.effectsOf c then (2, a, false)
    else if e.tickFor c then (3, a, false) else if e.arrivesTo c then (1, true, false) else (1, a, false)
  | (_, a, b), e => if e.effectsOf c then (2, a || b, b)
    else if e.touchOf c then (2, a, b) else if e.arrivesTo c then (3, a, true) else (3, a, b)
/-- Since the reading point of `c`'s previous instruction an answer, grant, share or forced-out handles
reached `c` before the running instruction's effect, or before its tick for a silent one. -/
def arrivedSince (evs : List Ev) (c : Ctx) : Bool :=
  (evs.reverse.foldl (arrivedStep c) (0, false, false)).2.1
/-- `c` has an instruction open in `evs`: its effect or tick stands there, its touch does not; a crash
closes every open instruction, answers and transient runs pass. -/
def openInstr (outside : Ctx → Bool) (evs : List Ev) (c : Ctx) : Bool :=
  evs.foldl (fun open e => match e with
    | .touch c' _ _ => if c' == c then false else open
    | .tick c' _ => if c' == c && !outside c then true else open
    | .crash => false
    | .recv .. | .spec .. | .glitch .. | .fault .. | .noise .. | .writeBack .. => open
    | _ => if e.ctx == c && !e.ofEnv outside then true else open) false
/-- The word `l` lies in the durable region `dur`, as A's `State.inDurable`. -/
def inDurableB (dur : Option (Nat × Nat)) (l : Nat) : Bool :=
  match dur with
  | some (b, n) => decide (b ≤ l ∧ l < b + n)
  | none => false
/-- Another context or the outside can see the event after `evs`, as A's `visibleTo` (a durable store counts
as A's `readsOthers`); a tick is visible for arrivals before the running instruction's reading point. -/
def visibleAfter (dur : Option (Nat × Nat)) (evs : List Ev) : Ev → Bool
  | .access h e _ _ => e.order.atomic || sharedIn evs h.base || (e.kind.writes && inDurableB dur e.loc)
  | .clause .. => false
  | .glitch .. => false
  | .tick c _ => arrivedSince evs c
  | .touch .. => false
  | .spec .. => false
  | _ => true
/-- The event is the environment's: answer, fault, crash, transient run, noise, write-back or outside party. -/
def Ev.ofEnv (outside : Ctx → Bool) : Ev → Bool
  | .recv .. => true
  | .fault .. => true
  | .crash => true
  | .spec .. => true
  | .noise .. => true
  | .writeBack .. => true
  | .glitch .. => true
  | e => outside e.ctx
/-- Shown after `evs`, as in A (transient runs hidden here; `implB` shows them as probes). -/
def Ev.shown (outside : Ctx → Bool) (dur : Option (Nat × Nat)) (evs : List Ev) : Ev → Bool
  | .spec .. => false
  | e => e.ofEnv outside || visibleAfter dur evs e
/-- The first events of `x`, read untimed, are `evs` read untimed. -/
def Execution.StartsWithUntimed (x : Execution) (evs : List Ev) : Prop :=
  ∀ i, i < evs.length → (x.event i).map Ev.untimed = (evs[i]?.map Ev.untimed)
/-- Every execution continuing `a` untimedly continues `b` untimedly with the same untimed suffix
    and the same shown flags at the corresponding positions. -/
def ContinuesUntimed (E : Execution → Prop) (outside : Ctx → Bool) (dur : Option (Nat × Nat))
    (a b : List Ev) : Prop :=
  ∀ x, E x → x.StartsWithUntimed a → ∃ y, E y ∧ y.StartsWithUntimed b ∧
    (∀ k, (y.event (b.length + k)).map Ev.untimed = (x.event (a.length + k)).map Ev.untimed) ∧
    (∀ k e e', x.event (a.length + k) = some e → y.event (b.length + k) = some e' →
      e'.shown outside dur (b ++ (List.range k).filterMap (fun j => y.event (b.length + j))) =
        e.shown outside dur (a ++ (List.range k).filterMap (fun j => x.event (a.length + j))))
/-- An event creates, ends or accesses the cell or word at `a`; a whole-cell event touches from its base up. -/
def Ev.touchesAt (e : Ev) (a : Nat) : Bool :=
  match e with
  | .alloc _ base size .. => decide (base ≤ a ∧ a < base + size)
  | .free _ h _ | .erase _ h | .persist _ h | .quarantine _ h | .revoke _ h | .protect _ h
    | .grant _ _ h _ | .share _ _ h => h.base ≤ a
  | .access _ ev _ _ => ev.loc == a
  | .crypto _ key nonce .. => key.base ≤ a ||
      (match nonce with | some (l, _) => l == a | none => false)
  | .wrap _ key dest => key.base ≤ a || dest == a
  | .ctEq _ x y .. => x.base == a || y.base == a
  | .fault l _ => l == a
  | .writeBack l => l == a
  | .endCtx _ | .preempt .. | .spec .. | .switchDomain .. => true
  | _ => false
/-- An event `x` changes the state machine B's transient run `e` reads. -/
def Ev.probeTouchesEv (p x : Ev) : Bool :=
  match p with
  | .spec c .. => match x with
    | .recv d _ | .glitch d .. | .protect d _ | .switchDomain d _ | .endCtx d => d == c
    | .grant _ d _ _ | .share _ d _ | .spawn _ d _ => d == c
    | .access _ e .. => e.kind.writes
    | .alloc .. | .free .. | .erase .. | .persist .. | .quarantine .. | .revoke .. | .crypto ..
      | .wrap .. | .fault .. | .writeBack .. | .preempt .. | .tick .. | .touch .. | .noise ..
      | .spec .. | .crash => true
    | _ => false
  | _ => false
/-- Executions `E` as a machine: a step adds the next event; faults are errors, transient runs probes,
a preempt forces its context out, a crash ends every context. -/
def implB (E : Execution → Prop) (outside : Ctx → Bool) (dur : Option (Nat × Nat)) : IdealRun.Impl where
  State := List Ev
  Label := Ev × Bool
  step evs l evs' := ∃ e x, E x ∧ x.StartsWithUntimed (evs ++ [e]) ∧ evs' = evs ++ [e] ∧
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
  mid evs l := match l with
    | some (.recv c _, _) => if openInstr outside evs c then some c else none
    | _ => none
  equiv a b := (a.map Ev.untimed).Perm (b.map Ev.untimed) ∧
    (∀ c, (a.filter fun e => e.ctx == c).map Ev.untimed =
      (b.filter fun e => e.ctx == c).map Ev.untimed) ∧
    ContinuesUntimed E outside dur a b ∧ ContinuesUntimed E outside dur b a
  faultLoc l := match l with
    | some (.fault a _, _) => some a
    | _ => none
  touches l a := match l with
    | some (e, _) => e.touchesAt a
    | none => false
  probeTouches e x := match e, x with
    | some (pe, _), some (xe, _) => pe.probeTouchesEv xe
    | _, _ => true
  strikes l := match l with
    | some (.glitch c .., _) => some c
    | _ => none
  forces l := match l with
    | some (.preempt _ c' _, _) => some c'
    | _ => none
  endsAll l := match l with
    | some (.crash, _) => true
    | _ => false
end Gabbro.Core.Axiomatic
