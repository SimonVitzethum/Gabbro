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
    | .share _ _ h _ => h.base == loc
    | .grant _ _ h _ _ => h.base == loc
    | .preempt _ _ hs shp => hs.any fun h => h.base == loc
    | _ => false
/-- The word `l` lies in the durable region `dur`, as A's `State.inDurable`. -/
def inDurableB (dur : Option (Nat × Nat)) (l : Nat) : Bool :=
  match dur with
  | some (b, n) => decide (b ≤ l ∧ l < b + n)
  | none => false
/-- As A's `visibleTo` after `evs` (durable stores count): an access, or a creation, free, erasure,
    quarantine, revoke or protection of a cell that was ever shared, a wrap into a shared cell, a constant-time
    check on shared cells and a cryptographic step on shared cells are visible; those on cells only their
    context holds are private, as on A; a creation and a free are always visible, as on A (`readsOthers`),
    since either changes the memory shape every other context's allocation reads; a tick is visible exactly
    when its instruction reads. -/
def visibleAfter (dur : Option (Nat × Nat)) (evs : List Ev) : Ev → Bool
  | .access h e _ _ => e.order.atomic || sharedIn evs h.base || (e.kind.writes && inDurableB dur e.loc)
  | .alloc _ base _ _ _ _ _ _ _ _ _ => true
  | .free _ h _ _ => true
  | .erase _ h => sharedIn evs h.base
  | .quarantine _ h shp => sharedIn evs h.base
  | .revoke _ h shp => sharedIn evs h.base
  | .protect _ h _ => sharedIn evs h.base
  | .wrap _ _ dest => sharedIn evs dest
  | .ctEq _ a b _ _ _ => sharedIn evs a.base || sharedIn evs b.base
  | .crypto _ key nonce _ _ _ _ =>
      sharedIn evs key.base || (match nonce with | some (l, _) => sharedIn evs l | none => false)
  | .tick _ _ rd => rd
  | .clause .. | .glitch .. | .touch .. | .spec .. => false
  | _ => true
/-- The event is the environment's: answer, fault, crash, transient run, noise, write-back,
    device drain or outside party. -/
def Ev.ofEnv (outside : Ctx → Bool) : Ev → Bool
  | .recv .. | .fault .. | .crash | .spec .. => true
  | .noise .. | .writeBack .. | .drainDev .. | .glitch .. => true
  | e => outside e.ctx
/-- Shown after `evs`, as in A (transient runs hidden here; `implB` shows them as probes). -/
def Ev.shown (outside : Ctx → Bool) (dur : Option (Nat × Nat)) (evs : List Ev) : Ev → Bool
  | .spec .. => false
  | e => e.ofEnv outside || visibleAfter dur evs e

/-- An event reads an answer its context received, as A's instructions that read received answers:
    an access, send or grant citing an answer, or a cryptographic step citing the answer that chose it. -/
def Ev.readsAnswer : Ev → Bool
  | .access _ _ (some _) _ => true
  | .access _ _ none _ => false
  | .send _ _ _ _ (some _) => true
  | .send _ _ _ _ none => false
  | .grant _ _ _ (some _) _ => true
  | .grant _ _ _ none _ => false
  | .crypto _ _ _ _ (some _) _ _ => true
  | .crypto _ _ _ _ none _ _ => false
  | _ => false
/-- An instruction reads an answer its context received, as A's `Instr.readsReceived`, written here for B. -/
def readsAnswerInstrB : Instr → Bool
  | .take .. => true
  | .store _ _ _ _ _ _ (some _) => true
  | .send _ _ _ _ _ (some _) => true
  | .grant _ _ (some _) => true
  | .crypto _ _ _ (some _) => true
  | _ => false

/-- From `pc`, over successors (`Instr.succs`) and the transient fall-through of a `jump`, an instruction
    reading an answer is reachable, as A's `InstrReachReads`, written here for B. -/
inductive ReachReadsB (code : Code) : Nat → Prop where
  | here {pc : Nat} {i : Instr} : code.instr pc = some i → readsAnswerInstrB i = true →
      ReachReadsB code pc
  | step {pc q : Nat} {i : Instr} : code.instr pc = some i → q ∈ i.succs pc →
      ReachReadsB code q → ReachReadsB code pc
  | stepT {pc t : Nat} : code.instr pc = some (.jump t) → ReachReadsB code (pc + 1) →
      ReachReadsB code pc

/-- Whether any event of `c` in `evs` since the last crash reads an answer: a crash closes the start, so
    only the events after the last one count. A `take` (and a `pick`) has no effect event that reads an
    answer -- it reads at its tick -- so this fold does not see it; an entry-reachable `take`/`pick` is
    instead covered by the future condition in `implB.midCan` (no answer-reading instruction reachable
    from the entry), which bars the middle step whenever such an instruction is reachable, executed or
    not. -/
def readsAnswerSinceCrash (evs : List Ev) (c : Ctx) : Bool :=
  evs.foldl (fun st e => match e with
    | .crash => false
    | _ => st || (e.ctx == c && e.readsAnswer)) false

/-- `c` has an instruction open in `evs` (effect/tick present); only a crash closes it, a touch does not. -/
def openInstr (outside : Ctx → Bool) (evs : List Ev) (c : Ctx) : Bool :=
  evs.foldl (fun st e => match e with
    | .touch .. => st
    | .tick c' _ _ => if c' == c && !outside c then true else st
    | .crash => false
    | .recv .. | .spec .. | .glitch .. | .fault .. | .noise .. | .writeBack .. => st
    | _ => if e.ctx == c && !e.ofEnv outside then true else st) false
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
  | .free _ h _ _ | .erase _ h | .persist _ h | .quarantine _ h shp | .revoke _ h shp | .protect _ h _
    | .grant _ _ h _ _ | .share _ _ h _ => h.base ≤ a
  | .access _ ev _ _ => ev.loc == a
  | .crypto _ key nonce .. => key.base ≤ a ||
      (match nonce with | some (l, _) => l == a | none => false)
  | .wrap _ key dest => key.base ≤ a || dest == a
  | .ctEq _ x y .. => x.base == a || y.base == a
  | .fault l _ => l == a
  | .writeBack l => l == a
  | .endCtx _ shp | .preempt .. | .spec .. | .switchDomain .. => true
  | _ => false
/-- An event `x` changes the state machine B's transient run `e` reads. -/
def Ev.probeTouchesEv (p x : Ev) : Bool :=
  match p with
  | .spec c .. => match x with
    | .recv d _ | .glitch d .. | .protect d _ _ | .switchDomain d _ shp | .endCtx d shp => d == c
    | .grant _ d _ _ _ | .share _ d _ _ | .spawn _ d _ => d == c
    | .access _ e .. => e.kind.writes
    | .alloc .. | .free .. | .erase .. | .persist .. | .quarantine .. | .revoke .. | .crypto ..
      | .wrap .. | .fault .. | .writeBack .. | .preempt .. | .tick .. | .touch .. | .noise ..
      | .spec .. | .crash => true
    | _ => false
  | _ => false
open Classical in
/-- Executions `E` of `code` as a machine: a step adds the next event; faults are errors, transient runs
probes, a preempt forces its context out, a crash ends every context. Over B an instruction's effect,
tick and touch are separate events, so an environment event between them can stand inside the unit
only as a middle step: an answer arriving while an instruction of `c` is open is a middle step
exactly when `c` has an instruction open, no event of `c` since the last crash reads an answer, and
no instruction reading an answer is reachable in `code` from its entry address (the reachable
over-approximation the event list carries; A's `midACan` reads from the current address and
additionally requires that `c` received none and took none this start). The future condition also
covers an entry-reachable `take`/`pick`, which `readsAnswerSinceCrash` does not see (it reads at its
tick, with no answer-reading effect event): whenever such an instruction is reachable from the
entry, the answer is no middle step, executed or not. Noise and a write-back arriving while an
instruction is open are middle steps likewise, over A (`midACan` under its open unit) as here. An
answer and a device drain have no middle-step counterpart over A: there they have no event between
an instruction's effect and its touch to stand in, so they stand in the middle run (`om`) of a split
around the unit instead; here, where effect, tick and touch are separate events, both are middle
steps (the drain under an open instruction only). -/
noncomputable def implB (code : Code) (E : Execution → Prop) (outside : Ctx → Bool)
    (dur : Option (Nat × Nat)) : IdealRun.Impl where
  State := List Ev
  Label := Ev × Bool
  step evs l evs' := ∃ e x, E x ∧ x.StartsWithUntimed (evs ++ [e]) ∧ evs' = evs ++ [e] ∧
    l = some (e.untimed, e.shown outside dur evs)
  actor _ l := match l with
    | some (e, _) => if e.ofEnv outside then none else some e.ctx
    | none => none
  visible l := match l with
    | some (.fault .., _) | some (.glitch .., _) => false
    | some (.preempt .., _) | some (.crash, _) => true
    | some (_, v) => v | none => false
  error l := match l with | some (.fault .., _) | some (.glitch .., _) => true | _ => false
  probe l := match l with | some (.spec c .., _) => some c | _ => none
  midCan evs l c := match l with
    | some (.recv c' _, _) => c' == c && openInstr outside evs c &&
        !readsAnswerSinceCrash evs c && !decide (ReachReadsB code (code.entry c))
    | some (.noise _ _, _) => openInstr outside evs c
    | some (.writeBack _, _) => openInstr outside evs c
    | some (.drainDev _, _) => openInstr outside evs c
    | _ => false
  equiv a b := (a.map Ev.untimed).Perm (b.map Ev.untimed) ∧
    (∀ c, (a.filter fun e => e.ctx == c).map Ev.untimed =
      (b.filter fun e => e.ctx == c).map Ev.untimed) ∧
    ContinuesUntimed E outside dur a b ∧ ContinuesUntimed E outside dur b a
  faultLoc l := match l with | some (.fault a _, _) => some a | _ => none
  touches l a := match l with | some (e, _) => e.touchesAt a | none => false
  probeTouches e x := match e, x with
    | some (pe, _), some (xe, _) => pe.probeTouchesEv xe | _, _ => true
  strikes l := match l with | some (.glitch c .., _) => some c | _ => none
  forces l := match l with | some (.preempt _ c' _ shp, _) => some c' | _ => none
  endsAll l := match l with | some (.crash, _) => true | _ => false
end Gabbro.Core.Axiomatic
