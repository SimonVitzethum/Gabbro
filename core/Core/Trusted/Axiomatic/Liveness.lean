module

public import Core.Trusted.Axiomatic.Execution
public import Core.Trusted.Axiomatic.Behaviour
public import Core.Trusted.Axiomatic.Sites

/-
  Progress over machine B. An execution of B is finite, so progress is stated as extension: once a context
  of the program has acted, every execution it reaches without a crash and without having ended, however
  the run went on, extends again, without a crash or a fault, to an execution of the same set in which that context
  advances: a synchronising event of it, as in A, so spinning on
  memory is no progress. An answer arriving for the context does not count as
  its acting, nor does an event of the hardware filed under it (a transient run, noise, a write-back), and the extension
  may not crash the machine to restart it: a deadlock or a wait that no
  answer can end is a violation.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- `y` extends `x`: it has the events of `x` at the same indices, with the same program order, hand-overs
    and starting domains among them, and possibly more events after them. (The start image is not an
    `Extends` component: a leg's execution set pins it, as `execsBFrom` pins `img0`/`ua0`.) -/
def Execution.Extends (x y : Execution) : Prop :=
  x.size ≤ y.size ∧ y.domain0 = x.domain0 ∧ (∀ i, i < x.size → y.event i = x.event i) ∧
    ∀ i j, i < x.size → j < x.size → (y.po i j ↔ x.po i j) ∧ (y.handoff i j ↔ x.handoff i j)

/-- The event is an action of its context: an instruction it executes. Answers arriving, faults of memory and
    of registers, crashes and the timing events of the hardware (touches, transient runs, noise, write-backs)
    are not, though `Ev.ctx` files the hardware's events under context 0. -/
def Ev.acts : Ev → Bool
  | .recv .. => false
  | .fault .. => false
  | .glitch .. => false
  | .crash => false
  | .crashWarm => false
  | e => !e.timing

/-- Context `c` acts in event `i`: an action of `c` (`Ev.acts`). -/
def Execution.ActsIn (x : Execution) (c i : Nat) : Prop :=
  ∃ e, x.event i = some e ∧ e.ctx = c ∧ e.acts = true

/-- An event that completes a synchronisation or reaches the outside, as A's `Step.synchronizes`: a context is
    started or ends, a message is sent, a question is asked, a handle is passed on to an outside party (never to a
    context of the program, so handing a handle around in a loop advances nothing); a join is none (joining a
    context that ended may repeat for ever). Memory accesses and
    locks are not among them, so spinning on a flag, with or without a lock in the loop, is no progress; nor is
    a forced exit, so a context that only forces others out does not advance by it. -/
def Ev.synchronizes (outside : Ctx → Bool) : Ev → Bool
  | .spawn .. => true
  | .endCtx .. => true
  | .send .. => true
  | .ask .. => true
  | .grant _ d _ _ _ => outside d
  | .share _ d _ _ => outside d
  | _ => false

/-- Context `c` advances in event `i`: a synchronising event of `c`. -/
def Execution.AdvancesIn (x : Execution) (outside : Ctx → Bool) (c i : Nat) : Prop :=
  ∃ e, x.event i = some e ∧ e.ctx = c ∧ e.synchronizes outside = true ∧
    ∀ d h, ((∃ a shp, e = .grant c d h a shp) ∨ ∃ shp, e = .share c d h shp) → ¬ x.Holds d h i

/-- Context `c` is started in `x` since the last crash, as A's `started`: it is context `0`, which every start
    begins with, or a spawn of it comes after the last crash. A context started is owed progress whether or not
    it has acted yet. -/
def Execution.StartedThisStart (x : Execution) (c : Ctx) : Prop :=
  c = 0 ∨ ∃ i c0 d, x.event i = some (.spawn c0 c d) ∧ ∀ k,
    i < k → x.event k ≠ some .crash ∧ x.event k ≠ some .crashWarm

/-- The domain of context `c` at its last action in `y`, which lies after the last crash, is `d`. -/
def Execution.LastDomain (y : Execution) (c : Ctx) (d : Nat) : Prop :=
  ∃ i, y.ActsIn c i ∧ (∀ k, i < k → y.event k ≠ some .crash ∧
    y.event k ≠ some .crashWarm) ∧ (∀ j, i < j → ¬ y.ActsIn c j) ∧ y.DomainAt c i d

/-- The domain of context `c` in `y` is `d`: its domain at its last action since the last crash, or, when it
    has not acted since, the domain it was started in (by its last spawn since the crash, or its starting domain
    for context `0` when no spawn of it came since). -/
def Execution.CurrentDomain (y : Execution) (c : Ctx) (d : Nat) : Prop :=
  y.LastDomain c d ∨ ((∀ i, y.ActsIn c i → ∃ k, i < k ∧ (y.event k = some .crash ∨ y.event k = some .crashWarm)) ∧
    ((∃ i c0, y.event i = some (.spawn c0 c d) ∧ (∀ k, i < k → y.event k ≠ some .crash ∧ y.event k ≠ some .crashWarm) ∧
        ∀ j c1 d', i < j → y.event j ≠ some (.spawn c1 c d')) ∨
      (c = 0 ∧ (∀ i c0 d', y.event i = some (.spawn c0 c d') → ∃ k, i < k ∧
        (y.event k = some .crash ∨ y.event k = some .crashWarm)) ∧
        y.domain0 c = d)))

/-- The event ends a step of A: the tick of an instruction, or an event of the outside or of the hardware,
    each a step of its own; the effect and the touch of an instruction belong to the step its tick ends. -/
def Ev.endsStep (outside : Ctx → Bool) : Ev → Bool
  | .tick .. => true
  | .touch .. => false
  | e => !(e.acts && !outside e.ctx)

/-- The number of steps of A the events of `z` from index `a` below index `b` make. -/
def Execution.stepsIn (z : Execution) (outside : Ctx → Bool) (a b : Nat) : Nat :=
  ((List.range (b - a)).filter fun j => (z.event (a + j)).any (Ev.endsStep outside)).length

/-- The number of steps of A the events a chain adds from step `a` below step `b` make. -/
def chainSteps (xs : Nat → Execution) (outside : Ctx → Bool) (a b : Nat) : Nat :=
  ((List.range (b - a)).filter fun j => ((xs (a + j + 1)).event (xs (a + j)).size).any (Ev.endsStep outside)).length

/-- Context `c` has not ended since the last crash in `y`: every end of it, and every forced exit of it, lies
    before a crash (as A's `ended`, which both set). -/
def Execution.NotEnded (y : Execution) (c : Ctx) : Prop :=
  ∀ i, (y.event i = some (.endCtx c) ∨ ∃ c₀ hs, y.event i = some (.preempt c₀ c hs)) →
    ∃ k, i < k ∧ (y.event k = some .crash ∨ y.event k = some .crashWarm)

/-- An infinite chain in `E`: each execution extends the one before by exactly one event. -/
def ChainB (E : Execution → Prop) (xs : Nat → Execution) : Prop :=
  ∀ n, E (xs n) ∧ (xs n).Extends (xs (n + 1)) ∧ (xs (n + 1)).size = (xs n).size + 1

/-- The event the chain adds at step `n`. -/
def chainEvent (xs : Nat → Execution) (n : Nat) : Option Ev := (xs (n + 1)).event (xs n).size

/-- Context `c` can act after `x` in `E`: some execution of `E` extends `x` by one action of `c`, or by the touch
    of its timing cell that its last instruction still owes (an instruction is done only with its touch). -/
def EnabledB (E : Execution → Prop) (x : Execution) (c : Ctx) : Prop :=
  ∃ y e, E y ∧ x.Extends y ∧ y.size = x.size + 1 ∧ y.event x.size = some e ∧ e.ctx = c ∧
    (e.acts = true ∨ ∃ cell w, e = .touch c cell w)

/-- A strongly fair chain: a context that can act again and again does act again and again. -/
def FairChainB (E : Execution → Prop) (xs : Nat → Execution) : Prop :=
  ∀ c, (∀ n, ∃ m, n ≤ m ∧ EnabledB E (xs m) c) → ∀ n, ∃ m e, n ≤ m ∧ chainEvent xs m = some e ∧ e.ctx = c ∧
    (e.acts = true ∨ ∃ cell w, e = .touch c cell w)

/-- A chain fair with bound `b`, counted in steps as A counts them (`chainSteps`, the outside parties
    `outside`): a context that can act throughout a stretch of fewer than `b` steps acts in it. -/
def BoundedFairChainB (E : Execution → Prop) (outside : Ctx → Bool) (b : Nat) (xs : Nat → Execution) : Prop :=
  0 < b → ∀ n c, (∀ m, n ≤ m → chainSteps xs outside n m < b → EnabledB E (xs m) c) →
    ∃ m e, n ≤ m ∧ chainSteps xs outside n m < b ∧ chainEvent xs m = some e ∧ e.ctx = c ∧
      (e.acts = true ∨ ∃ cell w, e = .touch c cell w)

/-- Context `c` waits for the outside at the end of `x`, as A's `Waiting`: following the code through its events it has
come to a take of a question it asked since the last crash, of which no answer has arrived since that it has not taken;
or to a lock another context holds since the last crash and that context waits for the outside; or to a join of a
context that has not ended since the last crash and waits for the outside; or to a load from a cell a declared device
(`device`) holds a handle to and may write, while the device itself waits for the outside at a take of a question it
asked since the last crash (and has taken every answer to it since), so a device that merely asked a question and then
waits on the program over memory excuses no poller; or it is at a forced exit whose victim holds a lock or a ticket for
one at the end of `x` and itself waits for the outside, so the guard of the exit blocks it. Every context of the chain
has not ended. A cycle of waits is no waiting for the outside: it is a deadlock. In the poll cases, the clause
`∀ f, x.Ends f h.base h.gen → f < n`, where `n` is the creation index the existential names, says the polled cell is
live at the end of `x`: no end of that base and generation lies at or after its creation (an end before the creation
belongs to an earlier incarnation and ends nothing here), and no crash lies at or after the creation either. -/
inductive Execution.WaitingB (x : Execution) (code : Code) (hw : Hw) (device : Ctx → Bool) : Ctx → Prop where
  | answer {c : Ctx} {evs : List (Nat × Ev)} {u : TCtl} {m q : Reg} :
      x.NotEnded c → x.EventsOf c evs → Visits x code hw c (TCtl.init code c) evs u [] → u.owed = none →
      code.instr u.pc = some (.take m q) →
      (∃ i, x.event i = some (.ask c (u.reg q)) ∧ ∀ k, i < k → x.event k ≠ some .crash ∧ x.event k ≠ some .crashWarm) →
      (∀ j msg, x.event j = some (.recv c msg) → msg.qid = u.reg q → (∃ k,
        j < k ∧ (x.event k = some .crash ∨ x.event k = some .crashWarm)) ∨
        ∃ j' msg', u.msg m = some (j', msg') ∧ msg'.qid = u.reg q ∧ (j' = j ∨ Hb x j j')) →
      (∀ j' msg', u.msg m = some (j', msg') → msg'.qid = u.reg q →
        ∃ i, j' < i ∧ x.event i = some (.ask c (u.reg q))) →
      x.WaitingB code hw device c
  | lock {c d : Ctx} {evs : List (Nat × Ev)} {u : TCtl} {lk rank : Nat} :
      x.NotEnded c → x.EventsOf c evs → Visits x code hw c (TCtl.init code c) evs u [] → u.owed = none →
      code.instr u.pc = some (.lock lk rank) →
      (∃ a r, x.event a = some (.lockAcquire d lk r) ∧ ∀ b, a < b → x.event b ≠ some (.lockRelease d lk) ∧
        x.event b ≠ some .crash ∧ x.event b ≠ some .crashWarm) →
      x.WaitingB code hw device d → x.WaitingB code hw device c
  | join {c : Ctx} {evs : List (Nat × Ev)} {u : TCtl} {r : Reg} :
      x.NotEnded c → x.EventsOf c evs → Visits x code hw c (TCtl.init code c) evs u [] → u.owed = none →
      code.instr u.pc = some (.join r) →
      (∀ e, (x.event e = some (.endCtx (u.reg r)) ∨ ∃ c₀ hs, x.event e = some (.preempt c₀ (u.reg r) hs)) →
        ∃ k, e < k ∧ (x.event k = some .crash ∨ x.event k = some .crashWarm)) →
      x.WaitingB code hw device (u.reg r) → x.WaitingB code hw device c
  | poll {c d : Ctx} {evs : List (Nat × Ev)} {u : TCtl} {r k off : Reg} {order : Order} {ty width : Nat} {h : Handle} :
      x.NotEnded c → x.EventsOf c evs → Visits x code hw c (TCtl.init code c) evs u [] → u.owed = none →
      code.instr u.pc = some (.load r k off order ty width) → d ≠ c → device d = true →
      u.cap k ∈ x.heldList c x.size →
      h ∈ x.heldList d x.size → h.write = true → h.base = (u.cap k).base → h.gen = (u.cap k).gen →
      (∃ n size owner label kind purpose, x.Created n h.base size h.gen owner label kind purpose ∧ u.reg off < size ∧
        (∀ f, x.Ends f h.base h.gen → f < n) ∧ (∀ k, (x.event k = some .crash ∨ x.event k = some .crashWarm) → k < n)) →
      x.WaitingB code hw device d →
      x.WaitingB code hw device c
  | pollAsked {c d : Ctx} {evs evs' : List (Nat × Ev)} {u u' : TCtl} {r k off : Reg} {order : Order} {ty width : Nat}
      {tm tq : Reg} {h : Handle} :
      x.NotEnded c → x.EventsOf c evs → Visits x code hw c (TCtl.init code c) evs u [] → u.owed = none →
      code.instr u.pc = some (.load r k off order ty width) → d ≠ c → device d = true →
      u.cap k ∈ x.heldList c x.size →
      h ∈ x.heldList d x.size → h.write = true → h.base = (u.cap k).base → h.gen = (u.cap k).gen →
      (∃ n size owner label kind purpose, x.Created n h.base size h.gen owner label kind purpose ∧ u.reg off < size ∧
        (∀ f, x.Ends f h.base h.gen → f < n) ∧ (∀ k, (x.event k = some .crash ∨ x.event k = some .crashWarm) → k < n)) →
      x.NotEnded d → x.StartedThisStart d → x.EventsOf d evs' →
      Visits x code hw d (TCtl.init code d) evs' u' [] → u'.owed = none →
      code.instr u'.pc = some (.take tm tq) →
      (∃ i, x.event i = some (.ask d (u'.reg tq)) ∧ ∀ k, i < k →
        x.event k ≠ some .crash ∧ x.event k ≠ some .crashWarm) →
      (∀ j msg, x.event j = some (.recv d msg) → msg.qid = u'.reg tq →
        (∃ k, j < k ∧ (x.event k = some .crash ∨ x.event k = some .crashWarm)) ∨
        ∃ j' msg', u'.msg tm = some (j', msg') ∧ msg'.qid = u'.reg tq ∧ (j' = j ∨ Hb x j j')) →
      (∀ j' msg', u'.msg tm = some (j', msg') → msg'.qid = u'.reg tq →
        ∃ i, j' < i ∧ x.event i = some (.ask d (u'.reg tq))) →
      x.WaitingB code hw device c
  | preempt {c : Ctx} {evs : List (Nat × Ev)} {u : TCtl} {r : Reg} :
      x.NotEnded c → x.EventsOf c evs → Visits x code hw c (TCtl.init code c) evs u [] → u.owed = none →
      code.instr u.pc = some (.preempt r) →
      ((∃ lk rk, x.locksAt x.size lk = some (u.reg r, rk)) ∨ ∃ lk, (x.ticketsAt x.size).1 (u.reg r) lk ≠ none) →
      x.WaitingB code hw device (u.reg r) → x.WaitingB code hw device c

/-- Progress over the set of executions `E` with outside parties `outside`. Once a context of the program
    is started since the last crash (as in A, whether or not it has acted yet), every execution in `E` it reaches
    without a crash and without having ended
    since, however the run went on, extends again, without a crash or a fault, to one in `E` in which the context
    advances
    with a synchronising event: no context is stuck for ever, so a deadlock is a violation. And on every infinite
    fair chain of executions in `E` with finitely many faults and crashes, a context started since the last crash that
    has not ended advances
    again, unless the context can never act again or the machine crashes between the anchor and the advance; waiting for
    the outside counts as
    advancing (`WaitingB`, as A's `Waiting`). As in A, where a crash leaves only context `0` started, progress
    is owed per start. -/
def ProgressesB (E : Execution → Prop) (code : Code) (hw : Hw) (outside device : Ctx → Bool) : Prop :=
  (∀ x, E x → ∀ c, outside c = false → x.StartedThisStart c → ∀ y, E y → x.Extends y →
    (∀ i, x.size ≤ i → y.event i ≠ some .crash ∧ y.event i ≠ some .crashWarm) →
      y.NotEnded c → y.WaitingB code hw device c ∨
    ∃ z, E z ∧ y.Extends z ∧ (∀ i, y.size ≤ i → z.event i ≠ some .crash ∧
      z.event i ≠ some .crashWarm ∧ (∀ l v, z.event i ≠ some (.fault l v)) ∧
      ∀ c' pc r v h, z.event i ≠ some (.glitch c' pc r v h)) ∧ ∃ i, y.size ≤ i ∧ z.AdvancesIn (fun d => outside d &&
        !device d) c i) ∧
  ∀ xs, ChainB E xs → FairChainB E xs → (∃ N, ∀ m, N ≤ m → (∀ l v, chainEvent xs m ≠ some (.fault l v)) ∧
    (∀ c pc r v h, chainEvent xs m ≠ some (.glitch c pc r v h)) ∧
      chainEvent xs m ≠ some .crash ∧ chainEvent xs m ≠ some .crashWarm) → ∀ n c, outside c =
      false → (xs n).StartedThisStart c → (xs n).NotEnded c →
    ∃ m, n ≤ m ∧ ((xs (m + 1)).AdvancesIn (fun d => outside d && !device d) c (xs m).size ∨
      (xs m).WaitingB code hw device c ∨ ¬ (xs m).NotEnded c ∨ ∃ t, n ≤ t ∧ t ≤ m ∧
        (chainEvent xs t = some .crash ∨ chainEvent xs t = some .crashWarm))

/-- Availability in B, counted in steps of A, as A's `SharesKept` and S's `SharesKept`: a context started
    since the last crash in a domain with share `n > 0` extends by at most `n` steps to a synchronising
    event, and on `b`-fair chains with finitely many faults, register faults and crashes advances or
    waits within `n * b` steps, unless the machine crashes within that window or the context can never
    act again. Faults and register faults may occur at any step of the window and count within the bound;
    only their eventual end (and the crashes') is assumed, as in `ProgressesB`, so a fault rewriting the
    word a context waits on at every load does not excuse it for ever. -/
def SharesKeptB (E : Execution → Prop) (code : Code) (hw : Hw) (outside device : Ctx → Bool) (share : Nat → Option Nat)
  :
    Prop :=
  (∀ x, E x → ∀ c d n, outside c = false → share d = some n → 0 < n → x.StartedThisStart c →
    ∀ y, E y → x.Extends y → (∀ i, x.size ≤ i → y.event i ≠ some .crash ∧
      y.event i ≠ some .crashWarm) → y.NotEnded c → y.CurrentDomain c d →
    y.WaitingB code hw device c ∨
    ∃ z, E z ∧ y.Extends z ∧ z.stepsIn (fun d => outside d && !device d) y.size z.size < n ∧ (∀ i, y.size ≤ i → z.event
      i ≠ some .crash ∧ z.event i ≠ some .crashWarm ∧
      (∀ l v, z.event i ≠ some (.fault l v)) ∧ ∀ c' pc r v h, z.event i ≠ some (.glitch c' pc r v h)) ∧
      ∃ i, y.size ≤ i ∧ z.AdvancesIn (fun d => outside d && !device d) c i) ∧
  ∀ b xs, ChainB E xs → BoundedFairChainB E (fun d => outside d && !device d) b xs → 0 < b →
    (∃ N', ∀ m, N' ≤ m → chainEvent xs m ≠ some .crash ∧ chainEvent xs m ≠ some .crashWarm) →
    (∃ N, ∀ m, N ≤ m → (∀ l v, chainEvent xs m ≠ some (.fault l v)) ∧
      ∀ c pc r v h, chainEvent xs m ≠ some (.glitch c pc r v h)) →
    ∀ k c d n, outside c = false → share d = some n → 0 < n →
    (xs k).CurrentDomain c d → (xs k).NotEnded c →
    ∃ m, k ≤ m ∧ chainSteps xs (fun d => outside d && !device d) k m < n * b ∧
      ((xs (m + 1)).AdvancesIn (fun d => outside d && !device d) c (xs m).size ∨
      (xs m).WaitingB code hw device c ∨ ¬ (xs m).NotEnded c ∨ ∃ t, k ≤ t ∧ t ≤ m ∧
        (chainEvent xs t = some .crash ∨ chainEvent xs t = some .crashWarm))

end Gabbro.Core.Axiomatic
