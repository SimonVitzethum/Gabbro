module

public import Core.Trusted.Platform.S.Legs2
public import Core.Trusted.Ideal

/-
  The statements about S that compare runs or follow a run without end, on S's trace alone: noninterference
  (without and with time), determinism, sequential consistency of race-free code without plain atomic stores,
  portability across x86-64 processors of every store-buffer depth, progress and availability under a fair
  scheduler, and refinement of the ideal run built from S. Inputs and outputs are the system calls the host
  contract classifies; the observer at level `ℓ` (a set of compartments) sees the outputs on channels within
  `ℓ` (of a declared release only that it happened), the questions within `ℓ` asked, and what the threads of
  domains within `ℓ` read; the time of a step is the number of thread steps before it, every instruction
  counting alike (the named timing assumption of S). A thread advances when it makes a system call or a
  synchronising step of the language (a lock taken or released, a region given, a join).
-/

@[expose] public section

namespace Gabbro.Core.S

/-- The thread whose instruction, system call or flush an event is. -/
def SEv.thread : SEv → Option Nat
  | .exec k _ => some k
  | .call k .. => some k
  | .flush k _ => some k
  | _ => none

/-- The complete runs of an image from its start under `os` and `hw`. -/
def Runs (img : SImage) (os : Os) (hw : SHw) (tr : STrace) : Prop := ∃ s, SRun img os hw SState.start tr s

section
variable (img : SImage)

/-- The answers received at labels within `ℓ` (low) or not (high): question and value, in order. -/
def inputs (low : Bool) (ℓ : Nat) (tr : STrace) : List (Nat × Nat) :=
  (List.range tr.length).filterMap fun i => match tr[i]? with
    | some (_, SEv.call _ n args r _) => match img.io.input n args with
      | some (q, l) => if decide (l &&& ℓ = l) = low then some (q, r) else none
      | none => none
    | _ => none

/-- The domain of thread `k` at step `i`: the last domain it entered in the same start, or the starting domain
    of its context. -/
def STrace.domainAt (tr : STrace) (k i : Nat) : Option Nat :=
  ((List.range i).foldl (fun acc j => match tr[j]? with
    | some (_, SEv.crash) => none
    | _ => if tr.thread j = some k then (match tr.op img j with
        | some (.switchDomain d) => some d
        | _ => acc) else acc) none).orElse fun _ => (tr.ctx img i k).map img.decl.domain0

/-- One observation, with its time. -/
inductive SObs where
  | out (ch q v time : Nat)
  | load (k a v time : Nat)
  | ask (q time : Nat)
  deriving DecidableEq

/-- An observation without its time. -/
def SObs.untimed : SObs → SObs
  | .out ch q v _ => .out ch q v 0
  | .load k a v _ => .load k a v 0
  | .ask q _ => .ask q 0

/-- What the observer at `ℓ` sees, each with its time (the number of thread steps before it): the outputs on
    channels within `ℓ` (channel, question and payload; of a declared release the payload zero), the questions
    of labels within `ℓ` asked, and the words read by threads whose current domain is of a level within `ℓ`
    (thread, address and the word as the thread reads it). -/
def observations (ℓ : Nat) (tr : STrace) : List SObs :=
  (List.range tr.length).filterMap fun i =>
    let time := ((List.range i).filter fun m => (tr.thread m).isSome).length
    match tr[i]? with
    | some (_, SEv.call k n args _ _) => match img.io.output n args, img.io.input n args with
      | some (ch, q, v), _ =>
        if ch &&& ℓ = ch then
          (if tr.op img i = some .released ∧ ∃ c, tr.ctx img i k = some c ∧ img.decl.release c ch = true then
            some (.out ch q 0 time) else some (.out ch q v time))
        else none
      | none, some (q, l) => if l &&& ℓ = l then some (.ask q time) else none
      | none, none => none
    | some (s, SEv.exec k rip) => match s.threads k, img.code rip with
      | some t, some (.load _ o) =>
        match tr.domainAt img k i with
        | some d => if img.decl.level d &&& ℓ = img.decl.level d then
            some (.load k (t.addr o) (read64 (t.view s.mem) (t.addr o)) time) else none
        | none => none
      | _, _ => none
    | _ => none

/-- Noninterference on S at `ℓ`: every run has a run with the same answers within `ℓ`, every other answer
    zero, and the same observations; with `timed`, also at the same times. So what the observer sees of a run
    it sees of a run without secrets. -/
def Secure (os : Os) (hw : SHw) (ℓ : Nat) (timed : Bool) : Prop :=
  ∀ tr, Runs img os hw tr → ∃ tr', Runs img os hw tr' ∧ (∀ p ∈ inputs img false ℓ tr', p.2 = 0) ∧
    inputs img true ℓ tr' = inputs img true ℓ tr ∧
    (if timed then observations img ℓ tr' = observations img ℓ tr
     else (observations img ℓ tr').map SObs.untimed = (observations img ℓ tr).map SObs.untimed)

/-- What context `c` does, in order: its marked operations, outputs and loaded words. -/
def behaviour (tr : STrace) (c : Nat) : List (Option SOpV × Nat × Nat) :=
  (List.range tr.length).filterMap fun i => match tr.thread i with
    | some k => if tr.ctx img i k = some c then
        match tr[i]? with
        | some (_, SEv.call _ n args r _) => some (tr.op img i, n, r)
        | some (s, SEv.exec k' rip) => match s.threads k', img.code rip with
          | some t, some (.load _ o) => some (tr.op img i, t.addr o, read64 (t.view s.mem) (t.addr o))
          | _, _ => some (tr.op img i, 0, 0)
        | _ => none
      else none
    | none => none

/-- The system calls of context `c` with their answers, in order: everything the context is told. -/
def callsOf (tr : STrace) (c : Nat) : List (Nat × List Nat × Nat) :=
  (List.range tr.length).filterMap fun i => match tr[i]? with
    | some (s, SEv.call k n args r _) =>
      if (s.threads k).bind (fun t => img.decl.ctxOf t.entry) = some c then some (n, args, r) else none
    | _ => none

/-- Determinism on S: for a program declared deterministic, on hardware without faults, two runs in which a
    context is told the same things show the context doing the same, one a prefix of the other: every marked
    operation, output and loaded word, so the checker refuses the declaration for a program whose course
    depends on the schedule (a contended lock, a spin). -/
def Deterministic (os : Os) (hw : SHw) : Prop :=
  img.decl.deterministic = true → hw.faults = false → hw.cpuFaults = false → ∀ tr₁ tr₂, Runs img os hw tr₁ → Runs img os hw tr₂ → ∀ c,
    callsOf img tr₁ c = callsOf img tr₂ c →
    behaviour img tr₁ c <+: behaviour img tr₂ c ∨ behaviour img tr₂ c <+: behaviour img tr₁ c

/-- A sequentially consistent run: every store reaches memory in the step right after it. -/
def SCRun (tr : STrace) : Prop :=
  ∀ i (s : SState) k rip o r, tr[i]? = some (s, SEv.exec k rip) → img.code rip = some (.store o r) →
    i + 1 < tr.length → ∃ s' p, tr[i + 1]? = some (s', SEv.drain k p)

/-- Sequential consistency on S: when no plain store is marked atomic (atomic stores are locked), every run
    of the code has a sequentially consistent run in which every context behaves the same. -/
def SeqConsistent (os : Os) (hw : SHw) : Prop :=
  (∀ rip o r, img.code rip = some (.store o r) → img.ann rip ≠ some .atomic) →
    ∀ tr, Runs img os hw tr → ∃ tr', Runs img os hw tr' ∧ SCRun img tr' ∧ ∀ c, behaviour img tr' c = behaviour img tr c

/-- Portability on S: the code behaves alike on every x86-64 processor whatever its store-buffer depth:
    every run on one depth has a run on every other depth in which every context behaves the same. -/
def Portable (os : Os) : Prop :=
  ∀ hw hw' tr, hw.crashes = hw'.crashes → hw.faults = hw'.faults → Runs img os hw tr →
    ∃ tr', Runs img os hw' tr' ∧ ∀ c, behaviour img tr' c = behaviour img tr c

/-- An infinite run of the image from its start. -/
def InfRun (os : Os) (hw : SHw) (st : Nat → SState) (lb : Nat → SEv) : Prop :=
  st 0 = SState.start ∧ ∀ n, SStep img.code os hw (st n) (lb n) (st (n + 1))

/-- Thread `k` can take a step in the state. -/
def Enabled (os : Os) (hw : SHw) (s : SState) (k : Nat) : Prop := ∃ e s', SStep img.code os hw s e s' ∧ e.thread = some k

/-- Thread `k` waits for the outside: it is at a system call that asks the outside a question. -/
def WaitsOutside (s : SState) (k : Nat) : Prop :=
  ∃ t, s.threads k = some t ∧ img.code t.rip = some .syscall ∧ (img.io.input (t.reg .rax) t.args).isSome

end

/-- A strongly fair scheduler: a thread that can step again and again does step again and again, and every
    buffered store reaches memory, unless the machine crashes first. -/
def Fair (img : SImage) (os : Os) (hw : SHw) (st : Nat → SState) (lb : Nat → SEv) : Prop :=
  (∀ k, (∀ n, ∃ m, n ≤ m ∧ Enabled img os hw (st m) k) → ∀ n, ∃ m, n ≤ m ∧ ((lb m).thread = some k ∨ lb m = .crash)) ∧
  ∀ n k t, (st n).threads k = some t → t.buf ≠ [] → ∃ m p, n ≤ m ∧ (lb m = .drain k p ∨ lb m = .crash)

/-- The language operations that synchronise: a lock taken or released, a region given, a join. -/
def SOpV.synchronizes : SOpV → Bool
  | .acquire .. => true
  | .release .. => true
  | .give .. => true
  | .join .. => true
  | _ => false

/-- A strongly fair scheduler with bound `b`: a thread that can step at every step of a stretch of `b` steps
    steps within it. -/
def BoundedFair (img : SImage) (os : Os) (hw : SHw) (b : Nat) (st : Nat → SState) (lb : Nat → SEv) : Prop :=
  ∀ n k, (∀ m, n ≤ m → m < n + b → Enabled img os hw (st m) k) → ∃ m, n ≤ m ∧ m < n + b ∧ (lb m).thread = some k

/-- Thread `k` advances at step `m`: a system call of it, or an instruction of it that realises a synchronising
    operation of the language. Spinning advances nothing. -/
def Advances (img : SImage) (st : Nat → SState) (lb : Nat → SEv) (m k : Nat) : Prop :=
  (∃ n args r ps, lb m = .call k n args r ps) ∨
  ∃ rip t o, lb m = .exec k rip ∧ (st m).threads k = some t ∧ img.ann rip = some o ∧ (o.read t).synchronizes = true

section
variable (img : SImage)

/-- Progress on S: on a fair infinite run, a thread that has not exited advances again, or waits for the
    outside, unless the machine crashes first; threads that spin on each other never advance. -/
def Progresses (os : Os) (hw : SHw) : Prop :=
  ∀ st lb, InfRun img os hw st lb → Fair img os hw st lb → ∀ n k t, (st n).threads k = some t → t.done = false →
    ∃ m, n ≤ m ∧ (Advances img st lb m k ∨ WaitsOutside img (st m) k ∨ lb m = .crash)

/-- The finite trace of the first `n` steps of an infinite run. -/
def prefixOf (st : Nat → SState) (lb : Nat → SEv) (n : Nat) : STrace := (List.range n).map fun m => (st m, lb m)

/-- Availability on S: on an infinite run under a scheduler fair with bound `b`, a thread of a domain with a
    share of `sh` that has not exited advances, or waits for the outside, within `sh * b` steps, unless the
    machine crashes first. -/
def SharesKept (os : Os) (hw : SHw) : Prop :=
  ∀ b st lb, InfRun img os hw st lb → BoundedFair img os hw b st lb → ∀ n k t d sh, (st n).threads k = some t →
    t.done = false → img.decl.share d = some sh → DomainAt (prefixOf st lb (n + 1)) img k n d →
    ∃ m, n ≤ m ∧ m < n + sh * b ∧ (Advances img st lb m k ∨ WaitsOutside img (st m) k ∨ lb m = .crash)

end

/-- The implementation machine S of an image for the ideal run: its steps are the steps of S, made by their
    thread or, for drains, evictions, crashes and faults, by the environment; a step is visible when another
    thread or the outside can see it, read from the event alone: a system call, a flush, a store reaching
    memory, a locked instruction, a write-back, a crash or a fault. -/
def implS (img : SImage) (os : Os) (hw : SHw) : IdealRun.Impl where
  State := SState
  Label := SEv
  step u l v := ∃ e, l = some e ∧ SStep img.code os hw u e v
  actor _ l := l.bind SEv.thread
  visible l := match l with
    | some (.exec _ rip) => match img.code rip with
      | some (.xchg ..) => true
      | some (.cmpxchg ..) => true
      | _ => false
    | some _ => true
    | none => false
  error _ := False

/-- Refinement on S: the code refines the ideal run built from S, from its start. -/
def RefinesIdealS (img : SImage) (os : Os) (hw : SHw) : Prop := IdealRun.RefinesIdeal (implS img os hw) SState.start

end Gabbro.Core.S
