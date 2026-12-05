module

public import Core.Trusted.Platform.S.Legs2
public import Core.Trusted.Ideal

/-
  The statements about S that compare runs or follow a run without end, on S's trace alone: noninterference
  (without and with time), determinism, sequential consistency of race-free code without plain atomic stores,
  portability across x86-64 processors of every store-buffer depth, progress and availability under a fair
  scheduler, and refinement of the ideal run built from S. Inputs and outputs are the system calls the image
  classifies; the observer at level `ℓ` sees the outputs on channels up to `ℓ` and what the threads of the
  domains up to `ℓ` read; the time of a step is the number of thread steps before it. A thread advances when
  it makes a system call or a flush, or changes memory; spinning on a lock changes nothing.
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

/-- The answers received at labels within `ℓ` (low) or above it (high): question and value, in order. -/
def inputs (low : Bool) (ℓ : Nat) (tr : STrace) : List (Nat × Nat) :=
  (List.range tr.length).filterMap fun i => match tr[i]? with
    | some (_, SEv.call _ n args r _) => match img.io.input n args with
      | some (q, l) => if decide (l ≤ ℓ) = low then some (q, r) else none
      | none => none
    | _ => none

/-- What the observer at `ℓ` sees: the outputs on channels up to `ℓ` that are not releases (channel, question
    and payload), and the words read by threads whose domain is of a level up to `ℓ` (thread, address and the
    word as the thread reads it), each with its time, the number of thread steps before it. -/
def observations (ℓ : Nat) (tr : STrace) : List (Nat × Nat × Nat × Nat) :=
  (List.range tr.length).filterMap fun i =>
    let time := ((List.range i).filter fun m => (tr.thread m).isSome).length
    match tr[i]? with
    | some (_, SEv.call k n args _ _) => match img.io.output n args with
      | some (ch, q, v) => if ch ≤ ℓ ∧ tr.op img i ≠ some .released then some (ch, q, v, time) else none
      | none => none
    | some (s, SEv.exec k rip) => match s.threads k, img.code rip with
      | some t, some (.load _ o) =>
        match tr.ctx img i k with
        | some c => if img.decl.level (img.decl.domain0 c) ≤ ℓ then
            some (k, t.addr o, read64 (t.view s.mem) (t.addr o), time) else none
        | none => none
      | _, _ => none
    | _ => none

/-- Noninterference on S at `ℓ`: for any two runs with the same low inputs, a run exists with the high inputs
    of the second and the low inputs and observations of the first; with `timed`, also at the same times. -/
def Secure (os : Os) (hw : SHw) (ℓ : Nat) (timed : Bool) : Prop :=
  ∀ tr₁ tr₂, Runs img os hw tr₁ → Runs img os hw tr₂ → inputs img true ℓ tr₁ = inputs img true ℓ tr₂ →
    ∃ tr₃, Runs img os hw tr₃ ∧ inputs img false ℓ tr₃ = inputs img false ℓ tr₂ ∧
      inputs img true ℓ tr₃ = inputs img true ℓ tr₁ ∧
      (if timed then observations img ℓ tr₃ = observations img ℓ tr₁
       else (observations img ℓ tr₃).map (fun o => (o.1, o.2.1, o.2.2.1)) =
         (observations img ℓ tr₁).map (fun o => (o.1, o.2.1, o.2.2.1)))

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
    context is told the same things show the context doing the same, one a prefix of the other. -/
def Deterministic (os : Os) (hw : SHw) : Prop :=
  img.decl.deterministic = true → hw.faults = false → ∀ tr₁ tr₂, Runs img os hw tr₁ → Runs img os hw tr₂ → ∀ c,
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

/-- Thread `k` advances at step `m`: a system call or flush of it, or a step of it or of its buffer that
    changes memory. -/
def Advances (st : Nat → SState) (lb : Nat → SEv) (m k : Nat) : Prop :=
  (∃ n args r ps, lb m = .call k n args r ps) ∨ (∃ a, lb m = .flush k a) ∨
  (((lb m).thread = some k ∨ ∃ p, lb m = .drain k p) ∧ (st (m + 1)).mem ≠ (st m).mem)

section
variable (img : SImage)

/-- Progress on S: on a fair infinite run, a thread that has not exited advances again, or waits for the
    outside, unless the machine crashes first; threads that spin on each other never advance. -/
def Progresses (os : Os) (hw : SHw) : Prop :=
  ∀ st lb, InfRun img os hw st lb → Fair img os hw st lb → ∀ n k t, (st n).threads k = some t → t.done = false →
    ∃ m, n ≤ m ∧ (Advances st lb m k ∨ WaitsOutside img (st m) k ∨ lb m = .crash)

/-- The finite trace of the first `n` steps of an infinite run. -/
def prefixOf (st : Nat → SState) (lb : Nat → SEv) (n : Nat) : STrace := (List.range n).map fun m => (st m, lb m)

/-- Availability on S: on a fair infinite run, a thread of a domain with a share of `sh` that has not exited
    advances, or waits for the outside, within `sh` steps of the machine, unless the machine crashes first. -/
def SharesKept (os : Os) (hw : SHw) : Prop :=
  ∀ st lb, InfRun img os hw st lb → Fair img os hw st lb → ∀ n k t d sh, (st n).threads k = some t →
    t.done = false → img.decl.share d = some sh → DomainAt (prefixOf st lb (n + 1)) img k n d →
    ∃ m, n ≤ m ∧ m ≤ n + sh ∧ (Advances st lb m k ∨ WaitsOutside img (st m) k ∨ lb m = .crash)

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
