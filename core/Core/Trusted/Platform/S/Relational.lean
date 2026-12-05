module

public import Core.Trusted.Platform.S.Legs2
public import Core.Trusted.Ideal

/-
  The statements about S that compare runs or follow a run without end, on S's trace alone: noninterference
  (without and with time), determinism, sequential consistency of race-free code without plain atomic stores,
  portability across what the hardware may do, progress and availability under a fair scheduler, and
  refinement of the ideal run built from S. Inputs are the answers a program receives, outputs the messages
  it sends; the time of a step is the number of steps of threads before it.
-/

@[expose] public section

namespace Gabbro.Core.S

/-- The marked operation of a step taken in state `s` with event `e`. -/
def opOf (img : SImage) (s : SState) : SEv → Option SOpV
  | .exec k rip => (img.ann rip).bind fun o => (s.threads k).map fun t => o.read t
  | .call k .. => (s.threads k).bind fun t => (img.ann t.rip).map fun o => o.read t
  | _ => none

/-- The thread of an event, if a thread takes it. -/
def SEv.thread : SEv → Option Nat
  | .exec k _ => some k
  | .drain k _ => some k
  | .call k .. => some k
  | .flush k _ => some k
  | _ => none

/-- The complete runs of an image from its start under `os` and `hw`. -/
def Runs (img : SImage) (os : Os) (hw : SHw) (tr : STrace) : Prop := ∃ s₀ s, SInit 0 s₀ ∧ SRun img os hw s₀ tr s

section
variable (img : SImage)

/-- The answers received at labels within `ℓ` (low) or above it (high): question and value, in order. -/
def inputs (low : Bool) (ℓ : Nat) (tr : STrace) : List (Nat × Nat) :=
  (List.range tr.length).filterMap fun i => match tr.op img i with
    | some (.recv q l v) => if decide (l ≤ ℓ) = low then some (q, v) else none
    | _ => none

/-- The messages sent on channels the observer at `ℓ` sees, that are not declared releases: channel, value, and
    the number of thread steps before (its time). -/
def outputs (ℓ : Nat) (tr : STrace) : List (Nat × Nat × Nat) :=
  (List.range tr.length).filterMap fun i => match tr.op img i with
    | some (.send ch _ _ false v) =>
      if img.decl.channel ch ≤ ℓ then some (ch, v, ((List.range i).filter fun m => (tr.thread m).isSome).length)
      else none
    | _ => none

/-- Noninterference on S at `ℓ`: for any two runs with the same low inputs, a run exists with the high inputs
    of the second and the low inputs and messages of the first; with `timed`, also at the same times. -/
def Secure (os : Os) (hw : SHw) (ℓ : Nat) (timed : Bool) : Prop :=
  ∀ tr₁ tr₂, Runs img os hw tr₁ → Runs img os hw tr₂ → inputs img true ℓ tr₁ = inputs img true ℓ tr₂ →
    ∃ tr₃, Runs img os hw tr₃ ∧ inputs img false ℓ tr₃ = inputs img false ℓ tr₂ ∧
      inputs img true ℓ tr₃ = inputs img true ℓ tr₁ ∧
      (if timed then outputs img ℓ tr₃ = outputs img ℓ tr₁
       else (outputs img ℓ tr₃).map (fun o => (o.1, o.2.1)) = (outputs img ℓ tr₁).map (fun o => (o.1, o.2.1)))

/-- The marked operations of thread `k`, in order: what the thread does of the language. -/
def threadOps (tr : STrace) (k : Nat) : List SOpV :=
  (List.range tr.length).filterMap fun i => if tr.thread i = some k then tr.op img i else none

/-- The system calls of thread `k` with their answers, in order: everything the thread is told. -/
def callsOf (tr : STrace) (k : Nat) : List (Nat × List Nat × Nat) :=
  (List.range tr.length).filterMap fun i => match tr[i]? with
    | some (_, SEv.call k' n args r _) => if k' = k then some (n, args, r) else none
    | _ => none

/-- Determinism on S: for a program declared deterministic, two runs in which a thread is told the same
    things show the thread doing the same, one a prefix of the other. -/
def Deterministic (os : Os) (hw : SHw) : Prop :=
  img.decl.deterministic = true → ∀ tr₁ tr₂, Runs img os hw tr₁ → Runs img os hw tr₂ → ∀ k,
    callsOf tr₁ k = callsOf tr₂ k → threadOps img tr₁ k <+: threadOps img tr₂ k ∨ threadOps img tr₂ k <+: threadOps img tr₁ k

/-- A sequentially consistent run: every store reaches memory in the step right after it. -/
def SCRun (tr : STrace) : Prop :=
  ∀ i s k rip o r, tr[i]? = some (s, .exec k rip) → img.code rip = some (.store o r) → i + 1 < tr.length →
    ∃ s' p, tr[i + 1]? = some (s', .drain k p)

/-- Sequential consistency on S: when no plain store is marked atomic (atomic stores are locked), every run
    of the code has a sequentially consistent run in which every thread does the same. -/
def SeqConsistent (os : Os) (hw : SHw) : Prop :=
  (∀ rip o r l, img.code rip = some (.store o r) → img.ann rip ≠ some (.access l true)) →
    ∀ tr, Runs img os hw tr → ∃ tr', Runs img os hw tr' ∧ SCRun img tr' ∧ ∀ k, threadOps img tr' k = threadOps img tr k

/-- Portability on S: a run on hardware that may crash or fault is a run on every hardware that may do at
    least as much, so every guarantee of the weaker hardware holds there. -/
def Portable (os : Os) : Prop :=
  ∀ hw hw' tr, (hw.crashes = true → hw'.crashes = true) → (hw.faults = true → hw'.faults = true) →
    Runs img os hw tr → Runs img os hw' tr

/-- An infinite run of the image from its start. -/
def InfRun (os : Os) (hw : SHw) (st : Nat → SState) (lb : Nat → SEv) : Prop :=
  SInit 0 (st 0) ∧ ∀ n, SStep img.code os hw (st n) (lb n) (st (n + 1))

/-- The finite trace of the first `n` steps of an infinite run. -/
def prefixOf (st : Nat → SState) (lb : Nat → SEv) (n : Nat) : STrace := (List.range n).map fun m => (st m, lb m)

/-- A fair scheduler: a thread that has not exited takes a step again, unless the machine crashes first. -/
def Fair (st : Nat → SState) (lb : Nat → SEv) : Prop :=
  ∀ n k t, (st n).threads k = some t → t.done = false → ∃ m, n ≤ m ∧ ((lb m).thread = some k ∨ lb m = .crash)

/-- Progress on S: on a fair infinite run, a thread that has not exited takes again a step that is not
    waiting for a lock, unless the machine crashes first. -/
def Progresses (os : Os) (hw : SHw) : Prop :=
  ∀ st lb, InfRun img os hw st lb → Fair st lb → ∀ n k t, (st n).threads k = some t → t.done = false →
    ∃ m, n ≤ m ∧ (((lb m).thread = some k ∧ ∀ l, opOf img (st m) (lb m) ≠ some (.spin l)) ∨ lb m = .crash)

/-- Availability on S: a thread of a domain with a share of `n` that has not exited takes, on a fair infinite
    run, a step that is not waiting within `n` steps of the machine, unless the machine crashes first. -/
def SharesKept (os : Os) (hw : SHw) : Prop :=
  ∀ st lb, InfRun img os hw st lb → Fair st lb → ∀ n k t d sh, (st n).threads k = some t → t.done = false →
    img.decl.share d = some sh → DomainAt (prefixOf st lb (n + 1)) img k n d →
    ∃ m, n ≤ m ∧ m ≤ n + sh ∧ (((lb m).thread = some k ∧ ∀ l, opOf img (st m) (lb m) ≠ some (.spin l)) ∨ lb m = .crash)

end

/-- The implementation machine S of an image for the ideal run: its steps are the steps of S, made by their
    thread or, for a crash and a fault, by the environment; a step is visible when another thread or the
    outside can see it: a system call, a flush, a store reaching memory, a locked instruction, a marked
    operation other than a plain access, a crash or a fault. -/
def implS (img : SImage) (os : Os) (hw : SHw) : IdealRun.Impl where
  State := SState
  Label := SEv
  step u l v := ∃ e, l = some e ∧ SStep img.code os hw u e v
  actor _ l := l.bind SEv.thread
  visible l := match l with
    | some (.exec _ rip) => (match img.code rip with
        | some (.xchg ..) => true
        | some (.cmpxchg ..) => true
        | _ => false) || (match img.ann rip with
        | some (.access ..) => false
        | some _ => true
        | none => false)
    | some _ => true
    | none => false
  error _ := False

/-- Refinement on S: the code refines the ideal run built from S, from every start. -/
def RefinesIdealS (img : SImage) (os : Os) (hw : SHw) : Prop :=
  ∀ s₀, SInit 0 s₀ → IdealRun.RefinesIdeal (implS img os hw) s₀

end Gabbro.Core.S
