module

public import Core.Trusted.Platform.S.Legs2
public import Core.Trusted.Ideal

/-
  The statements about S that compare runs or follow a run without end, on S's trace alone: noninterference
  (without and with time), determinism, sequential consistency of race-free code without plain atomic stores,
  portability across x86-64 processors of every store-buffer depth, progress and availability under a fair
  scheduler, and refinement of the ideal run built from S. Inputs and outputs are the system calls the host
  contract classifies; the observer at level `ℓ` (a set of compartments) sees the outputs on channels within
  `ℓ` (of a declared release only that it happened), every question asked, and what the threads of
  domains within `ℓ` read; the time of a step is the number of thread steps before it, every instruction
  counting alike, and what a co-resident party measures besides is observed at every level: the cache lines
  every access, flush and transient run addresses, the direction of every conditional jump and the operands of
  every division (the named timing assumption of S is only that the other instructions take time
  independent of their data). A thread advances when it makes a system call or a
  synchronising step of the language (a region given, a join; a lock is no progress, as in A).
-/

@[expose] public section

namespace Gabbro.Core.S

/-- The thread whose instruction, system call or flush an event is. -/
def SEv.thread : SEv → Option Nat
  | .exec k _ => some k
  | .call k .. => some k
  | .flush k _ => some k
  | _ => none

/-- The runs of an image from its start under `os` and `hw`, along which the operating system maps fresh
    memory (`FreshMaps`) and the outside writes only what it was given (`OutsideKeeps`). -/
def Runs (img : SImage) (os : Os) (hw : SHw) (tr : STrace) : Prop :=
  (∃ s, SRun img os hw SState.start tr s) ∧ FreshMaps img.io img.decl.durable tr ∧ OutsideKeeps tr img

section
variable (img : SImage)

/-- The answers received whose declared label is within `ℓ` (low) or not (high): question and value, in
    order. -/
def inputs (low : Bool) (ℓ : Nat) (tr : STrace) : List (Nat × Nat) :=
  (List.range tr.length).filterMap fun i => match tr[i]? with
    | some (_, SEv.call _ n args r _) => match img.io.input n args with
      | some q => if decide (img.decl.qlabel q &&& ℓ = img.decl.qlabel q) = low then some (q, r) else none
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

/-- The regions an outside party within `ℓ` (one whose clearance flows into `ℓ`) was given and that have not
    ended before the step `i`, in the same start: base and size of each. -/
def sharedView (ℓ : Nat) (tr : STrace) (i : Nat) : List (Nat × Nat) :=
  ((List.range i).foldl (fun (acc : List (Nat × Nat) × List (Nat × Nat)) j => match tr[j]? with
    | some (_, SEv.crash) => ([], [])
    | _ => match tr.op img j with
      | some (.alloc b n ..) => ((b, n) :: acc.1, acc.2)
      | some (.give to b _ _) =>
        if img.decl.outside to = true ∧ img.decl.clearance to &&& ℓ = img.decl.clearance to then
          (acc.1, (b, ((acc.1.find? fun p => p.1 == b).map Prod.snd).getD 0) :: acc.2)
        else acc
      | some (.finishRegion b _) => (acc.1, acc.2.filter fun p => p.1 != b)
      | _ => acc) ([], [])).2

/-- One observation, with its time. -/
inductive SObs where
  | out (ch q v : Nat) (bytes : List Nat) (time : Nat)
  | load (k a v time : Nat)
  | ask (q time : Nat)
  | give (to base size time : Nat)
  | store (a v time : Nat)
  | touch (line time : Nat)
  | branch (rip : Nat) (taken : Bool) (time : Nat)
  | divOp (a b time : Nat)
  deriving DecidableEq

/-- Whether an observation is one of the microarchitecture (a timing channel), seen only with time. -/
def SObs.micro : SObs → Bool
  | .touch .. | .branch .. | .divOp .. => true
  | _ => false

/-- An observation without its time. -/
def SObs.untimed : SObs → SObs
  | .out ch q v b _ => .out ch q v b 0
  | .load k a v _ => .load k a v 0
  | .ask q _ => .ask q 0
  | .give to b n _ => .give to b n 0
  | .store a v _ => .store a v 0
  | .touch l _ => .touch l 0
  | .branch r b _ => .branch r b 0
  | .divOp a b _ => .divOp a b 0

/-- What the observer at `ℓ` sees, each with its time (the number of thread steps before it): the outputs on
    channels within `ℓ` (channel, question, payload and the memory sent with it; of a declared release the
    payload zero, never the memory), every
    question asked (whether a question is asked is seen at every level, as in A and B), the words read by
    threads whose current domain is of a level within `ℓ` (thread, address and the word as the thread reads
    it), every region given to an outside party within `ℓ` (party, base and size: the party sees the region,
    as A and B show a handle handed to the observer), and every word stored into a region such a party was
    given and still has (address and value: the party reads shared memory, as A and B show writes of cells
    the observer can read); and of every thread, whatever its domain, the lines its instructions and its
    transient runs address, the direction of its conditional jumps and the operands of its divisions (the
    cache, the branch predictor and the divider are shared, as A's timing cells are unless partitioned). -/
def observations (ℓ : Nat) (tr : STrace) : List SObs :=
  (List.range tr.length).flatMap fun i =>
    let time := ((List.range i).filter fun m => (tr.thread m).isSome).length
    let seen : List SObs := match tr[i]? with
      | some (s, SEv.call k n args _ _) => match img.io.output n args, img.io.input n args with
        | some (ch, q, v), _ =>
          if ch &&& ℓ = ch then
            (if tr.op img i = some .released ∧ ∃ c, tr.ctx img i k = some c ∧ img.decl.release c ch = true then
              [.out ch q 0 (sentBytes img s k n args) time] else [.out ch q v (sentBytes img s k n args) time])
          else []
        | none, some q => [.ask q time]
        | none, none => []
      | some (s, SEv.exec k rip) => match s.threads k, img.code rip with
        | some t, some (.load _ o) =>
          match tr.domainAt img k i with
          | some d => if img.decl.level d &&& ℓ = img.decl.level d then
              [.load k (t.addr o) (read64 (t.view s.mem) (t.addr o)) time] else []
          | none => []
        | _, _ => []
      | _ => []
    let stored : List SObs := match tr.access img i with
      | some a =>
        if (a.writes && (sharedView img ℓ tr i).any fun p => decide (p.1 ≤ a.addr ∧ a.addr < p.1 + p.2)) = true then
          [.store a.addr a.value time] else []
      | none => []
    let given : List SObs := match tr.op img i with
      | some (.give to b _ _) =>
        if img.decl.outside to = true ∧ img.decl.clearance to &&& ℓ = img.decl.clearance to then
          [.give to b ((((sharedView img ℓ tr (i + 1)).find? fun p => p.1 == b).map Prod.snd).getD 0) time]
        else []
      | _ => []
    let micro : List SObs := match tr[i]? with
      | some (s, SEv.exec k rip) => match s.threads k, img.code rip with
        | some t, some ins => (ins.lines t).map (SObs.touch · time) ++ match ins with
          | .jcc cc _ => [.branch rip (cc.holds t.flags) time]
          | .div r => [.divOp (t.reg .rdx * wordMod + t.reg .rax) (t.reg r) time]
          | _ => []
        | _, _ => []
      | some (_, SEv.flush _ a) => [.touch (a / 64) time]
      | some (_, SEv.spec _ lines) => lines.map (SObs.touch · time)
      | _ => []
    seen ++ stored ++ given ++ micro

/-- Noninterference on S at `ℓ`: every run has a run with the same answers within `ℓ`, every other answer
    zero, and the same observations; with `timed`, also at the same times and under the same schedule (the
    same thread takes each step), so no other thread pads the time a secret path took, and the same cache
    lines, jump directions and division operands; without, those are left out. So what the observer
    sees of a run it sees of a run without secrets. -/
def Secure (os : Os) (hw : SHw) (ℓ : Nat) (timed : Bool) : Prop :=
  ∀ tr, Runs img os hw tr → ∃ tr', Runs img os hw tr' ∧ (∀ p ∈ inputs img false ℓ tr', p.2 = 0) ∧
    inputs img true ℓ tr' = inputs img true ℓ tr ∧
    (timed = true → tr'.map (fun p => p.2.thread) = tr.map (fun p => p.2.thread)) ∧
    (if timed then observations img ℓ tr' = observations img ℓ tr
     else ((observations img ℓ tr').filter (! ·.micro)).map SObs.untimed =
       ((observations img ℓ tr).filter (! ·.micro)).map SObs.untimed)

/-- The start the step `i` belongs to: the number of crashes before it. -/
def STrace.startOf (tr : STrace) (i : Nat) : Nat :=
  ((List.range i).filter fun m => match tr[m]? with
    | some (_, SEv.crash) => true
    | _ => false).length

/-- The first step of the start of step `i`: the step after the last crash before it, or `0`. -/
def STrace.startBegin (tr : STrace) (i : Nat) : Nat :=
  (List.range i).foldl (fun b m => match tr[m]? with
    | some (_, SEv.crash) => m + 1
    | _ => b) 0

/-- The byte at `x`, as memory holds it before the step `i`, came into the start from outside it: it was left
    by an earlier start and not written since, or a fault set it last. -/
def STrace.ByteFromOutside (tr : STrace) (i x : Nat) : Prop :=
  (0 < tr.startBegin i ∧ ∀ m, tr.startBegin i ≤ m → m < i → ¬ tr.WritesMem img m x) ∨
  ∃ m s v, tr.startBegin i ≤ m ∧ m < i ∧ tr[m]? = some (s, SEv.fault x v) ∧
    ∀ m', m < m' → m' < i → ¬ tr.WritesMem img m' x

/-- One step of a context as its behaviour records it: a system call with its number, arguments, answer and
    the memory it sends (so an output is recorded with its channel, question, payload and bytes); a load with
    its address and the word it reads; any other instruction with its marked operation only. -/
def stepRecord (tr : STrace) (i : Nat) : Option (Option SOpV × Nat × List Nat × Nat × List Nat) :=
  match tr[i]? with
  | some (s, SEv.call k n args r _) => some (tr.op img i, n, args, r, sentBytes img s k n args)
  | some (s, SEv.exec k' rip) => match s.threads k', img.code rip with
    | some t, some (.load _ o) => some (tr.op img i, t.addr o, [], read64 (t.view s.mem) (t.addr o), [])
    | _, _ => some (tr.op img i, 0, [], 0, [])
  | _ => none

/-- What context `c` does, in order: its marked operations, system calls (outputs with what they send) and
    loaded words. -/
def behaviour (tr : STrace) (c : Nat) : List (Option SOpV × Nat × List Nat × Nat × List Nat) :=
  (List.range tr.length).filterMap fun i => match tr.thread i with
    | some k => if tr.ctx img i k = some c then stepRecord img tr i else none
    | none => none

/-- What context `c` does in the start `n`, in order. -/
def behaviourIn (tr : STrace) (c n : Nat) : List (Option SOpV × Nat × List Nat × Nat × List Nat) :=
  (List.range tr.length).filterMap fun i => if tr.startOf i = n then match tr.thread i with
    | some k => if tr.ctx img i k = some c then stepRecord img tr i else none
    | none => none
    else none

open Classical in
/-- What context `c` is told in the start `n`, in order: every system call with its answer and the stores the
    operating system makes, and every word it loads with a byte that came into the start from outside it
    (left by an earlier start, or set by a fault), with the word as it reads it. -/
noncomputable def toldIn (tr : STrace) (c n : Nat) : List (Nat × List Nat × Nat × List Pending) :=
  (List.range tr.length).filterMap fun i => if tr.startOf i = n then match tr[i]? with
    | some (s, SEv.call k m args r ps) =>
      if (s.threads k).bind (fun t => img.decl.ctxOf t.entry) = some c then some (m, args, r, ps) else none
    | some (s, SEv.exec k rip) => match s.threads k, img.code rip with
      | some t, some (.load _ o) =>
        if img.decl.ctxOf t.entry = some c ∧ ∃ x, t.addr o ≤ x ∧ x < t.addr o + 8 ∧
            (∀ p ∈ t.buf, ¬ (p.addr ≤ x ∧ x < p.addr + p.bytes.length)) ∧ tr.ByteFromOutside img i x
        then some (t.addr o, [], read64 (t.view s.mem) (t.addr o), []) else none
      | _, _ => none
    | _ => none
    else none

/-- Determinism on S: for a program declared deterministic, on a processor without faults, in two runs in
    which a context is told the same in one start (its system calls with their answers, and the words it
    loads that came from outside the start: from an earlier start or a fault of memory), the context does the
    same in that start, one a prefix of the other: every marked operation, system call (an output with its
    payload and the memory it sends) and loaded word. So the
    checker refuses the declaration for a program whose course depends on the schedule (a contended lock, a
    spin) or on a clock. -/
def Deterministic (os : Os) (hw : SHw) : Prop :=
  img.decl.deterministic = true → hw.cpuFaults = false → ∀ tr₁ tr₂, Runs img os hw tr₁ → Runs img os hw tr₂ →
    ∀ c n, toldIn img tr₁ c n = toldIn img tr₂ c n →
      behaviourIn img tr₁ c n <+: behaviourIn img tr₂ c n ∨ behaviourIn img tr₂ c n <+: behaviourIn img tr₁ c n

/-- A sequentially consistent run: every store reaches memory in the step right after it. -/
def SCRun (tr : STrace) : Prop :=
  ∀ i (s : SState) k rip o r, tr[i]? = some (s, SEv.exec k rip) → img.code rip = some (.store o r) →
    i + 1 < tr.length → ∃ s' p, tr[i + 1]? = some (s', SEv.drain k p)

/-- Sequential consistency on S: every run of the code in which no plain store marked atomic executes (atomic
    stores are locked) has a sequentially consistent run in which every context behaves the same. Which
    stores carry the atomic mark is tied to the atomic accesses of A (`Goal.SRealises`). -/
def SeqConsistent (os : Os) (hw : SHw) : Prop :=
  ∀ tr, Runs img os hw tr →
    (∀ (i : Nat) (s : SState) k rip o r, tr[i]? = some (s, SEv.exec k rip) → img.code rip = some (.store o r) →
      img.ann rip ≠ some .atomic) →
    ∃ tr', Runs img os hw tr' ∧ SCRun img tr' ∧ ∀ c, behaviour img tr' c = behaviour img tr c

/-- Portability on S: the code behaves alike on every x86-64 processor whatever its store-buffer depth:
    every run on the hardware `hw` has a run on every hardware of other depth with the same hash and keyed hash,
    crashes, faults of memory and faults of the processor (so one the selected rows admit as well) in which
    every context behaves the same. -/
def Portable (os : Os) (hw : SHw) : Prop :=
  ∀ hw' tr, hw'.hash = hw.hash → hw'.mac = hw.mac → hw'.keyOf = hw.keyOf → hw'.crashes = hw.crashes → hw'.faults = hw.faults → hw'.cpuFaults = hw.cpuFaults →
    Runs img os hw tr → ∃ tr', Runs img os hw' tr' ∧ ∀ c, behaviour img tr' c = behaviour img tr c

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

/-- The language operations that synchronise: a region given, a join (a lock taken and released is no
    progress, as in A). -/
def SOpV.synchronizes : SOpV → Bool
  | .give .. => true
  | .join .. => true
  | _ => false

/-- A strongly fair scheduler with bound `b`: a thread that can step at every step of a stretch of `b` steps
    steps within it. -/
def BoundedFair (img : SImage) (os : Os) (hw : SHw) (b : Nat) (st : Nat → SState) (lb : Nat → SEv) : Prop :=
  ∀ n k, (∀ m, n ≤ m → m < n + b → Enabled img os hw (st m) k) → ∃ m, n ≤ m ∧ m < n + b ∧ (lb m).thread = some k

/-- The finite trace of the first `n` steps of an infinite run. -/
def prefixOf (st : Nat → SState) (lb : Nat → SEv) (n : Nat) : STrace := (List.range n).map fun m => (st m, lb m)

/-- Thread `k` advances at step `m`: a system call of it that reaches the outside or starts or ends a thread
    (an output, an input, a spawn, an exit: as A's sends, questions, spawns and ends), or an instruction of it
    that realises a synchronising operation of the language; a join only once a thread of the joined context has
    ended before it in the same start (as `Sync` orders them). Spinning advances nothing, and neither does a
    loop of other system calls (mapping memory again and again). -/
def Advances (img : SImage) (os : Os) (st : Nat → SState) (lb : Nat → SEv) (m k : Nat) : Prop :=
  (∃ n args r ps, lb m = .call k n args r ps ∧ ((img.io.output n args).isSome ∨ (img.io.input n args).isSome ∨
    (os.spawn n args).isSome ∨ os.exits n = true)) ∨
  ∃ rip t o, lb m = .exec k rip ∧ (st m).threads k = some t ∧ img.ann rip = some o ∧ (o.read t).synchronizes = true ∧
    ∀ c, o.read t = .join c → ∃ i t' th, i < m ∧ (prefixOf st lb (m + 1)).ends i t' ∧ (st i).threads t' = some th ∧
      img.decl.ctxOf th.entry = some c ∧ ¬ CrashBetween (prefixOf st lb (m + 1)) i m

section
variable (img : SImage)

/-- Progress on S: on a fair infinite run, a thread that has not exited advances again, or waits for the
    outside, unless the machine crashes first; threads that spin on each other never advance. -/
def Progresses (os : Os) (hw : SHw) : Prop :=
  ∀ st lb, InfRun img os hw st lb → Fair img os hw st lb → ∀ n k t, (st n).threads k = some t → t.done = false →
    ∃ m, n ≤ m ∧ (Advances img os st lb m k ∨ WaitsOutside img (st m) k ∨ lb m = .crash)

/-- Availability on S: on an infinite run under a scheduler fair with bound `b`, a thread of a domain with a
    share of `sh` that has not exited advances, or waits for the outside, within `sh * b` steps, unless the
    machine crashes first. -/
def SharesKept (os : Os) (hw : SHw) : Prop :=
  ∀ b st lb, InfRun img os hw st lb → BoundedFair img os hw b st lb → ∀ n k t d sh, (st n).threads k = some t →
    t.done = false → img.decl.share d = some sh → DomainAt (prefixOf st lb (n + 1)) img k n d →
    ∃ m, n ≤ m ∧ m < n + sh * b ∧ (Advances img os st lb m k ∨ WaitsOutside img (st m) k ∨ lb m = .crash)

end

/-- The implementation machine S of an image for the ideal run: its steps are the steps of S, made by their
    thread or, for drains, evictions, crashes and faults, by the environment; a step is visible when another
    thread or the outside can see it: a system call, a flush, a store reaching memory, a locked instruction, an
    access marked atomic (as A and B show atomic accesses), a write-back, a crash or a fault. -/
def implS (img : SImage) (os : Os) (hw : SHw) : IdealRun.Impl where
  State := SState
  Label := SEv
  step u l v := ∃ e, l = some e ∧ SStep img.code os hw u e v
  actor _ l := l.bind SEv.thread
  visible l := match l with
    | some (.exec _ rip) => match img.code rip with
      | some (.xchg ..) => true
      | some (.cmpxchg ..) => true
      | some (.load ..) => isAtomicMark (img.ann rip)
      | some (.store ..) => isAtomicMark (img.ann rip)
      | _ => false
    | some _ => true
    | none => false
  error _ := False

/-- Refinement on S: the code refines the ideal run built from S, from its start. -/
def RefinesIdealS (img : SImage) (os : Os) (hw : SHw) : Prop := IdealRun.RefinesIdeal (implS img os hw) SState.start

end Gabbro.Core.S
