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
  counting alike, and what a co-resident party measures besides is observed at every level: the address
  every access, flush and transient run touches, the direction of every conditional jump, the operands of
  every division and, unless the hardware runs them in time independent of their data (`SHw.doit`), the
  operands of every arithmetic instruction and comparison and the words memory accesses move. A thread advances when it makes a system call or a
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
  (∃ s, SRun img os hw (SState.start os) tr s) ∧ FreshMaps img.io img.decl.durable tr ∧ OutsideKeeps tr img hw.confined

section
variable (img : SImage)

/-- The answers received whose declared label is within `ℓ` (low) or not (high): question, value and the
    stores the operating system made with it, in order. -/
def inputs (low : Bool) (ℓ : Nat) (tr : STrace) : List (Nat × Nat × List Pending) :=
  (List.range tr.length).filterMap fun i => match tr[i]? with
    | some (_, SEv.call _ n args r ps) => match img.io.input n args with
      | some q => if decide (img.decl.qlabel q &&& ℓ = img.decl.qlabel q) = low then some (q, r, ps) else none
      | none => none
    | _ => none

/-- The steps of the environment of a run that the observer at `ℓ` may know (`low`) or not: the writes of the
    parties outside the image within `ℓ` (`low`) or not, and, as known, every crash, fault, glitch and the
    predictions of every transient run (the environment trains the predictor); each with its position. -/
def envIn (low : Bool) (ℓ : Nat) (tr : STrace) : List (Nat × SEv) :=
  (List.range tr.length).filterMap fun i => match tr[i]? with
    | some (_, SEv.outside to a v) =>
      if decide (img.decl.partyLabel to &&& ℓ = img.decl.partyLabel to) = low then some (i, .outside to a v) else none
    | some (_, SEv.crash) => if low then some (i, .crash) else none
    | some (_, SEv.fault a v) => if low then some (i, .fault a v) else none
    | some (_, SEv.glitch k r v) => if low then some (i, .glitch k r v) else none
    | some (_, SEv.spec k sc _) => if low then some (i, .spec k sc []) else none
    | _ => none

/-- The step is a transient run. -/
def SEv.isSpec : SEv → Bool
  | .spec .. => true
  | _ => false

/-- The value an environment step writes (zero for every other step). -/
def SEv.written : SEv → Nat
  | .outside _ _ v => v
  | _ => 0

/-- The domain of thread `k` at step `i`: the last domain it entered in the same start, or the starting domain
    of its context. -/
def STrace.domainAt (tr : STrace) (k i : Nat) : Option Nat :=
  ((List.range i).foldl (fun acc j => match tr[j]? with
    | some (_, SEv.crash) => none
    | _ => if tr.thread j = some k then (match tr.op img j with
        | some (.switchDomain d) => some d
        | _ => acc) else acc) none).orElse fun _ => (tr.ctx img i k).map img.decl.domain0

/-- Whether a party outside the image (an outside party or a device) is seen at `ℓ`: its label flows into `ℓ`. -/
def partyWithin (ℓ to : Nat) : Bool :=
  (img.decl.outside to || img.decl.device to) && img.decl.partyLabel to &&& ℓ == img.decl.partyLabel to

/-- The windows the host has open before step `i`, in the same start, onto parties within `ℓ`: base and size of
    each (the grants and revocations are system calls the host sees, `WindowOpen`). -/
def sharedView (ℓ : Nat) (tr : STrace) (i : Nat) : List (Nat × Nat) :=
  ((List.range i).foldl (fun (acc : List (Nat × Nat × Nat)) j => match tr[j]? with
    | some (_, SEv.crash) => []
    | some (_, SEv.call _ n args _ _) => match img.io.grants n args, img.io.revokes n args with
      | some (to, b, sz, _), _ => if partyWithin img ℓ to then (to, b, sz) :: acc else acc
      | none, some (to, b) => acc.filter fun p => !(p.1 == to && p.2.1 == b)
      | none, none => acc
    | _ => acc) []).map Prod.snd

/-- One observation, with its time. -/
inductive SObs where
  | out (ch q v : Nat) (bytes : List Nat) (time : Nat)
  | load (k a v time : Nat)
  | ask (q time : Nat)
  | give (to base size time : Nat)
  | store (a v time : Nat)
  | touch (addr time : Nat)
  | aluOp (a b time : Nat)
  | valOp (a b time : Nat)
  | branch (rip : Nat) (taken : Bool) (time : Nat)
  | divOp (a b time : Nat)
  /-- A system call was made (entering the kernel is measurable). -/
  | call (n time : Nat)
  deriving DecidableEq

/-- The observation of a record of `SInstr.micro`. -/
def SObs.ofMicro (time : Nat) : Nat × Nat × Nat → SObs
  | (0, a, _) => .touch a time
  | (1, a, b) => .divOp a b time
  | (2, a, b) => .aluOp a b time
  | (4, a, b) => .branch a (b == 1) time
  | (_, a, b) => .valOp a b time

/-- Whether an observation is one of the microarchitecture (a timing channel), seen only with time. -/
def SObs.micro : SObs → Bool
  | .touch .. | .branch .. | .divOp .. | .aluOp .. | .valOp .. | .call .. => true
  | _ => false

/-- An observation without its time. -/
def SObs.untimed : SObs → SObs
  | .out ch q v b _ => .out ch q v b 0
  | .load k a v _ => .load k a v 0
  | .ask q _ => .ask q 0
  | .give to b n _ => .give to b n 0
  | .store a v _ => .store a v 0
  | .touch l _ => .touch l 0
  | .aluOp a b _ => .aluOp a b 0
  | .valOp a b _ => .valOp a b 0
  | .branch r b _ => .branch r b 0
  | .divOp a b _ => .divOp a b 0
  | .call n _ => .call n 0

/-- What the observer at `ℓ` sees, each with its time (the number of thread steps before it): the outputs on
    channels within `ℓ` (channel, question, payload and the memory sent with it; of a declared release the
    payload as zero, the memory sent always as it is), every
    question asked (whether a question is asked is seen at every level, as in A and B), the words read by
    threads whose current domain is of a level within `ℓ` (thread, address and the word as the thread reads
    it), every window the host opens to a party within `ℓ` (party, base and size: the party sees the region,
    as A and B show a handle handed to the observer, with the bytes the region holds when it opens), and every
    word stored into such an open window, by a thread, by a store of its buffer reaching memory or by the
    operating system answering a call (address and value: the party reads shared memory, as A and B show
    writes of cells the observer can read); and of every thread, whatever its domain, the addresses its instructions and its
    transient runs touch, the direction of its conditional jumps and the operands of its divisions, of its
    arithmetic and of its comparisons (the cache, the branch predictor and the execution units are shared, as
    A's timing cells are unless partitioned), every system call it makes with the bytes the call reads, fills
    and stores (entering the kernel and its copies are measurable), and every byte a party within `ℓ` reads
    from memory. -/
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
        | some t, some (.xchg o _) | some t, some (.cmpxchg o _) =>
          match tr.domainAt img k i with
          | some d => if img.decl.level d &&& ℓ = img.decl.level d then
              [.load k (t.addr o) (read64 s.mem (t.addr o)) time] else []
          | none => []
        | _, _ => []
      | _ => []
    let stored : List SObs := match tr.access img i with
      | some a =>
        if (a.writes && (sharedView img ℓ tr i).any fun p => decide (p.1 ≤ a.addr ∧ a.addr < p.1 + p.2)) = true then
          [.store a.addr a.value time] else []
      | none => []
    let osStored : List SObs := match tr[i]? with
      | some (_, SEv.call _ _ _ _ ps) => ps.filterMap fun p =>
        if ((sharedView img ℓ tr i).any fun q => decide (q.1 < p.addr + p.bytes.length ∧ p.addr < q.1 + q.2)) = true then
          some (.store p.addr (p.bytes.foldr (fun b acc => b + 256 * acc) 0) time) else none
      | _ => []
    let given : List SObs := match tr[i]? with
      | some (s, SEv.call _ n args _ _) => match img.io.grants n args with
        | some (to, b, sz, _) => if partyWithin img ℓ to then
            .give to b sz time :: (List.range sz).map fun o => .store (b + o) (s.mem (b + o)) time else []
        | none => []
      | _ => []
    let drained : List SObs := match tr[i]? with
      | some (_, SEv.drain _ p) =>
        if ((sharedView img ℓ tr i).any fun q => decide (q.1 < p.addr + p.bytes.length ∧ p.addr < q.1 + q.2)) = true then
          [.store p.addr (p.bytes.foldr (fun b acc => b + 256 * acc) 0) time] else []
      | _ => []
    let micro : List SObs := match tr[i]? with
      | some (s, SEv.exec k rip) => match s.threads k, img.code rip with
        | some t, some ins => (ins.micro t s.mem).map (SObs.ofMicro time)
        | _, _ => []
      | some (_, SEv.flush _ a) => [.touch a time]
      | some (_, SEv.spec _ _ obs) => obs.map (SObs.ofMicro time)
      | some (_, SEv.call _ n args _ ps) =>
        .call n time ::
          ((img.io.reads n args).toList.flatMap fun r => (List.range r.2).map fun o => .touch (r.1 + o) time) ++
          ((img.io.fills n args).toList.flatMap fun r => (List.range r.2).map fun o => .touch (r.1 + o) time) ++
          ps.map fun p => .touch p.addr time
      | _ => []
    let outRead : List SObs := match tr[i]? with
      | some (s, SEv.outsideRead party a) => if partyWithin img ℓ party then [.load party a (s.mem a) time] else []
      | _ => []
    seen ++ stored ++ osStored ++ given ++ drained ++ micro ++ outRead

/-- What the observer at `ℓ` sees on the hardware `hw`: the operands of arithmetic and comparisons and the words
    memory accesses move only where the hardware's time depends on them (`SHw.doit` false) or where a
    co-resident party samples the buffers of the core (`SHw.sampling`): there it reads the values directly. -/
def observe (hw : SHw) (ℓ : Nat) (tr : STrace) : List SObs :=
  (observations img ℓ tr).filter fun o =>
    !(hw.doit && !hw.sampling && match o with | .aluOp .. | .valOp .. => true | _ => false)

/-- The answers the host gives to calls that bring no input, in order, each with what the host may answer
    from: the call, its arguments and the bytes it reads. -/
def hostAnswers (tr : STrace) : List ((Nat × List Nat × List Nat) × Nat × List Pending) :=
  tr.filterMap fun p => match p.2 with
    | .call k n args r ps => if (img.io.input n args).isNone then
        some ((n, args, match img.io.reads n args, p.1.threads k with
          | some (a, len), some t => (List.range len).map fun o => t.view p.1.mem (a + o)
          | _, _ => []), r, ps) else none
    | _ => none

/-- A run that stands for another takes the host's free choices as they were: where the two runs make the same
    call with the same arguments reading the same bytes, at the same place among the calls that bring no input,
    the host answers it the same (an address it maps, a count it returns, what it stores). A call that differs
    may be answered differently, as the host may answer from what it reads. -/
def SameHostChoices (tr tr' : STrace) : Prop :=
  ∀ (i : Nat) (a b : (Nat × List Nat × List Nat) × Nat × List Pending), (hostAnswers img tr')[i]? = some a →
    (hostAnswers img tr)[i]? = some b → a.1 = b.1 → a.2 = b.2

/-- Noninterference on S at `ℓ`: every run has a run with the same answers within `ℓ`, every other answer
    zero (with the bytes stored with it), the same writes of parties within `ℓ`, crashes, faults and glitches (at the same steps with time),
    every other party's write zero (as A's and B's inputs and `SecretsZero`), and the same observations; with `timed`, also at the same times and under the same schedule (the
    same thread takes each step), so no other thread pads the time a secret path took, and the same touched
    addresses, jump directions and operands the hardware's time depends on; without, those are left out. So what the observer
    sees of a run it sees of a run without secrets. The host answers every call that brings no input as it did
    where the call is the same (`SameHostChoices`), so its free choices cannot absorb a secret. Without time, the
    transient runs are left out of the environment the runs share: a transient run changes no state and shows only
    what the untimed observer does not see, and a secret path may stand where the run without secrets has no
    such run. -/
def Secure (os : Os) (hw : SHw) (ℓ : Nat) (timed : Bool) : Prop :=
  ∀ tr, Runs img os hw tr → ∃ tr', Runs img os hw tr' ∧ SameHostChoices img tr tr' ∧
    (∀ p ∈ inputs img false ℓ tr', p.2.1 = 0 ∧
    ∀ w ∈ p.2.2, ∀ b ∈ w.bytes, b = 0) ∧
    inputs img true ℓ tr' = inputs img true ℓ tr ∧ (∀ p ∈ envIn img false ℓ tr', p.2.written = 0) ∧
    (if timed then envIn img true ℓ tr' = envIn img true ℓ tr
     else ((envIn img true ℓ tr').filter (! ·.2.isSpec)).map Prod.snd =
       ((envIn img true ℓ tr).filter (! ·.2.isSpec)).map Prod.snd) ∧
    (timed = true → tr'.map (fun p => p.2.thread) = tr.map (fun p => p.2.thread)) ∧
    (if timed then observe img hw ℓ tr' = observe img hw ℓ tr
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
    by an earlier start and not written since, or a fault or a party outside the image set it last. -/
def STrace.ByteFromOutside (tr : STrace) (i x : Nat) : Prop :=
  (0 < tr.startBegin i ∧ ∀ m, tr.startBegin i ≤ m → m < i → ¬ tr.WritesMem img m x) ∨
  ∃ m s e, tr.startBegin i ≤ m ∧ m < i ∧ tr[m]? = some (s, e) ∧
    ((∃ v, e = SEv.fault x v) ∨ ∃ p v, e = SEv.outside p x v) ∧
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
    (left by an earlier start, set by a fault or written by a party outside the image), with the word as it
    reads it. -/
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
    loads that came from outside the start: from an earlier start, a fault of memory or a write of a party
    outside the image), the context does the
    same in that start, one a prefix of the other: every marked operation, system call (an output with its
    payload and the memory it sends) and loaded word. So the
    checker refuses the declaration for a program whose course depends on the schedule (a contended lock, a
    spin) or on a clock. -/
def Deterministic (os : Os) (hw : SHw) : Prop :=
  img.decl.deterministic = true → hw.cpuFaults = false → ∀ tr₁ tr₂, Runs img os hw tr₁ → Runs img os hw tr₂ →
    ∀ c n, toldIn img tr₁ c n = toldIn img tr₂ c n →
      behaviourIn img tr₁ c n <+: behaviourIn img tr₂ c n ∨ behaviourIn img tr₂ c n <+: behaviourIn img tr₁ c n

/-- The steps of the environment and the hardware along a run, in order: writes of outside parties, crashes,
    faults of memory and faults of the processor. A run that stands for another takes the same ones, so it
    cannot invent a fault or a write to reach what it must show. -/
def envSeq (tr : STrace) : List SEv :=
  tr.filterMap fun p => match p.2 with
    | .outside .. | .crash | .fault .. | .glitch .. => some p.2
    | _ => none

/-- A sequentially consistent run: every store reaches memory in the step right after it. -/
def SCRun (tr : STrace) : Prop :=
  ∀ i (s : SState) k rip o r, tr[i]? = some (s, SEv.exec k rip) → img.code rip = some (.store o r) →
    i + 1 < tr.length → ∃ s' p, tr[i + 1]? = some (s', SEv.drain k p)

/-- Sequential consistency on S: every run of the code in which no plain store marked atomic executes (atomic
    stores are locked) has a sequentially consistent run in which every context behaves the same. Which
    stores carry the atomic mark is tied to the atomic accesses of A (`Goal.SRealises`). The sequentially
    consistent run takes the same steps of the environment and the hardware (`envSeq`). -/
def SeqConsistent (os : Os) (hw : SHw) : Prop :=
  ∀ tr, Runs img os hw tr →
    (∀ (i : Nat) (s : SState) k rip o r, tr[i]? = some (s, SEv.exec k rip) → img.code rip = some (.store o r) →
      img.ann rip ≠ some .atomic) →
    ∃ tr', Runs img os hw tr' ∧ SCRun img tr' ∧ envSeq tr' = envSeq tr ∧ ∀ c, behaviour img tr' c = behaviour img tr c

/-- Portability on S: the code behaves alike on every x86-64 processor whatever its store-buffer depth:
    every run on the hardware `hw` has a run on every hardware of other depth with the same hash and keyed hash,
    crashes, faults of memory and faults of the processor (so one the selected rows admit as well), taking the
    same steps of the environment and the hardware (`envSeq`), in which every context behaves the same. -/
def Portable (os : Os) (hw : SHw) : Prop :=
  ∀ hw' tr, hw'.hash = hw.hash → hw'.mac = hw.mac → hw'.keyOf = hw.keyOf → hw'.crashes = hw.crashes → hw'.faults = hw.faults → hw'.cpuFaults = hw.cpuFaults →
    Runs img os hw tr → ∃ tr', Runs img os hw' tr' ∧ envSeq tr' = envSeq tr ∧ ∀ c, behaviour img tr' c = behaviour img tr c

/-- The finite trace of the first `n` steps of an infinite run. -/
def prefixOf (st : Nat → SState) (lb : Nat → SEv) (n : Nat) : STrace := (List.range n).map fun m => (st m, lb m)

/-- An infinite run of the image from its start, along which the host keeps its contract (fresh mappings,
    outside writes only through open windows). -/
def InfRun (os : Os) (hw : SHw) (st : Nat → SState) (lb : Nat → SEv) : Prop :=
  st 0 = (SState.start os) ∧ (∀ n, SStep img.code os hw (st n) (lb n) (st (n + 1))) ∧
  ∀ n, FreshMaps img.io img.decl.durable (prefixOf st lb n) ∧ OutsideKeeps (prefixOf st lb n) img hw.confined

/-- Thread `k` can take a step in the state. -/
def Enabled (os : Os) (hw : SHw) (s : SState) (k : Nat) : Prop := ∃ e s', SStep img.code os hw s e s' ∧ e.thread = some k

/-- Thread `k` waits for the outside: it is at a system call that asks the outside a question. -/
def WaitsOutside (s : SState) (k : Nat) : Prop :=
  ∃ t, s.threads k = some t ∧ t.done = false ∧ img.code t.rip = some .syscall ∧
    (img.io.input (t.reg .rax) t.args).isSome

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

/-- The step `e` is an action of the outside: a write of a party outside the image (through a window) or an
    input call, which the outside answers. -/
def OutsideAct : Option (SState × SEv) → Prop
  | some (_, .outside ..) => True
  | some (_, .call _ n args _ _) => (img.io.input n args).isSome
  | _ => False

/-- At step `m` thread `k` waits for the outside: it spins (a nonempty run of its own instructions and the
    drains of its own stores alone, without advancing, brings it and memory back to where they are), and in every run of the host from there that keeps the
    contract and has no crash and no fault, every advance of `k` comes after an action of the outside (an input
    call, or a write through a window to a byte `k` then reads before it advances): a driver polling a device,
    or a thread joining a worker that polls its input. A write of the outside elsewhere does not count. Work that does not repeat is no spinning, and a spin that sees the outside's action and spins
    on is caught by `Continues`. -/
def SpinsOnOutside (os : Os) (hw : SHw) (st : Nat → SState) (lb : Nat → SEv) (m k : Nat) : Prop :=
  (∃ tr' s', SRun img os hw (st m) tr' s' ∧ tr' ≠ [] ∧ (∀ e ∈ tr', (∃ rip, e.2 = .exec k rip) ∨ ∃ p, e.2 = .drain k p) ∧
    s'.threads k = (st m).threads k ∧ s'.mem = (st m).mem ∧ s'.durable = (st m).durable ∧
    ∀ i, m ≤ i → i < m + tr'.length →
      ¬ Advances img os (fun j => ((prefixOf st lb m ++ tr')[j]?).elim s' Prod.fst)
        (fun j => ((prefixOf st lb m ++ tr')[j]?).elim .crash Prod.snd) i k) ∧
  ∀ tr' s' i, SRun img os hw (st m) tr' s' → FreshMaps img.io img.decl.durable (prefixOf st lb m ++ tr') →
    OutsideKeeps (prefixOf st lb m ++ tr') img hw.confined →
    (∀ e ∈ tr', e.2 ≠ .crash ∧ (∀ a v, e.2 ≠ .fault a v) ∧ ∀ k' r v, e.2 ≠ .glitch k' r v) → m ≤ i →
    i < m + tr'.length →
    Advances img os (fun j => ((prefixOf st lb m ++ tr')[j]?).elim s' Prod.fst)
      (fun j => ((prefixOf st lb m ++ tr')[j]?).elim .crash Prod.snd) i k →
    ∃ j, m ≤ j ∧ j < i ∧ OutsideAct img tr'[j - m]? ∧
      ∀ s₀ party a v, tr'[j - m]? = some (s₀, .outside party a v) →
        ∃ l x, j < l ∧ l < i ∧ x ∈ (prefixOf st lb m ++ tr').touches img l ∧ x.who = k ∧ x.outside = false ∧
          x.writes = false ∧ x.addr ≤ a ∧ a < x.addr + x.len

/-- Progress on S: on a fair infinite run with finitely many faults (a fairness premise of the hardware), a
    thread that has not exited advances again, or waits for the outside, unless the machine crashes first;
    threads that spin on each other never advance. -/
def Progresses (os : Os) (hw : SHw) : Prop :=
  ∀ st lb, InfRun img os hw st lb → Fair img os hw st lb →
    (∃ N, ∀ m, N ≤ m → (∀ a v, lb m ≠ .fault a v) ∧ ∀ k r v, lb m ≠ .glitch k r v) → ∀ n k t, (st n).threads k = some t → t.done = false →
    ∃ m, n ≤ m ∧ (Advances img os st lb m k ∨ WaitsOutside img (st m) k ∨ SpinsOnOutside img os hw st lb m k ∨
      lb m = .crash ∨ ∃ t', (st m).threads k = some t' ∧ t'.done = true)

/-- Availability on S, as B's `SharesKeptB`: from every reached state a thread of a domain with a share of `sh`
    that has not exited waits at an input or can go on, within `sh` steps and without a crash or a fault, to an
    advancing step; and on an infinite run under a scheduler fair with bound `b`, a thread of a domain with a
    share of `sh` that has not exited advances, or waits for the outside, within `sh * b` steps, unless the
    machine crashes first. -/
def SharesKept (os : Os) (hw : SHw) : Prop :=
  (∀ tr s k t d sh, SRun img os hw (SState.start os) tr s → Runs img os hw tr → s.threads k = some t → t.done = false →
    img.decl.share d = some sh → DomainAt tr img k tr.length d →
    WaitsOutside img s k ∨ ∃ tr' s' m, SRun img os hw s tr' s' ∧ Runs img os hw (tr ++ tr') ∧ tr'.length ≤ sh ∧
      (∀ e ∈ tr', e.2 ≠ .crash ∧ (∀ a v, e.2 ≠ .fault a v) ∧ ∀ k' r v, e.2 ≠ .glitch k' r v) ∧
      tr.length ≤ m ∧ m < tr.length + tr'.length ∧
      Advances img os (fun i => ((tr ++ tr')[i]?).elim s' Prod.fst) (fun i => ((tr ++ tr')[i]?).elim .crash Prod.snd)
        m k) ∧
  ∀ b st lb, InfRun img os hw st lb → BoundedFair img os hw b st lb → ∀ n k t d sh, (st n).threads k = some t →
    t.done = false → img.decl.share d = some sh → DomainAt (prefixOf st lb (n + 1)) img k n d →
    ∃ m, n ≤ m ∧ m < n + sh * b ∧ (Advances img os st lb m k ∨ WaitsOutside img (st m) k ∨
      SpinsOnOutside img os hw st lb m k ∨ lb m = .crash ∨ ∃ t', (st m).threads k = some t' ∧ t'.done = true)

/-- Every thread of a run that has not exited waits for the outside or can go on, without a crash or a fault and
    with the host keeping its contract, to a step that advances it, as A's and B's `Continues`: a thread that only spins,
    on a window or anything else, never continues. -/
def Continues (os : Os) (hw : SHw) : Prop :=
  ∀ tr s k t, SRun img os hw (SState.start os) tr s → Runs img os hw tr → s.threads k = some t → t.done = false →
    WaitsOutside img s k ∨ ∃ tr' s' m, SRun img os hw s tr' s' ∧ Runs img os hw (tr ++ tr') ∧
      (∀ e ∈ tr', e.2 ≠ .crash ∧ (∀ a v, e.2 ≠ .fault a v) ∧ ∀ k' r v, e.2 ≠ .glitch k' r v) ∧
      tr.length ≤ m ∧ m < tr.length + tr'.length ∧
      Advances img os (fun i => ((tr ++ tr')[i]?).elim s' Prod.fst) (fun i => ((tr ++ tr')[i]?).elim .crash Prod.snd)
        m k

end

end Gabbro.Core.S
