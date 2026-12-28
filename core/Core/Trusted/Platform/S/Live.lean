module

public import Core.Trusted.Platform.S.Behaviour

/-
  Infinite runs on S and the legs over them: fairness of the scheduler, what advances a thread, progress,
  availability of the declared shares and continuation.
-/

@[expose] public section

namespace Gabbro.Core.S

section
variable (img : SImage)

/-- The finite trace of the first `n` steps of an infinite run. -/
def prefixOf (st : Nat → SState) (lb : Nat → SEv) (n : Nat) : STrace := (List.range n).map fun m => (st m, lb m)

/-- An infinite run of the image from its start, along which the outside writes only through open windows
    (fresh mappings are the machine's, `SStep.call`). -/
def InfRun (os : Os) (hw : SHw) (st : Nat → SState) (lb : Nat → SEv) : Prop :=
  st 0 = (SState.start os) ∧ (∀ n, SStep img.code os hw (st n) (lb n) (st (n + 1))) ∧
  ∀ n, OutsideKeeps (prefixOf st lb n) img hw hw.confined

/-- Thread `k` can take a step in the state. -/
def Enabled (os : Os) (hw : SHw) (s : SState) (k : Nat) : Prop := ∃ e s', SStep img.code os hw s e s' ∧ e.thread = some
  k

/-- Thread `k` waits for the outside: it has entered its wait at a blocking call, or stands at one the contract
    classifies as blocking (`SysIO.blocks`), input or output, or at a look for an answer (`SysIO.looks`), as A's context
    waits at a `take`. That it waits for ever only where A's context may is `Goal.CodeModel.StallsAsA`, and that it
    looks only while a question of its context is open is `Goal.CodeModel.AsksAsA`: no look without one excuses it. -/
def WaitsOutside (s : SState) (k : Nat) : Prop :=
  ∃ t, s.threads k = some t ∧ t.done = false ∧ img.code t.rip = some .syscall ∧
    (t.blocked = true ∨ img.io.blocks (t.reg .rax) t.args = true ∨ img.io.looks (t.reg .rax) t.args = true)

end

/-- A strongly fair scheduler: a thread that can step again and again does step again and again (a stop
    signalled by it takes effect: the `stopNow` step is its own), every
    buffered store reaches memory or the buffer empties otherwise, and every issued flush
    completes, unless the machine crashes first. -/
def Fair (img : SImage) (os : Os) (hw : SHw) (st : Nat → SState) (lb : Nat → SEv) : Prop :=
  (∀ k, (∀ n, ∃ m, n ≤ m ∧ Enabled img os hw (st m) k) → ∀ n, ∃ m, n ≤ m ∧
    ((lb m).thread = some k ∨ lb m = .crash ∨ lb m = .crashWarm)) ∧
  (∀ n k t, (st n).threads k = some t → t.buf ≠ [] → ∃ m p, n ≤ m ∧
    (lb m = .drain k p ∨ lb m = .crash ∨ lb m = .crashWarm ∨
    ∀ t', (st (m + 1)).threads k = some t' → t'.buf = [])) ∧
  ∀ n k a, (k, a) ∈ (st n).flushing → ∃ m, n ≤ m ∧ (lb m = .flushDone k a ∨ lb m = .crash ∨ lb m = .crashWarm)

/-- The language operations that synchronise: a region given to a party outside the image (`reach`; a region
    handed to a context of the image is no progress, as in A; a join and a lock taken and released are none
    either, as in A). -/
def SOpV.synchronizes (reach : Nat → Bool) : SOpV → Bool
  | .give to .. => reach to
  | _ => false

/-- A strongly fair scheduler with bound `b`: a thread that can step at every step of a stretch of `b` steps
    steps within it, a buffered store reaches memory (or the buffer empties) within `b` steps, and an issued
    flush completes within `b` steps, unless the machine crashes first (as real hardware drains its buffers and
    completes its flushes in bounded time). -/
def BoundedFair (img : SImage) (os : Os) (hw : SHw) (b : Nat) (st : Nat → SState) (lb : Nat → SEv) : Prop :=
  (∀ n k, (∀ m, n ≤ m → m < n + b → Enabled img os hw (st m) k) → ∃ m, n ≤ m ∧ m < n + b ∧ (lb m).thread = some k) ∧
  (∀ n k t, (st n).threads k = some t → t.buf ≠ [] → ∃ m p, n ≤ m ∧
    m < n + b ∧ (lb m = .drain k p ∨ lb m = .crash ∨ lb m = .crashWarm ∨
    ∀ t', (st (m + 1)).threads k = some t' → t'.buf = [])) ∧
  ∀ n k a, (k, a) ∈ (st n).flushing → ∃ m, n ≤ m ∧ m < n + b ∧
    (lb m = .flushDone k a ∨ lb m = .crash ∨ lb m = .crashWarm)

/-- Thread `k` advances at step `m`: a system call of it that reaches the outside or starts or ends a thread
    (an output, an input, a spawn, an exit: as A's sends, questions, spawns and ends), or an instruction or a
    system call of it that realises a synchronising operation of the language (a give to a party outside the
    image is a system call), a give only of a region the party has no window onto yet. Spinning advances
    nothing, and neither does a loop of other system calls (mapping memory again and again). -/
def Advances (img : SImage) (os : Os) (hw : SHw) (st : Nat → SState) (lb : Nat → SEv) (m k : Nat) : Prop :=
  (∃ n args r ps, lb m = .call k n args r ps ∧ ((img.io.output n args).isSome ∨ (img.io.input n args).isSome ∨
    (os.spawn (st m).hist n args).isSome ∨ os.exits n = true)) ∨
  ∃ t o, ((∃ rip, lb m = .exec k rip) ∨ ∃ n args r ps, lb m = .call k n args r ps) ∧
    (st m).threads k = some t ∧ img.ann t.rip = some o ∧
    (o.read t).synchronizes (fun pt => img.decl.outside pt && !img.decl.device pt) = true ∧
    ∀ to base keep w, o.read t = .give to base keep w → ¬ WindowOpen (prefixOf st lb m) img hw to base m false

section
variable (img : SImage)

/-- The step `e` is an action of the outside: a write of a party outside the image (through a window), an
    input call, which the outside answers, or a signal ending a blocking call (`SEv.intr`). -/
def OutsideAct : Option (SState × SEv) → Prop
  | some (_, .outside ..) => True
  | some (_, .call _ n args _ _) => (img.io.input n args).isSome
  | some (_, .intr ..) => True
  | _ => False

/-- At step `m` thread `k` waits for the outside: it spins in place (its own steps alone bring it and memory
    back), and in every contract-keeping, crash- and fault-free run from there its next advance comes after an
    outside act (an input call, a signal ending it, or a window write it plain-reads); some such run, writing only
    through open windows, lets it advance after such an act. Work that does not repeat is no spinning. -/
def SpinsOnOutside (os : Os) (hw : SHw) (st : Nat → SState) (lb : Nat → SEv) (m k : Nat) : Prop :=
  (∃ tr' s', SRun img os hw (st m) tr' s' ∧ tr' ≠ [] ∧ (∀ e ∈ tr', (∃ rip, e.2 = .exec k rip) ∨ ∃ p, e.2 = .drain k p) ∧
    s'.threads k = (st m).threads k ∧ s'.mem = (st m).mem ∧ s'.durable = (st m).durable ∧
    ∀ i, m ≤ i → i < m + tr'.length →
      ¬ Advances img os hw (fun j => ((prefixOf st lb m ++ tr')[j]?).elim s' Prod.fst)
        (fun j => ((prefixOf st lb m ++ tr')[j]?).elim .crash Prod.snd) i k) ∧
  (∀ tr' s' i, SRun img os hw (st m) tr' s' →
    OutsideKeeps (prefixOf st lb m ++ tr') img hw hw.confined →
    (∀ e ∈ tr', e.2 ≠ .crash ∧ e.2 ≠ .crashWarm ∧ (∀ a v, e.2 ≠ .fault a v) ∧
      ∀ k' r v, e.2 ≠ .glitch k' r v ∧ ∀ k' r v npc fl, e.2 ≠ .glitchPc k' r v npc fl) → m ≤ i →
    i < m + tr'.length →
    Advances img os hw (fun j => ((prefixOf st lb m ++ tr')[j]?).elim s' Prod.fst)
      (fun j => ((prefixOf st lb m ++ tr')[j]?).elim .crash Prod.snd) i k →
    ∃ j, m ≤ j ∧ j < i ∧ OutsideAct img tr'[j - m]? ∧
      ∀ s₀ party a v, tr'[j - m]? = some (s₀, .outside party a v) →
        ∃ l x, j < l ∧ l < i ∧ x ∈ (prefixOf st lb m ++ tr').touches img l ∧ x.outside = false ∧
          x.writes = false ∧ x.addr ≤ a ∧ a < x.addr + x.len) ∧
  ∃ tr' s' i j, SRun img os hw (st m) tr' s' ∧
    OutsideKeeps (prefixOf st lb m ++ tr') img hw hw.confined ∧
    (∀ e ∈ tr', e.2 ≠ .crash ∧ e.2 ≠ .crashWarm ∧ (∀ a v, e.2 ≠ .fault a v) ∧
      ∀ k' r v, e.2 ≠ .glitch k' r v ∧ ∀ k' r v npc fl, e.2 ≠ .glitchPc k' r v npc fl) ∧
    (∀ jj s₀ party a v, tr'[jj]? = some (s₀, .outside party a v) →
      WindowOpen (prefixOf st lb m ++ tr') img hw party a (m + jj) true) ∧
    m ≤ j ∧ j < i ∧ i < m + tr'.length ∧ OutsideAct img tr'[j - m]? ∧
    (∀ s₀ party a v, tr'[j - m]? = some (s₀, .outside party a v) →
      ∃ l x, j < l ∧ l < i ∧ x ∈ (prefixOf st lb m ++ tr').touches img l ∧ x.outside = false ∧
        x.writes = false ∧ x.addr ≤ a ∧ a < x.addr + x.len) ∧
    Advances img os hw (fun j' => ((prefixOf st lb m ++ tr')[j']?).elim s' Prod.fst)
      (fun j' => ((prefixOf st lb m ++ tr')[j']?).elim .crash Prod.snd) i k

/-- Progress on S: on a fair infinite run with finitely many faults and crashes (a fairness premise of the hardware), a
    thread that has not exited advances again, or waits for the outside, unless the machine crashes first;
    threads that spin on each other never advance. -/
def Progresses (os : Os) (hw : SHw) : Prop :=
  ∀ st lb, InfRun img os hw st lb → (∀ n, InEnvelope img (prefixOf st lb n)) → Fair img os hw st lb →
    (∃ N, ∀ m, N ≤ m → (∀ a v, lb m ≠ .fault a v) ∧ (∀ k r v, lb m ≠ .glitch k r v) ∧
      (∀ k r v npc fl, lb m ≠ .glitchPc k r v npc fl) ∧ lb m ≠ .crash ∧ lb m ≠ .crashWarm) → ∀ n k t,
      (st n).threads k = some t → t.done = false →
    ∃ m, n ≤ m ∧ (Advances img os hw st lb m k ∨ WaitsOutside img (st m) k ∨ SpinsOnOutside img os hw st lb m k ∨
      lb m = .crash ∨ lb m = .crashWarm ∨ ∃ t', (st m).threads k = some t' ∧ t'.done = true)

/-- Ends on S, as A's `Finishes`: on a fair infinite run without a fault, a glitch or a crash from step `N` on, a
    thread of a context that is not declared endless exits, or from some step on it waits for the outside at each, by
    itself or for a thread that does. -/
def Finishes (os : Os) (hw : SHw) : Prop :=
  ∀ st lb, InfRun img os hw st lb → (∀ n, InEnvelope img (prefixOf st lb n)) → Fair img os hw st lb →
    ∀ N, (∀ m, N ≤ m → (∀ a v, lb m ≠ .fault a v) ∧ (∀ k r v, lb m ≠ .glitch k r v) ∧
      (∀ k r v npc fl, lb m ≠ .glitchPc k r v npc fl) ∧ lb m ≠ .crash ∧ lb m ≠ .crashWarm) →
    ∀ n k t, N ≤ n → (st n).threads k = some t → (∀ c, img.decl.ctxOf t.entry = some c → img.decl.endless c = false) →
    ∃ m, n ≤ m ∧ ((∃ t', (st m).threads k = some t' ∧ t'.done = true) ∨
      ∀ l, m ≤ l → WaitsOutside img (st l) k ∨ SpinsOnOutside img os hw st lb l k)

/-- Availability on S, as A's `SharesKept` and B's `SharesKeptB`: from every reached state a thread of a
    domain with a share of `sh` that has not exited and is not under a pending stop waits at an input or
    can go on, within `sh` steps and
    without a crash or a fault, to an advancing step; and on an infinite run under a scheduler fair with
    bound `b`, a thread of a domain with a share of `sh` that has not exited and is not under a pending
    stop advances, or waits for the outside, or spins on the outside, within `sh * b` steps, unless the
    machine crashes first or the thread ends or is signalled to stop first (it is then forced out, as a context on A at
    its `preempt`; bounded fairness owes it the drains of its buffer and its `stopNow`). The premise asks only finitely
    many crashes and a fault- and glitch-free tail, on A, B and S alike: unbounded faults could keep setting back the
    word a thread waits on, so no share is promised through them. -/
def SharesKept (os : Os) (hw : SHw) : Prop :=
  (∀ tr s k t d sh, SRun img os hw (SState.start os) tr s → RunsWithin img os hw tr → s.threads k = some t →
    t.done = false → k ∉ s.stopping.map Prod.fst →
    img.decl.share d = some sh → DomainAtEnd tr img k t d →
    WaitsOutside img s k ∨ ∃ tr' s' m, SRun img os hw s tr' s' ∧ Runs img os hw (tr ++ tr') ∧ tr'.length ≤ sh ∧
      (∀ e ∈ tr', e.2 ≠ .crash ∧ e.2 ≠ .crashWarm ∧ (∀ a v, e.2 ≠ .fault a v) ∧
        ∀ k' r v, e.2 ≠ .glitch k' r v ∧ ∀ k' r v npc fl, e.2 ≠ .glitchPc k' r v npc fl) ∧
      (∀ jj s₀ party a v, tr'[jj]? = some (s₀, .outside party a v) →
        WindowOpen (tr ++ tr') img hw party a (tr.length + jj) true) ∧
      tr.length ≤ m ∧ m < tr.length + tr'.length ∧
      Advances img os hw (fun i => ((tr ++ tr')[i]?).elim s' Prod.fst) (fun i => ((tr ++ tr')[i]?).elim .crash Prod.snd)
        m k) ∧
  ∀ b st lb, InfRun img os hw st lb → (∀ n, InEnvelope img (prefixOf st lb n)) → BoundedFair img os hw b st lb →
    (∃ N, ∀ m, N ≤ m → lb m ≠ .crash ∧ lb m ≠ .crashWarm) →
    (∃ N, ∀ m, N ≤ m → (∀ a v, lb m ≠ .fault a v) ∧ (∀ k r v, lb m ≠ .glitch k r v) ∧
      (∀ k r v npc fl, lb m ≠ .glitchPc k r v npc fl)) → ∀ n k t d sh,
    (st n).threads k = some t →
    t.done = false → k ∉ (st n).stopping.map Prod.fst → img.decl.share d = some sh →
    DomainAt (prefixOf st lb (n + 1)) img k n d →
    ∃ m, n ≤ m ∧ m < n + sh * b ∧ (Advances img os hw st lb m k ∨ WaitsOutside img (st m) k ∨
      SpinsOnOutside img os hw st lb m k ∨ lb m = .crash ∨ lb m = .crashWarm ∨
        k ∈ (st m).stopping.map Prod.fst ∨ ∃ t', (st m).threads k = some t' ∧ t'.done = true)

/-- Every thread of a run that has not exited and is not under a pending stop waits for the outside or
    can go on, without a crash or a fault and
    with the host keeping its contract and the outside writing only through the windows open to it, to a
    step that advances it, as A's and B's `Continues`: a thread that only spins,
    on a window or anything else, never continues. A thread under a pending stop is already signalled
    to end (as a context forced out is `ended` on A and falls out of `Continues` there): it executes
    nothing and ends at its `stopNow`, so no advance is promised for it. -/
def Continues (os : Os) (hw : SHw) : Prop :=
  ∀ tr s k t, SRun img os hw (SState.start os) tr s → RunsWithin img os hw tr → s.threads k = some t → t.done = false →
    k ∉ s.stopping.map Prod.fst →
    WaitsOutside img s k ∨ ∃ tr' s' m, SRun img os hw s tr' s' ∧ Runs img os hw (tr ++ tr') ∧
      (∀ e ∈ tr', e.2 ≠ .crash ∧ e.2 ≠ .crashWarm ∧ (∀ a v, e.2 ≠ .fault a v) ∧
        ∀ k' r v, e.2 ≠ .glitch k' r v ∧ ∀ k' r v npc fl, e.2 ≠ .glitchPc k' r v npc fl) ∧
      (∀ jj s₀ party a v, tr'[jj]? = some (s₀, .outside party a v) →
        WindowOpen (tr ++ tr') img hw party a (tr.length + jj) true) ∧
      tr.length ≤ m ∧ m < tr.length + tr'.length ∧
      Advances img os hw (fun i => ((tr ++ tr')[i]?).elim s' Prod.fst) (fun i => ((tr ++ tr')[i]?).elim .crash Prod.snd)
        m k

/-- Context `c` ends by a call of its own in the start `n`. -/
def STrace.ExitsIn (tr : STrace) (os : Os) (c n : Nat) : Prop :=
  ∃ i s k m args r ps, tr[i]? = some (s, .call k m args r ps) ∧ tr.startOf i = n ∧ tr.ctx img i k = some c ∧
    os.exits m = true

/-- Every key region `tr₁` makes in the start `n` has the key its place in `tr₂` has there: a key store generates its
    keys, so they are input. No key outlives its start (`SHw.keyOf`), so the keys of the others say nothing. -/
def KeysAgree (tr₁ tr₂ : STrace) (k k' : Nat → Nat → Nat) (n : Nat) : Prop :=
  ∀ i b size l p ly, tr₁.startOf i = n → tr₁.op img i = some (.alloc b size l 1 p ly) →
    k b n = k' (placed img tr₁ tr₂ n i b) n

/-- Determinism on S, as `DeterministicRuns` states it on A and B, between two hosts and two processors that compute the
    same hashes: where every context is told the same in the start `n` of two runs as far as both go, it does the same
    there as far as both go, and nothing beyond its own exit in the other run (a context that another one stops is cut
    where the scheduler had let it come, so such an end says nothing). The hosts may map anywhere, also again where they
    unmapped: addresses are compared by the mapping they lie in (`placed`). That a mapping succeeds and how large it is
    is behaviour; its base is neither told nor behaviour as a number. -/
def Deterministic (os os' : Os) (hw hw' : SHw) : Prop :=
  img.decl.deterministic = true → hw.cpuFaults = false → hw'.cpuFaults = false → hw.hash = hw'.hash →
    hw.mac = hw'.mac → ∀ tr₁ tr₂, RunsWithin img os hw tr₁ → RunsWithin img os' hw' tr₂ → ∀ n,
      KeysAgree img tr₁ tr₂ hw.keyOf hw'.keyOf n →
      (∀ c, toldIn img tr₁ tr₂ c n <+: toldIn img tr₂ tr₂ c n ∨ toldIn img tr₂ tr₂ c n <+: toldIn img tr₁ tr₂ c n) →
      ∀ c, (behaviourIn img tr₁ tr₂ c n <+: behaviourIn img tr₂ tr₂ c n ∨
          behaviourIn img tr₂ tr₂ c n <+: behaviourIn img tr₁ tr₂ c n) ∧
        (tr₁.ExitsIn img os c n → behaviourIn img tr₂ tr₂ c n <+: behaviourIn img tr₁ tr₂ c n) ∧
        (tr₂.ExitsIn img os' c n → behaviourIn img tr₁ tr₂ c n <+: behaviourIn img tr₂ tr₂ c n)

/-- The steps of the environment and the hardware along a run, in order: writes of outside parties, crashes,
    faults of memory and faults of the processor, and window hand-ons (`giveWin`); a run that stands for
    another takes the same ones, so it cannot invent a fault or a write to reach what it must show. -/
def envSeq (tr : STrace) : List SEv :=
  tr.filterMap fun p => match p.2 with
    | .outside .. | .crash | .crashWarm | .fault .. | .glitch .. | .glitchPc .. | .giveWin .. => some p.2
    | _ => none

/-- A sequentially consistent run: every store reaches memory in the step right after it, as the only store its
    thread buffers, and the stores the host makes for a call reach memory in the steps right after the call. -/
def SCRun (tr : STrace) : Prop :=
  (∀ i (s : SState) k rip o r, tr[i]? = some (s, SEv.exec k rip) → img.code rip = some (.store o r) →
    i + 1 < tr.length → ∃ s' p t, tr[i + 1]? = some (s', SEv.drain k p) ∧ s'.threads k = some t ∧
      t.buf = [p]) ∧
  ∀ i (s : SState) k n args r ps m, tr[i]? = some (s, SEv.call k n args r ps) → m < (wordPendings ps).length →
    i + 1 + m < tr.length → ∃ s' p, tr[i + 1 + m]? = some (s', SEv.drain k p)

/-- Sequential consistency on S: every run of the code in which no plain store marked atomic executes (atomic
    stores are locked) has a sequentially consistent run in which every context behaves the same, taking the
    same environment and hardware steps (`envSeq`). -/
def SeqConsistent (os : Os) (hw : SHw) : Prop :=
  ∀ tr, RunsWithin img os hw tr →
    (∀ (i : Nat) (s : SState) k rip o r, tr[i]? = some (s, SEv.exec k rip) → img.code rip = some (.store o r) →
      img.ann rip ≠ some .atomic) →
    ∃ tr', Runs img os hw tr' ∧ SCRun img tr' ∧ envSeq tr' = envSeq tr ∧ ∀ c, behaviour img tr' c =
      behaviour img tr c

/-- Portability on S: the code behaves alike on every x86-64 processor whatever its store-buffer depth and whatever it
leaves free (undefined flags,
    `rcx` and `r11` after a syscall, `hash` and `mac`, its timing and transient behaviour): every run on `hw` has a run
    on every hardware with the
    same `hash`, `mac`, keys, crashes, memory and processor faults, confinement and page size, taking the same
    environment and hardware steps
    (`envSeq`), in which every context behaves the same. Within the fault envelope: past it a fault may turn private
    words into shared ones, and which stores a load passes is then the depth of the buffer. -/
def Portable (os : Os) (hw : SHw) : Prop :=
  ∀ hw' tr, hw'.hash = hw.hash → hw'.mac = hw.mac → hw'.keyOf = hw.keyOf → hw'.crashes = hw.crashes →
    hw'.faults = hw.faults → hw'.cpuFaults = hw.cpuFaults →
    hw'.confined = hw.confined → hw'.pageBytes = hw.pageBytes →
    RunsWithin img os hw tr → ∃ tr', Runs img os hw' tr' ∧ envSeq tr' = envSeq tr ∧ ∀ c, behaviour img tr' c =
      behaviour img tr c

end

end Gabbro.Core.S
