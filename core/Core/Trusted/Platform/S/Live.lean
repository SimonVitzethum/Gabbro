module

public import Core.Trusted.Platform.S.Relational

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

/-- An infinite run of the image from its start, along which the host keeps its contract (fresh mappings,
    outside writes only through open windows). -/
def InfRun (os : Os) (hw : SHw) (st : Nat → SState) (lb : Nat → SEv) : Prop :=
  st 0 = (SState.start os) ∧ (∀ n, SStep img.code os hw (st n) (lb n) (st (n + 1))) ∧
  ∀ n, FreshMaps img.io img.decl.durable (prefixOf st lb n) ∧ OutsideKeeps (prefixOf st lb n) img hw hw.confined

/-- Thread `k` can take a step in the state. -/
def Enabled (os : Os) (hw : SHw) (s : SState) (k : Nat) : Prop := ∃ e s', SStep img.code os hw s e s' ∧ e.thread = some k

/-- Thread `k` waits for the outside: it is at a system call that asks the outside a question. -/
def WaitsOutside (s : SState) (k : Nat) : Prop :=
  ∃ t, s.threads k = some t ∧ t.done = false ∧ img.code t.rip = some .syscall ∧
    (img.io.input (t.reg .rax) t.args).isSome

end

/-- A strongly fair scheduler: a thread that can step again and again does step again and again, every
    buffered store reaches memory or the buffer empties otherwise (a stop drains it), and every issued flush
    completes, unless the machine crashes first. -/
def Fair (img : SImage) (os : Os) (hw : SHw) (st : Nat → SState) (lb : Nat → SEv) : Prop :=
  (∀ k, (∀ n, ∃ m, n ≤ m ∧ Enabled img os hw (st m) k) → ∀ n, ∃ m, n ≤ m ∧ ((lb m).thread = some k ∨ lb m = .crash)) ∧
  (∀ n k t, (st n).threads k = some t → t.buf ≠ [] → ∃ m p, n ≤ m ∧ (lb m = .drain k p ∨ lb m = .crash ∨
    ∀ t', (st (m + 1)).threads k = some t' → t'.buf = [])) ∧
  ∀ n k a, (k, a) ∈ (st n).flushing → ∃ m, n ≤ m ∧ (lb m = .flushDone k a ∨ lb m = .crash)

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
  (∀ n k t, (st n).threads k = some t → t.buf ≠ [] → ∃ m p, n ≤ m ∧ m < n + b ∧ (lb m = .drain k p ∨ lb m = .crash ∨
    ∀ t', (st (m + 1)).threads k = some t' → t'.buf = [])) ∧
  ∀ n k a, (k, a) ∈ (st n).flushing → ∃ m, n ≤ m ∧ m < n + b ∧ (lb m = .flushDone k a ∨ lb m = .crash)


/-- Thread `k` advances at step `m`: a system call of it that reaches the outside or starts or ends a thread
    (an output, an input, a spawn, an exit: as A's sends, questions, spawns and ends), or an instruction or a
    system call of it that realises a synchronising operation of the language (a give to a party outside the
    image is a system call), a give only of a region the party has no window onto yet. Spinning advances
    nothing, and neither does a loop of other system calls (mapping memory again and again). -/
def Advances (img : SImage) (os : Os) (hw : SHw) (st : Nat → SState) (lb : Nat → SEv) (m k : Nat) : Prop :=
  (∃ n args r ps, lb m = .call k n args r ps ∧ ((img.io.output n args).isSome ∨ (img.io.input n args).isSome ∨
    (os.spawn n args).isSome ∨ os.exits n = true)) ∨
  ∃ t o, ((∃ rip, lb m = .exec k rip) ∨ ∃ n args r ps, lb m = .call k n args r ps) ∧
    (st m).threads k = some t ∧ img.ann t.rip = some o ∧
    (o.read t).synchronizes img.decl.outside = true ∧
    ∀ to base keep w, o.read t = .give to base keep w → ¬ WindowOpen (prefixOf st lb m) img hw to base m false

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
    call, or a write through a window to a byte a thread of the image then reads, by a plain load or a call
    that reads it, never a locked instruction, before `k` advances): a
    driver polling a device, or a thread joining a worker that polls its input or a window; and some such run,
    in which the outside writes only through the windows open to it, lets `k` advance after such an action (a
    thread that no action of the outside can release, as two threads spinning on each other, waits for
    nothing outside). A write of the outside elsewhere does not count. Work that does not repeat is no spinning, and a spin that sees the outside's action and spins
    on is caught by `Continues`. -/
def SpinsOnOutside (os : Os) (hw : SHw) (st : Nat → SState) (lb : Nat → SEv) (m k : Nat) : Prop :=
  (∃ tr' s', SRun img os hw (st m) tr' s' ∧ tr' ≠ [] ∧ (∀ e ∈ tr', (∃ rip, e.2 = .exec k rip) ∨ ∃ p, e.2 = .drain k p) ∧
    s'.threads k = (st m).threads k ∧ s'.mem = (st m).mem ∧ s'.durable = (st m).durable ∧
    ∀ i, m ≤ i → i < m + tr'.length →
      ¬ Advances img os hw (fun j => ((prefixOf st lb m ++ tr')[j]?).elim s' Prod.fst)
        (fun j => ((prefixOf st lb m ++ tr')[j]?).elim .crash Prod.snd) i k) ∧
  (∀ tr' s' i, SRun img os hw (st m) tr' s' → FreshMaps img.io img.decl.durable (prefixOf st lb m ++ tr') →
    OutsideKeeps (prefixOf st lb m ++ tr') img hw hw.confined →
    (∀ e ∈ tr', e.2 ≠ .crash ∧ (∀ a v, e.2 ≠ .fault a v) ∧ ∀ k' r v, e.2 ≠ .glitch k' r v) → m ≤ i →
    i < m + tr'.length →
    Advances img os hw (fun j => ((prefixOf st lb m ++ tr')[j]?).elim s' Prod.fst)
      (fun j => ((prefixOf st lb m ++ tr')[j]?).elim .crash Prod.snd) i k →
    ∃ j, m ≤ j ∧ j < i ∧ OutsideAct img tr'[j - m]? ∧
      ∀ s₀ party a v, tr'[j - m]? = some (s₀, .outside party a v) →
        ∃ l x, j < l ∧ l < i ∧ x ∈ (prefixOf st lb m ++ tr').touches img l ∧ x.outside = false ∧
          x.writes = false ∧ x.addr ≤ a ∧ a < x.addr + x.len) ∧
  ∃ tr' s' i j, SRun img os hw (st m) tr' s' ∧ FreshMaps img.io img.decl.durable (prefixOf st lb m ++ tr') ∧
    OutsideKeeps (prefixOf st lb m ++ tr') img hw hw.confined ∧
    (∀ e ∈ tr', e.2 ≠ .crash ∧ (∀ a v, e.2 ≠ .fault a v) ∧ ∀ k' r v, e.2 ≠ .glitch k' r v) ∧
    (∀ jj s₀ party a v, tr'[jj]? = some (s₀, .outside party a v) →
      WindowOpen (prefixOf st lb m ++ tr') img hw party a (m + jj) true) ∧
    m ≤ j ∧ j < i ∧ i < m + tr'.length ∧ OutsideAct img tr'[j - m]? ∧
    (∀ s₀ party a v, tr'[j - m]? = some (s₀, .outside party a v) →
      ∃ l x, j < l ∧ l < i ∧ x ∈ (prefixOf st lb m ++ tr').touches img l ∧ x.outside = false ∧
        x.writes = false ∧ x.addr ≤ a ∧ a < x.addr + x.len) ∧
    Advances img os hw (fun j' => ((prefixOf st lb m ++ tr')[j']?).elim s' Prod.fst)
      (fun j' => ((prefixOf st lb m ++ tr')[j']?).elim .crash Prod.snd) i k

/-- Progress on S: on a fair infinite run with finitely many faults (a fairness premise of the hardware), a
    thread that has not exited advances again, or waits for the outside, unless the machine crashes first;
    threads that spin on each other never advance. -/
def Progresses (os : Os) (hw : SHw) : Prop :=
  ∀ st lb, InfRun img os hw st lb → Fair img os hw st lb →
    (∃ N, ∀ m, N ≤ m → (∀ a v, lb m ≠ .fault a v) ∧ ∀ k r v, lb m ≠ .glitch k r v) → ∀ n k t, (st n).threads k = some t → t.done = false →
    ∃ m, n ≤ m ∧ (Advances img os hw st lb m k ∨ WaitsOutside img (st m) k ∨ SpinsOnOutside img os hw st lb m k ∨
      lb m = .crash ∨ ∃ t', (st m).threads k = some t' ∧ t'.done = true)

/-- Availability on S, as B's `SharesKeptB`: from every reached state a thread of a domain with a share of `sh`
    that has not exited waits at an input or can go on, within `sh` steps and without a crash or a fault, to an
    advancing step; and on an infinite run under a scheduler fair with bound `b`, a thread of a domain with a
    share of `sh` that has not exited advances, or waits for the outside, within `sh * b` steps, unless the
    machine crashes first. -/
def SharesKept (os : Os) (hw : SHw) : Prop :=
  (∀ tr s k t d sh, SRun img os hw (SState.start os) tr s → Runs img os hw tr → s.threads k = some t → t.done = false →
    img.decl.share d = some sh → DomainAtEnd tr img k t d →
    WaitsOutside img s k ∨ ∃ tr' s' m, SRun img os hw s tr' s' ∧ Runs img os hw (tr ++ tr') ∧ tr'.length ≤ sh ∧
      (∀ e ∈ tr', e.2 ≠ .crash ∧ (∀ a v, e.2 ≠ .fault a v) ∧ ∀ k' r v, e.2 ≠ .glitch k' r v) ∧
      (∀ jj s₀ party a v, tr'[jj]? = some (s₀, .outside party a v) →
        WindowOpen (tr ++ tr') img hw party a (tr.length + jj) true) ∧
      tr.length ≤ m ∧ m < tr.length + tr'.length ∧
      Advances img os hw (fun i => ((tr ++ tr')[i]?).elim s' Prod.fst) (fun i => ((tr ++ tr')[i]?).elim .crash Prod.snd)
        m k) ∧
  ∀ b st lb, InfRun img os hw st lb → BoundedFair img os hw b st lb → ∀ n k t d sh, (st n).threads k = some t →
    t.done = false → img.decl.share d = some sh → DomainAt (prefixOf st lb (n + 1)) img k n d →
    ∃ m, n ≤ m ∧ m < n + sh * b ∧ (Advances img os hw st lb m k ∨ WaitsOutside img (st m) k ∨
      SpinsOnOutside img os hw st lb m k ∨ lb m = .crash ∨ ∃ t', (st m).threads k = some t' ∧ t'.done = true)

/-- Every thread of a run that has not exited waits for the outside or can go on, without a crash or a fault and
    with the host keeping its contract and the outside writing only through the windows open to it, to a
    step that advances it, as A's and B's `Continues`: a thread that only spins,
    on a window or anything else, never continues. -/
def Continues (os : Os) (hw : SHw) : Prop :=
  ∀ tr s k t, SRun img os hw (SState.start os) tr s → Runs img os hw tr → s.threads k = some t → t.done = false →
    WaitsOutside img s k ∨ ∃ tr' s' m, SRun img os hw s tr' s' ∧ Runs img os hw (tr ++ tr') ∧
      (∀ e ∈ tr', e.2 ≠ .crash ∧ (∀ a v, e.2 ≠ .fault a v) ∧ ∀ k' r v, e.2 ≠ .glitch k' r v) ∧
      (∀ jj s₀ party a v, tr'[jj]? = some (s₀, .outside party a v) →
        WindowOpen (tr ++ tr') img hw party a (tr.length + jj) true) ∧
      tr.length ≤ m ∧ m < tr.length + tr'.length ∧
      Advances img os hw (fun i => ((tr ++ tr')[i]?).elim s' Prod.fst) (fun i => ((tr ++ tr')[i]?).elim .crash Prod.snd)
        m k

end

end Gabbro.Core.S
