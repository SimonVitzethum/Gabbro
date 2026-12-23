module

public import Core.Trusted.Platform.S.Steps

/-
  Machine S, its steps: the start of a program, system calls and the steps of the machine (`SStep`). The
  instructions and the hardware are in `Core`, the events, one instruction and the transient runs in `Steps`.
-/

@[expose] public section

namespace Gabbro.Core.S

/-- The first thread of a start: at address `0`, with the registers and flags `r`, `f` the environment chose. -/
def Thread.start (r : GReg → Nat) (f : Flags) : Thread := ⟨0, fun q => word (r q), f, [], false, 0, false⟩

/-- The state a program starts in under `os`: thread `0` at address `0` with the registers the operating system
    chose, memory and durable memory holding the host's persistent bytes (`os.startDurable`) at the
    addresses `os.persistent` names and zero elsewhere, as a loader hands over a disk a previous
    deployment left there. -/
def SState.start (os : Os) : SState :=
  ⟨fun j => if j = 0 then some (Thread.start os.startRegs os.startFlags) else none,
    fun a => if os.persistent a then os.startDurable a % 256 else 0,
    fun a => if os.persistent a then os.startDurable a % 256 else 0, [], 0, (0,
    0), [], os.loaded, [], [], [], []⟩

/-- The bytes `b` with the byte at `a` set to `v`. -/
def setByte (b : Bytes) (a v : Nat) : Bytes := fun x => if x = a then v % 256 else b x

/-- A thread after a stop takes effect on it: done, every register cleared (`rsp` included,
    like A's `Ctl.cleared` at a context end), flags cleared
    (its store buffer is empty: a thread stands still only once it has drained, `SStep.stopNow`). -/
def Thread.stopped (u : Thread) : Thread :=
  { u with done := true, reg := fun _ => 0, flags := cmpFlags 0 0 }

/-- A thread after its partial reset: at its entry, every register but the stack pointer cleared, the
    flags cleared, its store buffer empty, neither done nor blocked. -/
def Thread.reset (u : Thread) : Thread :=
  let r : GReg → Nat := fun q => if q = .rsp then u.reg q else 0
  { u with rip := u.entry, reg := r, flags := cmpFlags 0 0, buf := [], done := false, blocked := false }

/-- The thread a call of thread `k` forces out, if it names an existing, not yet ended thread other
    than `k` that no earlier stop call in this start has signalled, with that thread. A stop of a
    thread that does not exist, has already ended, or is already under a pending stop signals
    nothing new (standard signals coalesce per thread: the call still answers as the contract
    says, but it is no second stop), so no second pending stop is queued for it. -/
def SState.stopped (os : Os) (s : SState) (k : Nat) (t : Thread) : Option (Nat × Thread) :=
  match os.stops (t.reg .rax) t.args with
  | some j => if j = k then none else if decide (j ∈ s.stopping.map Prod.fst) then none else
    (s.threads j).bind fun u => if u.done then none else some (j, u)
  | none => none

/-- The addresses of the words of eight bytes that the bytes `[a, a + len)` touch. -/
def wordsOf (a len : Nat) : List Nat := (List.range ((a + len + 7) / 8 - a / 8)).map fun w => (a / 8 + w) * 8

/-- The stale entries a store of thread `k` leaves when it reaches memory `m`: each word it touches, as memory
    held it before. -/
def staleOf (k : Nat) (p : Pending) (m : Bytes) : List (Option Nat × Nat × Nat × List Nat) :=
  (wordsOf p.addr p.bytes.length).map fun w => (some k, w, read64 m w, [])

/-- Memory and the stale entries after the stores `bs` of thread `j` reach memory in order. -/
def drainAll (j : Nat) (bs : List Pending) (m : Bytes) (st : List (Option Nat × Nat × Nat × List Nat)) :
    Bytes × List (Option Nat × Nat × Nat × List Nat) :=
  bs.foldl (fun acc p => (p.apply acc.1, staleOf j p acc.1 ++ acc.2)) (m, st)

/-- The state after thread `k` (as `t`) made a system call answered with `r` and the stores `ps`: the caller unblocked
(`blocked := false`: its answer
    came, so a further blocking call waits again), its registers and flags as the host leaves them, the result in `rax`,
    the return address in `rcx`
    and the flags in `r11`, the thread ended when the call exits, a thread it signals a stop to put on the stopping list
    as the pair (signalled thread, calling thread), once per signalled thread (a repeated stop
    of an already signalled thread queues nothing, `SState.stopped`; it stands still by `SStep.stopNow`,
    once its buffered stores have drained; the exchange and the passing of its held regions' obligation to
    the stopper happen at this call, the clearing of its registers at `SStep.stopNow`), and a new thread
    started at the least free index where the call spawns one. The call, with its calling thread, is
    appended to the host history. A call that maps memory, or takes a mapping away and says so with zero, drains the
    caller's buffer and `ps` into memory (before a fresh range is zeroed), so no buffered store shows past the nulling
    and none lands in what the host maps there next; `mapped` records fixed ranges like host-chosen ones. -/
def callState (os : Os) (hw : SHw) (s : SState) (k : Nat) (t : Thread) (r : Nat) (ps : List Pending) : SState :=
  let rng := os.maps (t.reg .rax) t.args r
  let drains : Bool := rng.isSome || ((os.unmaps (t.reg .rax) t.args).isSome && r == 0)
  let dm' := if drains = true then (let d1 := drainAll k t.buf s.mem s.stale; drainAll k ps d1.1 d1.2)
    else (s.mem, s.stale)
  let mem0 : Bytes := match rng with
    | some (a, len) => fun x => if a ≤ x ∧ x < a + len ∧
      os.persistent x = false ∧ os.zeroesMaps = true then 0 else dm'.1 x
    | none => dm'.1
  let mapped' : List (Nat × Nat) := match rng with
    | some (a, len) => (a, len) :: s.mapped
    | none => ((os.unmaps (t.reg .rax) t.args).filter fun _ => r = 0 ∧ os.leavesMapped (t.reg .rax) t.args = false).elim
      s.mapped s.mapped.erase
  let tc : Thread := { t with
    reg := fun q => word (os.callRegs (t.reg .rax) t.args t.reg t.flags q),
    flags := os.callFlags (t.reg .rax) t.args t.reg t.flags }
  ⟨fun j => if j = k then some { (((tc.set .rax r).set .rcx (hw.retAddr (t.rip + 1))).set .r11 (hw.rflags t.flags)).next
    with
      buf := (if drains = true then [] else t.buf ++ wordPendings ps),
      done := os.exits (t.reg .rax), blocked := false }
    else match os.spawn s.hist (t.reg .rax) t.args with
      | some (entry, sp) => if (s.threads j).isNone ∧ (∀ j', j' < j → (s.threads j').isSome) then
          some ⟨entry, fun q => if q = .rsp then word sp else word (os.spawnRegs (t.reg .rax) t.args t.reg t.flags q),
            os.spawnFlags (t.reg .rax) t.args t.reg t.flags, [], false, entry, false⟩
        else s.threads j
      | none => s.threads j, mem0, s.durable, dm'.2, s.starts, s.quot, s.flushing, mapped', s.offer.erase (k, t.reg
        .rax), s.hist ++ [(k, t.reg .rax, t.args, r, ps)],
      (match s.stopped os k t with
        | some (j, _) => (j, k) :: s.stopping
        | none => s.stopping), s.aliases⟩

/-- The quotient and remainder of the last division a transient run completed (a division whose quotient
    fits), from what the run shows of it: the divider keeps it after the run is undone. -/
def lastQuot (obs : List (Nat × Nat × Nat)) : Option (Nat × Nat) :=
  ((obs.filter fun o => o.1 == 1 && o.2.2 != 0 && decide (o.2.1 / o.2.2 < wordMod)).getLast?).map
    fun o => (o.2.1 / o.2.2, o.2.1 % o.2.2)

/-- A load of eight bytes at `addr` touches the aligned word `w`: its first or its last byte lies in it (an
    unaligned load reads two words). -/
def touchesWord (addr : Option Nat) (w : Nat) : Bool :=
  addr.any fun a => decide (a / 8 = w) || decide ((a + 7) / 8 = w)

/-- The word a transient load of thread `k` at `addr` (none: a faulting division) takes from a source, if the core may
    forward one: under buffer sampling any stale entry, buffered store, register or key, a value a party planted, the
    last quotient and remainder for a division (only where divisions are not safe from stale forwarding, `divStaleSafe`
    false, as `current` is gated), and any word memory holds now; otherwise a stale entry of a word it reads only where
    bypassing its own store is admitted (as on A/B), unless a fence since bars it (`lfence` barrier): a store of its own
    buffer it may bypass, zero, and (where speculation does not follow the code) any word and register. A buffered store
    is sampled from its thread dead or alive until the store has drained (a buffer exists physically until then, and a
    trap keeps foreign buffers draining on); registers and flags only of a live thread. -/
def SState.sampleOf (s : SState) (hw : SHw) (k : Nat) (addr : Option Nat) : Src → Option Nat
  | .stale i => (s.stale[i]?).bind fun e =>
      if hw.sampling = true ∨ (touchesWord addr (e.2.1 / 8) = true ∧ hw.storeBypass = true ∧
          ¬ (hw.specBarrier = true ∧ k ∈ e.2.2.2))
      then some e.2.2.1 else none
  | .buf j p o => if hw.sampling = true ∨ j = k then
      ((s.threads j).bind fun u => u.buf.reverse[p]?).bind fun q =>
        ((wordsOf q.addr q.bytes.length)[o]?).bind fun w =>
          if hw.sampling = true ∨ hw.storeBypass = true ∨ touchesWord addr (w / 8) = true then
            some (read64 (q.apply s.mem) w) else none
    else none
  | .reg j r => if hw.sampling = true ∨ hw.specFollowsCode = false then (s.threads j).bind fun u => if u.done then none
    else some (u.reg r)
      else none
  | .key a st => if hw.sampling = true then some (hw.keyOf a st) else none
  | .zero => some 0
  | .env v => if hw.sampling = true then some v else none
  | .quot => if addr = none ∧ (hw.sampling = true ∨ hw.specFollowsCode = false ∨
      hw.divStaleSafe = false) then some s.quot.1 else none
  | .rem => if addr = none ∧ (hw.sampling = true ∨ hw.specFollowsCode = false ∨
      hw.divStaleSafe = false) then some s.quot.2 else none
  | .mem a => if hw.sampling = true ∨ hw.specFollowsCode = false then some (read64 s.mem a) else none
  | .flags j => if hw.sampling = true ∨ hw.specFollowsCode = false then
      (s.threads j).bind fun u => if u.done then none else some (hw.rflags u.flags) else none

/-- A canonical x86-64 address (48-bit sign extension): below `2 ^ 47`, or in the top half of the
    64-bit space from `2 ^ 64 - 2 ^ 47`. -/
def canonical (a : Nat) : Prop := a < 2 ^ 47 ∨ 2 ^ 64 - 2 ^ 47 ≤ a

/-- The eight bytes at `a` are not present: `a` is non-canonical, or no range mapped in this start
    (`SState.mapped`) contains all eight bytes — the `#GP`/`#PF` image of `SStep.memTrap`. -/
def badAddr (s : SState) (a : Nat) : Prop :=
  ¬ canonical a ∨ ¬ ∃ b len, (b, len) ∈ s.mapped ∧ b ≤ a ∧ a + 8 ≤ b + len

/-- One step of S: a thread executes an instruction or speculates, the oldest buffered store of a thread reaches memory
(also of a blocked thread),
    the outside makes a blocking call ready (`outsideOffer`), a thread makes a system call the host answers within its
    contract (a blocked thread only the call an offer made ready), a look for an answer finds none, a thread issues a
    flush completing word by word, the cache writes eight aligned bytes to durable memory by itself (a line may tear),
    the machine crashes, a fault sets a byte or a register. A store buffer holds at most the
    hardware's depth. A host answer's stores reach memory word by word (`wordPendings`, one drain
    step per word). A signal may end a blocking call (`intr`). A trap (`#DE`, a
    split-locked instruction under `split_lock_detect`, a fetch the image does not hold or cannot
    encode, or a memory access to a non-canonical or unmapped address: `trap`, `splitTrap`, `udTrap`,
    `memTrap`) ends the whole program under the default host disposition. -/
inductive SStep (code : Nat → Option SInstr) (os : Os) (hw : SHw) : SState → SEv → SState → Prop where
  | exec {s : SState} {k : Nat} {t t' : Thread} {i : SInstr} {m' : Bytes} :
      s.threads k = some t → t.done = false → t.blocked = false → code t.rip = some i → i.encodable = true →
      Exec hw s.starts s.mem t i t' m' →
      (∀ n, hw.bufLimit = some n → t'.buf.length ≤ n + 1) →
      (i = .mfence → ∀ a, (k, a) ∉ s.flushing) →
      (∀ o r, (i = .xchg o r ∨ i = .cmpxchg o r) → hw.splitDetect = false ∨ t.addr o % 64 ≤ 56) →
      k ∉ s.stopping.map Prod.fst →
      SStep code os hw s (.exec k t.rip) ⟨fun j => if j = k then some t' else s.threads j, m', s.durable,
        (match i with
        | .xchg o _ | .cmpxchg o _ => (wordsOf (t.addr o) 8).map (fun w => (some k, w, read64 s.mem w, [])) ++ s.stale
        | .lfence => s.stale.map fun e => (e.1, e.2.1, e.2.2.1, k :: e.2.2.2)
        | _ => s.stale), s.starts,
        (match i with
        | .div r => ((t.reg .rdx * wordMod + t.reg .rax) / t.reg r, (t.reg .rdx * wordMod + t.reg .rax) % t.reg r)
        | _ => s.quot), s.flushing, s.mapped, s.offer, s.hist, s.stopping, s.aliases⟩
  /-- The oldest buffered store reaches memory: hardware draining, which also proceeds while its thread waits. -/
  | drain {s : SState} {k : Nat} {t : Thread} {p : Pending} {rest : List Pending} :
      s.threads k = some t → t.buf = p :: rest →
      SStep code os hw s (.drain k p)
        ⟨fun j => if j = k then some { t with buf := rest } else s.threads j, p.apply s.mem, s.durable,
          staleOf k p s.mem ++ s.stale, s.starts, s.quot, s.flushing, s.mapped, s.offer, s.hist, s.stopping, s.aliases⟩
  | call {s : SState} {k r : Nat} {t : Thread} {ps : List Pending} :
      s.threads k = some t → t.done = false → code t.rip = some .syscall → os.stops (t.reg .rax) t.args ≠ some k →
      ((os.spawn s.hist (t.reg .rax) t.args).isSome → t.buf = [] ∧
        ∀ j, (s.threads j).isNone → (∀ j', j' < j → (s.threads j').isSome) → r = j ∧ j < 2 ^ 64 - 1) →
      (∀ n, hw.bufLimit = some n → t.buf.length ≤ n + 1) →
      (os.blocks (t.reg .rax) t.args = true → t.blocked = true ∧ (k, t.reg .rax) ∈ s.offer) →
      r < 2 ^ 64 → (∀ p ∈ ps, ∀ b ∈ p.bytes, b < 256) →
      os.answer s.hist (t.reg .rax) t.args (t.view s.mem) s.mapped r ps → k ∉ s.stopping.map Prod.fst →
      (∀ j, os.awaits (t.reg .rax) t.args = some j → (s.threads j).all Thread.done = true) →
      SStep code os hw s (.call k (t.reg .rax) t.args r ps) (callState os hw s k t r ps)
  | flush {s : SState} {k : Nat} {t : Thread} {o : Mem} :
      s.threads k = some t → t.done = false → t.blocked = false → code t.rip = some (.clflush o) → o.encodable = true →
      k ∉ s.stopping.map Prod.fst →
      SStep code os hw s (.flush k (t.addr o))
        ⟨fun j => if j = k then some t.next else s.threads j, s.mem, s.durable, s.stale, s.starts, s.quot,
          s.flushing ++ (List.range 8).map (fun w => (k, t.addr o / 64 * 64 + 8 * w)), s.mapped,
          s.offer, s.hist, s.stopping, s.aliases⟩
  | evict {s : SState} {w : Nat} :
      SStep code os hw s (.evict w)
        ⟨s.threads, s.mem, fun x => if w * 8 ≤ x ∧ x < w * 8 + 8 ∧ os.persistent x = true then s.mem x
          else s.durable x, s.stale, s.starts, s.quot, s.flushing, s.mapped, s.offer, s.hist, s.stopping, s.aliases⟩
  | crash {s : SState} :
      hw.crashes = true → SStep code os hw s .crash
        ⟨fun j => if j = 0 then some (Thread.start (os.restartRegs (s.starts + 1)) (os.restartFlags (s.starts + 1)))
          else none, fun x => if os.persistent x then s.durable x else 0,
          s.durable, s.stale.map (fun e => (e.1, e.2.1, e.2.2.1, [])), s.starts + 1, s.quot, [], os.loaded, [],
          s.hist ++ [restartMark], [], []⟩
  | crashWarm {s : SState} :
      (hw.crashes = true ∨ hw.stableHw = false) ∧ hw.noPartialReset = false →
      SStep code os hw s .crashWarm
        ⟨fun j => if j = 0 then some (Thread.start (os.restartRegs (s.starts + 1)) (os.restartFlags (s.starts + 1)))
          else none, fun x => if os.persistent x then s.durable x else 0,
          s.durable, s.stale.map (fun e => (e.1, e.2.1, e.2.2.1,
            [])), s.starts + 1, s.quot, [], s.mapped, [], s.hist ++ [restartMark], [], []⟩
  | fault {s : SState} {a v : Nat} :
      (hw.faults = true ∨ hw.stableHw = false) → v < 256 → SStep code os hw s (.fault a v)
        ⟨s.threads, setByte s.mem a v, if os.persistent a then setByte s.durable a v else s.durable,
          (none, a / 8 * 8, read64 s.mem (a / 8 * 8), []) :: s.stale, s.starts, s.quot, s.flushing,
          s.mapped, s.offer, s.hist, s.stopping, s.aliases⟩
  | glitch {s : SState} {k : Nat} {t : Thread} {r : GReg} {v : Nat} :
      (hw.cpuFaults = true ∨ hw.stableHw = false) → v < 2 ^ 64 →
        s.threads k = some t → t.done = false → t.blocked = false →
      k ∉ s.stopping.map Prod.fst →
      SStep code os hw s (.glitch k r v) ⟨fun j => if j = k then some (t.set r v) else s.threads j, s.mem, s.durable,
        s.stale, s.starts, s.quot, s.flushing, s.mapped, s.offer, s.hist, s.stopping, s.aliases⟩
  | spec {s : SState} {k : Nat} {t : Thread} {sc : List SpecStep} {obs : List (Nat × Nat × Nat)} :
      s.threads k = some t → t.done = false → t.blocked = false →
      (Transient code hw (s.sampleOf hw k) s.starts t s.mem sc obs ∨
      (hw.stableHw = false ∧ Transient code
        { hw with sampling := true, specBarrier := false, specFollowsCode := false,
                  doit := false, storeBypass := true }
        (s.sampleOf { hw with sampling := true, specBarrier := false, specFollowsCode := false,
                               doit := false, storeBypass := true } k)
        s.starts t s.mem sc obs)) → k ∉ s.stopping.map Prod.fst →
      SStep code os hw s (.spec k sc obs) { s with quot := (lastQuot obs).getD s.quot }
  | outside {s : SState} {party a v : Nat} :
      v < 256 → SStep code os hw s (.outside party a v)
        ⟨s.threads, setByte s.mem a v, s.durable,
        (none, a / 8 * 8, read64 s.mem (a / 8 * 8), []) :: s.stale, s.starts, s.quot, s.flushing,
        s.mapped, s.offer, s.hist, s.stopping, s.aliases⟩
  | outsideRead {s : SState} {party a : Nat} : SStep code os hw s (.outsideRead party a) s
  /-- Where the core samples its buffers, a party sharing it samples a word from any source at any time, with
      no thread of the program at a load; where speculation does not follow the code, another process reads
      the memory and the registers and flags the host saved for a thread that runs, never for a dead one. -/
  | sampled {s : SState} {src : Src} {v : Nat} :
      (hw.sampling = true ∨ hw.stableHw = false ∨ (hw.specFollowsCode = false ∧
        ((∃ a, src = .mem a) ∨ (∃ j r, src = .reg j r) ∨ ∃ j, src = .flags j))) →
      ((∀ j r, src = .reg j r → ∃ t, s.threads j = some t ∧ t.done = false) ∧ ∀ j, src = .flags j → ∃ t, s.threads j =
        some t ∧ t.done = false) →
      v < 2 ^ 64 → s.sampleOf hw 0 none src = some v →
      SStep code os hw s (.sampled src v) s

  /-- A division that faults (by zero, or a quotient too wide, `#DE`: SIGFPE, which without a handler kills the
      process) ends every thread: the trapping thread's older stores drained, every other thread's buffer kept
      (retired stores drain on after the death of a process, unlike at a crash), every register, the
      flags and the last quotient cleared, and pending stops cleared (every thread is ended). -/
  | trap {s : SState} {k : Nat} {t : Thread} {r : GReg} :
      s.threads k = some t → t.done = false → t.blocked = false → code t.rip = some (.div r) →
      ¬ (t.reg r ≠ 0 ∧ (t.reg .rdx * wordMod + t.reg .rax) / t.reg r < wordMod) → k ∉ s.stopping.map Prod.fst →
      SStep code os hw s (.trap k)
        (let dm := drainAll k t.buf s.mem s.stale
         ⟨fun j => (s.threads j).map fun u => { u with
            done := true, buf := if j = k then [] else u.buf,
            reg := fun _ => 0, flags := cmpFlags 0 0 }, dm.1, s.durable,
           dm.2, s.starts, (0, 0), s.flushing, s.mapped, [], s.hist, [], []⟩)
  /-- An issued flush completes one word of its line: the eight aligned bytes at `a`, as memory holds them
      now, are written back to durable memory (a crash during a write-back may tear the line between words). -/
  | flushDone {s : SState} {k a : Nat} :
      (k, a) ∈ s.flushing →
      SStep code os hw s (.flushDone k a)
        ⟨s.threads, s.mem, fun x => if a ≤ x ∧ x < a + 8 ∧ os.persistent x = true then s.mem x
          else s.durable x, s.stale, s.starts, s.quot, s.flushing.erase (k, a), s.mapped, s.offer, s.hist,
            s.stopping, s.aliases⟩
  /-- Without row 11 (`persistAtomic8 = false`) an eviction or flush completion may tear the
    word: byte `i` comes from memory exactly when bit `i` of `mask` stands. -/
  | evictTorn {s : SState} {w mask : Nat} :
      hw.persistAtomic8 = false →
      SStep code os hw s (.evictTorn w mask)
        ⟨s.threads, s.mem, fun x => if w * 8 ≤ x ∧ x < w * 8 + 8 ∧ os.persistent x = true ∧
            (mask / 2 ^ (x - w * 8)) % 2 = 1 then s.mem x else s.durable x, s.stale, s.starts,
          s.quot, s.flushing, s.mapped, s.offer, s.hist, s.stopping, s.aliases⟩
  | flushTorn {s : SState} {k a mask : Nat} :
      hw.persistAtomic8 = false → (k, a) ∈ s.flushing →
      SStep code os hw s (.flushTorn k a mask)
        ⟨s.threads, s.mem, fun x => if a ≤ x ∧ x < a + 8 ∧ os.persistent x = true ∧
            (mask / 2 ^ (x - a)) % 2 = 1 then s.mem x else s.durable x, s.stale, s.starts, s.quot,
          s.flushing.erase (k, a), s.mapped, s.offer, s.hist, s.stopping, s.aliases⟩
  /-- A thread at a blocking call enters its wait: until an outside act makes exactly this call ready
      (`SStep.outsideOffer`) and its answer arrives (`SStep.call`, which clears `blocked` and consumes the
      offer) it executes and speculates nothing. -/
  | wait {s : SState} {k : Nat} {t : Thread} :
      s.threads k = some t → t.done = false → code t.rip = some .syscall →
      os.blocks (t.reg .rax) t.args = true → t.blocked = false → k ∉ s.stopping.map Prod.fst →
      SStep code os hw s (.wait k)
        ⟨fun j => if j = k then some { t with blocked := true } else s.threads j, s.mem, s.durable,
          s.stale, s.starts, s.quot, s.flushing, s.mapped, s.offer, s.hist, s.stopping, s.aliases⟩
  /-- Where split-lock detection is on (`SHw.splitDetect`), a locked instruction whose word crosses a cache
      line traps as a faulting division does (the whole program ends, likewise clearing every thread's
      registers and its flags); without detection it runs atomically under a bus lock (`SStep.exec`).
      The checker refuses programs that reach one. -/
  | splitTrap {s : SState} {k : Nat} {t : Thread} {o : Mem} {r : GReg} :
      s.threads k = some t → t.done = false → t.blocked = false → o.encodable = true →
      hw.splitDetect = true →
      (code t.rip = some (.xchg o r) ∨ code t.rip = some (.cmpxchg o r)) → 56 < t.addr o % 64 →
      k ∉ s.stopping.map Prod.fst →
      SStep code os hw s (.trap k)
        (let dm := drainAll k t.buf s.mem s.stale
         ⟨fun j => (s.threads j).map fun u => { u with
            done := true, buf := if j = k then [] else u.buf,
            reg := fun _ => 0, flags := cmpFlags 0 0 }, dm.1, s.durable,
           dm.2, s.starts, (0, 0), s.flushing, s.mapped, [], s.hist, [], []⟩)
  | outsideOffer {s : SState} {k : Nat} {t : Thread} :
      s.threads k = some t → t.done = false → code t.rip = some .syscall →
      os.blocks (t.reg .rax) t.args = true → k ∉ s.stopping.map Prod.fst →
      SStep code os hw s (.offer k (t.reg .rax)) { s with offer := (k, t.reg .rax) :: s.offer }
  /-- Fetching at an address the image does not hold, or an instruction with no encoding on x86-64, traps as a faulting
      division does (`#UD`/`#PF` under the default disposition: the trapping thread's older stores drained, every other
      thread's buffer kept, every register, the flags and the quotient cleared). For the fetching thread no other step
      of its own applies there; steps of other threads and whole-machine steps still apply. -/
  | udTrap {s : SState} {k : Nat} {t : Thread} :
      s.threads k = some t → t.done = false → t.blocked = false →
      (code t.rip = none ∨ ∃ i, code t.rip = some i ∧ i.encodable = false) → k ∉ s.stopping.map Prod.fst →
      SStep code os hw s (.trap k)
        (let dm := drainAll k t.buf s.mem s.stale
         ⟨fun j => (s.threads j).map fun u => { u with
            done := true, buf := if j = k then [] else u.buf,
            reg := fun _ => 0, flags := cmpFlags 0 0 }, dm.1, s.durable,
           dm.2, s.starts, (0, 0), s.flushing, s.mapped, [], s.hist, [], []⟩)

  /-- A stop takes effect: thread `k` signalled thread `j` with an earlier stop call (`callState` put
      the pair `(j, k)` on the stopping list); `j` now stands still, its registers cleared. It is forced out by an
      interrupt, and taking one drains the store buffer (Intel SDM vol. 3, AMD APM vol. 2): the buffer is empty, and
      no store of `j` reaches memory later. Until this step the signalled thread executes nothing, but the stopper has
      long returned from its call; it learns of the standstill by a call that waits for it (`Os.awaits`). The premise
      names the pair of the stopper, and every pending pair of this victim leaves the list. -/
  | stopNow {s : SState} {k j : Nat} {u : Thread} :
      s.threads j = some u → u.done = false → (j, k) ∈ s.stopping → j ≠ k → u.buf = [] →
      SStep code os hw s (.stopNow j k)
        ⟨fun x => if x = j then some (Thread.stopped u) else s.threads x, s.mem, s.durable,
          s.stale, s.starts, s.quot, s.flushing, s.mapped, s.offer, s.hist,
          s.stopping.filter (fun p => p.1 ≠ j), s.aliases⟩
  /-- The wall clock jumps (hardware without row 28): no thread, memory or history changes; the jump is
    the visible event. -/
  | clockJump {s : SState} {v : Nat} :
      hw.monotonicClock = false → SStep code os hw s (.clockJump v) s
  /-- A partial reset (hardware without row 30): thread `k` starts again at its entry with cleared
    registers but its stack pointer, an empty buffer and no pending flush, while every other thread
    and all memory run on. -/
  | resetDev {s : SState} {k : Nat} {t : Thread} :
      hw.noPartialReset = false → s.threads k = some t →
      SStep code os hw s (.resetDev k)
        { s with threads := fun j => if j = k then some (Thread.reset t) else s.threads j,
                 flushing := s.flushing.filter fun p => p.1 != k }
  /- Row 24 (`SHw.noUndeclaredAccess`): an undeclared party writes any byte with any value, no
      window and no declaration; `MemSafe` sees it. -/
  | undWrite {s : SState} {party a v : Nat} :
      hw.noUndeclaredAccess = false → v < 256 →
      SStep code os hw s (.undWrite party a v)
        ⟨s.threads, setByte s.mem a v, s.durable,
          (none, a / 8 * 8, read64 s.mem (a / 8 * 8), []) :: s.stale, s.starts, s.quot, s.flushing,
          s.mapped, s.offer, s.hist, s.stopping, s.aliases⟩
  /- Row 24: an undeclared party reads any byte; the state does not change. -/
  | undRead {s : SState} {party a : Nat} :
      hw.noUndeclaredAccess = false → SStep code os hw s (.undRead party a) s
  /- Row 24: an undeclared party sets any register of a running thread, as a tracer does. -/
  | undSet {s : SState} {k : Nat} {t : Thread} {r : GReg} {v : Nat} :
      hw.noUndeclaredAccess = false → v < 2 ^ 64 → s.threads k = some t → t.done = false →
      k ∉ s.stopping.map Prod.fst →
      SStep code os hw s (.undSet k r v)
        ⟨fun j => if j = k then some (t.set r v) else s.threads j, s.mem, s.durable,
          s.stale, s.starts, s.quot, s.flushing, s.mapped, s.offer, s.hist, s.stopping, s.aliases⟩
  /- Row 24: an undeclared party sets the instruction pointer of a running thread. -/
  | undRip {s : SState} {k : Nat} {t : Thread} {npc : Nat} :
      hw.noUndeclaredAccess = false → s.threads k = some t → t.done = false → k ∉ s.stopping.map Prod.fst →
      SStep code os hw s (.undRip k npc)
        ⟨fun j => if j = k then some { t with rip := npc } else s.threads j, s.mem, s.durable,
          s.stale, s.starts, s.quot, s.flushing, s.mapped, s.offer, s.hist, s.stopping, s.aliases⟩
  /- Row 25 (`SHw.residentPrivate`): the host copies a byte out of memory to a place an
      observer can read; the state does not change, the copy stays readable after an erasure. -/
  | copyOut {s : SState} {a v : Nat} :
      hw.residentPrivate = false → v = s.mem a → SStep code os hw s (.copyOut a v) s
  /- Row 26 (`SHw.noPhysicalObservation`): a party observes a byte physically, at observer
      level zero; the state does not change. -/
  | physObs {s : SState} {a v : Nat} :
      hw.noPhysicalObservation = false → v = s.mem a → SStep code os hw s (.physObs a v) s
  /- Row 27 (`SHw.noRestore`): the host restores the whole state — threads, memory, host
      history, clock — to any earlier state of the run. -/
  | restore {s t : SState} :
      hw.noRestore = false → SStep code os hw s .restore t
  /-- A party hands a window it holds to another party inside the host; the state does not
    change (`WindowOpen.transfer` reads the receiver's window). -/
  | giveWin {s : SState} {src dst base size : Nat} {w : Bool} :
      SStep code os hw s (.giveWin src dst base size w) s
  /- Row 24: an undeclared party reads any general register of any thread, a done thread's
    saved registers included; the state does not change, and `MemSafe` sees the read. -/
  | undRegRead {s : SState} {k : Nat} {t : Thread} {r : GReg} {v : Nat} :
      hw.noUndeclaredAccess = false → v < 2 ^ 64 → s.threads k = some t → v = t.reg r →
      SStep code os hw s (.undRegRead k r v) s
  /- Row 24: an undeclared party reads the flags of any thread, done ones included, as the
    `rflags` word `hw.rflags` gives them; the state does not change. -/
  | undFlagsRead {s : SState} {k : Nat} {t : Thread} {v : Nat} :
      hw.noUndeclaredAccess = false → v < 2 ^ 64 → s.threads k = some t → v = hw.rflags t.flags →
      SStep code os hw s (.undFlagsRead k v) s
  /- Row 24: an undeclared party sets only the flags of a thread (packed `v`, `flagsOfNat`),
    no register: as `undSet` but flags alone; the state changes only in those flags. -/
  | undFlagsSet {s : SState} {k : Nat} {t : Thread} {v : Nat} :
      hw.noUndeclaredAccess = false → v < 2 ^ 64 → s.threads k = some t →
      SStep code os hw s (.undFlagsSet k v)
        { s with threads := fun j => if j = k then some { t with flags := flagsOfNat v } else s.threads j }
  /- Row 25 (`SHw.residentPrivate`): the host aliases a physical range at a second virtual
    address; recorded in `aliases`, which `MemSafe` reads at every access. -/
  | aliasPage {s : SState} {virt phys size : Nat} :
      hw.residentPrivate = false → virt ≠ phys → 0 < size → virt + size ≤ 2 ^ 64 →
      phys + size ≤ 2 ^ 64 →
      SStep code os hw s (.aliasPage virt phys size) { s with aliases := (virt, phys, size) :: s.aliases }
  /- Row 26 (`SHw.noPhysicalObservation`): a physical trace observes a thread's control flow
    (`rip`, next address) with no byte observed; the state does not change and `MemSafe`
    sees the trace step. -/
  | physObsCF {s : SState} {k : Nat} {t : Thread} {rip nxt : Nat} :
      hw.noPhysicalObservation = false → s.threads k = some t → rip = t.rip →
      SStep code os hw s (.physObsCF k rip nxt) s
  /-- A load, store, locked access or `clflush` to a non-canonical address or outside every mapped
      range traps as a faulting division does (`#GP`/`#PF` under the default disposition: the
      trapping thread's older stores drained, every other thread's buffer kept, every register, the
      flags and the quotient cleared), like `udTrap`. The checker and the legs refuse it for accepted
      programs (`MemSafe` forbids the trap, as for `udTrap`); transient accesses stay
      over-approximated (`Transient` runs them at any address). -/
  | memTrap {s : SState} {k : Nat} {t : Thread} {o : Mem} :
      s.threads k = some t → t.done = false → t.blocked = false → o.encodable = true →
      ((∃ d, code t.rip = some (.load d o)) ∨ (∃ r, code t.rip = some (.store o r)) ∨
        (∃ r, code t.rip = some (.xchg o r)) ∨ (∃ r, code t.rip = some (.cmpxchg o r)) ∨
        code t.rip = some (.clflush o)) →
      badAddr s (t.addr o) → k ∉ s.stopping.map Prod.fst →
      SStep code os hw s (.trap k)
        (let dm := drainAll k t.buf s.mem s.stale
         ⟨fun j => (s.threads j).map fun u => { u with
            done := true, buf := if j = k then [] else u.buf,
            reg := fun _ => 0, flags := cmpFlags 0 0 }, dm.1, s.durable,
           dm.2, s.starts, (0, 0), s.flushing, s.mapped, [], s.hist, [], []⟩)
  /-- A signal ends a blocking call: the environment step of a real signal interrupting a blocking
      read or write. The thread returns from the call at once with the error answer `-EINTR` (`rax`,
      as a word `2 ^ 64 - 4`), no stores, past the `syscall` with `rcx`/`r11` as a call leaves them,
      its offer consumed and no host answer recorded (the host never answered). Gated by the host
      contract: signals are possible unless the contract excludes them (`Os.signals`, `OsOk`). -/
  | intr {s : SState} {k : Nat} {t : Thread} :
      s.threads k = some t → t.done = false → t.blocked = true → code t.rip = some .syscall →
      os.blocks (t.reg .rax) t.args = true → os.signals = true → k ∉ s.stopping.map Prod.fst →
      SStep code os hw s (.intr k)
        ⟨fun j => if j = k then some
          { (((t.set .rax (wordMod - 4)).set .rcx (hw.retAddr (t.rip + 1))).set .r11
              (hw.rflags t.flags)).next with blocked := false } else s.threads j,
          s.mem, s.durable, s.stale, s.starts, s.quot, s.flushing, s.mapped,
          s.offer.erase (k, t.reg .rax), s.hist, s.stopping, s.aliases⟩
  /-- A look for an answer (`Os.looks`) finds none: the thread goes on at once with `rax` and `rdx` zero (a look that
      finds one is a call, which keeps the `rdx` the thread passed). The outside chooses it at every look. -/
  | miss {s : SState} {k : Nat} {t : Thread} :
      s.threads k = some t → t.done = false → code t.rip = some .syscall → os.looks (t.reg .rax) t.args = true →
      k ∉ s.stopping.map Prod.fst →
      SStep code os hw s (.miss k)
        { s with
          threads := fun j => if j = k then
            some ((((t.set .rax 0).set .rdx 0).set .rcx (hw.retAddr (t.rip + 1))).set .r11 (hw.rflags t.flags)).next
          else s.threads j }
  /- Row 29 (`SHw.stableHw`): without the row firmware flips any other row field mid-run; without row 18
    (`SHw.imageIntact`) the image or the bookkeeping changes (field `18`). The state does not change here
    (the flipped semantics is not modelled in every guard); `MemSafe` refuses the step. -/
  | hwFlip {s : SState} {k v : Nat} :
      hw.stableHw = false ∨ (k = 18 ∧ hw.imageIntact = false) → SStep code os hw s (.hwFlip k v) s
  /- Row 27 (`SHw.noRestore`): without the row the host forks the whole state; both branches
    run on (the current branch is unchanged here). -/
  | fork {s : SState} :
      hw.noRestore = false → SStep code os hw s .fork s
  /- A processor fault that also sets the instruction pointer and the flags (a glitch skipping
    instructions), as `glitch` but rip and flags move too. -/
  | glitchPc {s : SState} {k : Nat} {t : Thread} {r : GReg} {v npc : Nat} {fl : Flags} :
      (hw.cpuFaults = true ∨ hw.stableHw = false) → v < 2 ^ 64 → npc < 2 ^ 64 →
        s.threads k = some t → t.done = false → t.blocked = false →
      k ∉ s.stopping.map Prod.fst →
      SStep code os hw s (.glitchPc k r v npc fl)
        ⟨fun j => if j = k then some { (t.set r v) with rip := npc, flags := fl } else s.threads j, s.mem,
          s.durable, s.stale, s.starts, s.quot, s.flushing, s.mapped, s.offer, s.hist, s.stopping,
          s.aliases⟩

end Gabbro.Core.S
