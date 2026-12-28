module

public import Core.Trusted.Platform.S.Legs

/-
  The further guarantees of a run on S, again on S's trace alone: answers acted on are the newest, the
  cryptographic hygiene of key and nonce regions, constant-duration comparisons, budgets and hold limits
  counted in instructions, crash consistency of durable memory, protocols, reach and declared releases, and
  every question asked and every context started once per start. Time on S is the number of instructions,
  system calls and flushes of threads; a crash restarts the program, so every count starts again.
-/

@[expose] public section

namespace Gabbro.Core.S

section
variable (tr : STrace) (img : SImage) (hw : SHw)

/-- Answers acted on are current: a thread acts only on the value of the newest answer to the question it
    received in the same start. -/
def Current : Prop :=
  ∀ i k q v, tr.thread i = some k → tr.op img i = some (.use q v) →
    ∃ j l, j < i ∧ tr.input img j k q l v ∧ ¬ CrashBetween tr j i ∧
      ∀ j' l' v', j < j' → j' < i → ¬ tr.input img j' k q l' v'

/-- The allocation at `c` created a region of kind `kind` covering the address `a`, live at `i`. -/
def LiveKindAt (c i kind a : Nat) : Prop :=
  ∃ base size label purpose ly, tr.op img c = some (.alloc base size label kind purpose ly) ∧ base ≤ a ∧
    a < base + size ∧ LiveAt tr img c i

/-- The cryptographic operation at `i` uses the nonce value `v`: the word at its nonce address as its thread
    reads it, whether the operation is an instruction or a system call. -/
def NonceAt (i v : Nat) : Prop :=
  ∃ s k t key nonce p, (tr[i]?).map Prod.fst = some s ∧ tr.thread i = some k ∧ s.threads k = some t ∧
    tr.op img i = some (.crypto key (some nonce) p) ∧ read64 (t.view s.mem) nonce = v

/-- The cryptographic operation at `i` uses the key region at `key`. -/
def KeyOf (i key : Nat) : Prop := ∃ nonce p, tr.op img i = some (.crypto key nonce p)

/-- Step `m` overwrites the whole word at `dest` in memory as the reading thread `own` (when it has one) sees it, after
the wrap step `w`: by a store
    of that thread (which its own loads read through its buffer), by a drain of a store issued strictly after `w` (the
    drain of the wrap's own
    buffered store, or of a     call's stores made at `w`, overwrites nothing new and is no healing), by a stop draining
    the issuing thread's buffered
    call store at its exit or an ordinary buffered store of the stopped thread (both drained into memory
    by the stop), by a locked exchange or successful compare-exchange writing memory directly, or
    silently drained by a mapping or unmapping call of its thread (its buffer and the answer's stores); or the word is
    memory of its own no more: a crash lost it, or a call mapped the range anew (as a creation on A and B). -/
def WrapHealed (w m dest : Nat) (own : Option Nat) : Prop :=
  (∃ s₂ k₂ rip₂ t₂ o₂, tr[m]? = some (s₂, SEv.exec k₂ rip₂) ∧ own = some k₂ ∧ s₂.threads k₂ = some t₂ ∧
    (∃ r, img.code rip₂ = some (.store o₂ r)) ∧ t₂.addr o₂ ≤ dest ∧ dest + 8 ≤ t₂.addr o₂ + 8 ∧ w < m) ∨
  (∃ s₂ k₂ p, tr[m]? = some (s₂, SEv.drain k₂ p) ∧ p.addr ≤ dest ∧ dest + 8 ≤ p.addr + p.bytes.length ∧
      ((∃ o, w < o ∧ tr.DrainOf img o m) ∨
      (∃ o s₃ n args r ps pre suf a, tr[o]? = some (s₃, SEv.call k₂ n args r ps) ∧
        wordPendings ps = pre ++ p :: suf ∧
        w < o ∧ a ≤ o ∧ (a = 0 ∨ ∃ sc, tr[a - 1]? = some (sc,
          SEv.crash) ∨ ∃ sc, tr[a - 1]? = some (sc, SEv.crashWarm)) ∧
        ¬ CrashBetween tr (a - 1) (m + 1) ∧ tr.storesIn img k₂ a o + pre.length = tr.drainsIn img k₂ a m))) ∨
  (∃ s₂ k₂ rip₂ t₂ o₂, tr[m]? = some (s₂, SEv.exec k₂ rip₂) ∧ s₂.threads k₂ = some t₂ ∧
    (∃ r, img.code rip₂ = some (.locked .xchg o₂ r) ∨ img.code rip₂ = some (.locked .cmpxchg o₂ r) ∧
        read64 s₂.mem (t₂.addr o₂) % wordMod = t₂.reg .rax % wordMod) ∧
    t₂.addr o₂ ≤ dest ∧ dest + 8 ≤ t₂.addr o₂ + 8 ∧ w < m) ∨
  (∃ s₂ k₂ n args r ps t₂ p o, tr[m]? = some (s₂, SEv.call k₂ n args r ps) ∧ s₂.threads k₂ = some t₂ ∧
    img.io.drains n args r = true ∧ p ∈ t₂.buf ++ wordPendings ps ∧ p.addr ≤ dest ∧
    dest + 8 ≤ p.addr + p.bytes.length ∧
    w < m ∧ w < o ∧ o ≤ m ∧ ¬ CrashBetween tr o m ∧
    ((∃ s₃ rip₃ t₃ o₃ r₃, tr[o]? = some (s₃, SEv.exec k₂ rip₃) ∧ img.code rip₃ = some (.store o₃ r₃) ∧
      s₃.threads k₂ = some t₃ ∧ p = ⟨t₃.addr o₃, bytesOf (t₃.reg r₃)⟩) ∨
        (o = m ∧ p ∈ wordPendings ps))) ∨
  (∃ s₂, tr[m]? = some (s₂, SEv.crash)) ∨
  ∃ s₂ k₂ n args r ps a len, tr[m]? = some (s₂, SEv.call k₂ n args r ps) ∧ img.io.maps n args r = some (a, len) ∧
    a ≤ dest ∧ dest + 8 ≤ a + len ∧ w < m

/-- Cryptographic hygiene on S (kind `1` is a key region, kind `2` a nonce region): no access reaches a live key region;
    a cryptographic operation uses a live key region of its own purpose that its thread holds and a nonce from a live
    nonce region its thread holds, whose value no other operation with the same key region uses, or no nonce and then a
    key region no other operation uses (a keyed hash is deterministic, so two results under one key compare their
    inputs); a wrap takes a live key region its thread holds and writes into a live region outside the durable range
    that is no key region, which its thread holds with the right to write; every keyed hash is such an operation on its
    key register (as A's `mac` is a cryptographic step without a nonce). Nonces are unique per key region in a start,
    and a key region used without a nonce serves one operation in a start (each creation has its own key, `SHw.keyOf`).
    A key leaves only by wrap, as in A and B: no window the host opens to a party outside the image covers a byte of a
    live key region, and no system call sends or reads a byte of one. And as in A and B, no step reads a wrap's
    destination word back — by a load, a locked exchange or a locked compare-exchange overlapping it, a system call
    reading it, or a party outside reading it — before a store of the reading thread, a drain of a store issued after
    the wrap, or a locked exchange or successful compare-exchange has overwritten the whole word with no crash between
    the overwrite and the read (the drain of the wrap's own store is no such overwrite); a comparison reads registers,
    so the load covers a comparison's read-back too, and transient reads are not steps of the run and are not covered
    here, as in A and B. -/
def CryptoHygiene : Prop :=
  (∀ i a c, tr.access img i = some a → ¬ LiveKindAt tr img c i 1 a.addr) ∧
  (∀ i (s : SState) k n args r ps to base size w, tr[i]? = some (s, SEv.call k n args r ps) →
    img.io.grants n args = some (to, base, size, w) → ∀ c x, base ≤ x → x < base + size → ¬ LiveKindAt tr img c i 1 x) ∧
  (∀ i (s : SState) k n args r ps a len, tr[i]? = some (s, SEv.call k n args r ps) → img.io.reads n args = some (a, len)
    →
    ∀ x c, a ≤ x → x < a + len → ¬ LiveKindAt tr img c i 1 x) ∧
  (∀ i key nonce p, tr.op img i = some (.crypto key nonce p) →
    (∃ c size label ly, tr.op img c = some (.alloc key size label 1 p ly) ∧ LiveAt tr img c i) ∧
    (∃ k, tr.thread i = some k ∧ HoldsAt tr img k key i) ∧
    (∀ nv, nonce = some nv → ∃ c base size label, LiveKindAt tr img c i 2 nv ∧ Allocates tr img c base size label ∧
      base ≤ nv ∧ nv < base + size ∧ ∃ k, tr.thread i = some k ∧ HoldsAt tr img k base i) ∧
    (2 ^ 63 ≤ p → nonce = none) ∧
    (nonce = none → p < 2 ^ 63 → ∀ j, j ≠ i → KeyOf tr img j key → CrashBetween tr j i ∨ CrashBetween tr i j) ∧
    ∀ j v, j ≠ i → KeyOf tr img j key → NonceAt tr img i v → NonceAt tr img j v →
      CrashBetween tr j i ∨ CrashBetween tr i j) ∧
  (∀ (i : Nat) (s : SState) k rip d kr a, tr[i]? = some (s, SEv.exec k rip) → img.code rip = some (.mac d kr a) →
    ∃ p, img.ann rip = some (.crypto kr none p)) ∧
  (∀ i j base size size' label label' p p' ly ly', j < i → tr.op img j = some (.alloc base size label 1 p ly) →
    tr.op img i = some (.alloc base size' label' 1 p' ly') → CrashBetween tr j i) ∧
  (∀ i key dest, tr.op img i = some (.wrap key dest) →
    (∃ c size label p ly, tr.op img c = some (.alloc key size label 1 p ly) ∧ LiveAt tr img c i) ∧
    (∃ k, tr.thread i = some k ∧ HoldsAt tr img k key i) ∧
    ∃ c kind base size label, LiveKindAt tr img c i kind dest ∧ kind = 0 ∧ Allocates tr img c base size label ∧
      base ≤ dest ∧ dest + 8 ≤ base + size ∧
      (∀ x, dest ≤ x → x < dest + 8 → ¬ Taint.inDurable img x) ∧
        ∃ k, tr.thread i = some k ∧ HoldsWith tr img k base i true) ∧
  (∀ i key dest j s k rip t o, tr.op img i = some (.wrap key dest) → tr[j]? = some (s, SEv.exec k rip) →
    s.threads k = some t → i < j →
    ((∃ d, img.code rip = some (.load d o)) ∨ ∃ l r, img.code rip = some (.locked l o r)) →
    t.addr o < dest + 8 → dest < t.addr o + 8 →
    ∃ m, i < m ∧ m < j ∧ ¬ CrashBetween tr m j ∧ WrapHealed tr img i m dest (some k)) ∧
  (∀ i key dest j s k n args r ps a len, tr.op img i = some (.wrap key dest) →
    tr[j]? = some (s, SEv.call k n args r ps) → img.io.reads n args = some (a, len) →
    i < j → a < dest + 8 → dest < a + len →
    ∃ m, i < m ∧ m < j ∧ ¬ CrashBetween tr m j ∧ WrapHealed tr img i m dest (some k)) ∧
  (∀ i key dest j s party ad, tr.op img i = some (.wrap key dest) →
    tr[j]? = some (s, SEv.outsideRead party ad) → i < j →
    dest ≤ ad → ad < dest + 8 →
    ∃ m, i < m ∧ m < j ∧ ¬ CrashBetween tr m j ∧ WrapHealed tr img i m dest none) ∧
  ((∀ i key dest j s k n args r ps to base size w, tr.op img i = some (.wrap key dest) →
    tr[j]? = some (s, SEv.call k n args r ps) → img.io.grants n args = some (to, base, size, w) →
    i < j → base < dest + 8 → dest < base + size →
    ∃ m, i < m ∧ m < j ∧ ¬ CrashBetween tr m j ∧ WrapHealed tr img i m dest none) ∧
    /- A restore (row 27) rewinds the host history and the key bookkeeping with it: a key the
      snapshot had not used may be used again, so a run with a restore is never hygienic. A
      fork (clone) duplicates the bookkeeping onto a second branch, so a run with a fork is
      never hygienic either. -/
  (∀ (i : Nat) (s : SState), tr[i]? ≠ some (s, SEv.restore)) ∧
  (∀ (i : Nat) (s : SState), tr[i]? ≠ some (s, SEv.fork)))

/-- The instructions, system calls and flushes of thread `k` strictly between `i` and `j`. -/
def stepsOf (k i j : Nat) : Nat := ((List.range (j - (i + 1))).filter fun m => tr.thread (i + 1 + m) == some k).length

/-- Constant time on S: with a declared duration, every comparison takes exactly that many instructions of
    its thread from its beginning to its end, in one start. -/
def ConstTime : Prop :=
  ∀ n, img.decl.ctDuration = some n → ∀ i j k, tr.thread i = some k → tr.op img i = some .ctBegin → i < j →
    tr.thread j = some k → tr.op img j = some .ctEnd → ¬ CrashBetween tr i j →
    (∀ m, i < m → m < j → tr.thread m = some k → tr.op img m ≠ some .ctEnd) → stepsOf tr k i j = n

/-- Budgets on S: the instructions that threads of a domain with a budget take in one start are at most the
    budget. -/
def BudgetsMet : Prop :=
  ∀ d b, img.decl.budget d = some b → ∀ is : List Nat, is.Nodup →
    (∀ i j, i ∈ is → j ∈ is → ¬ CrashBetween tr i j) →
    (∀ i ∈ is, ∃ k, tr.thread i = some k ∧ DomainAt tr img k i d) → is.length ≤ b

/-- Hold limits on S: while a thread holds a lock it acquired at `i`, the instructions threads of its domain at
    `i` take before the lock is released, in the same start, are at most the lock's limit; and a holder does
    not change its domain before it releases the lock (as B's `HoldWithin`). -/
def HoldWithin : Prop :=
  (∀ i k l rank lim, tr.thread i = some k → tr.op img i = some (.acquire l rank) → img.decl.holdLimit l = some lim →
    ∀ ks : List Nat, ks.Nodup →
      (∀ m ∈ ks, i < m ∧ ¬ CrashBetween tr i (m + 1) ∧
        (∃ d k', DomainAt tr img k i d ∧ tr.thread m = some k' ∧ DomainAt tr img k' m d) ∧
        ∀ j, i < j → j < m → tr.thread j = some k → tr.op img j ≠ some (.release l)) →
      ks.length ≤ lim) ∧
  ∀ i k l rank lim j d, tr.thread i = some k → tr.op img i = some (.acquire l rank) →
    img.decl.holdLimit l = some lim → i < j → tr.thread j = some k → tr.op img j = some (.switchDomain d) →
    ¬ CrashBetween tr i j → (∀ t, i < t → t < j → tr.thread t = some k → tr.op img t ≠ some (.release l)) → False

/-- Crash consistency on S: wherever a crash comes, the durable memory it falls back to satisfies the declared
    recovery invariant (lines a completed flush or the cache by itself wrote back are durable), where the durable
    memory of the start is empty, as at a first start, or satisfies it (as A's and B's free starts). -/
def CrashConsistent : Prop :=
  ∀ (i : Nat) (s s₀ : SState) e₀, (tr[i]? = some (s, SEv.crash) ∨ tr[i]? = some (s, SEv.crashWarm)) →
    tr[0]? = some (s₀, e₀) → (s₀.durable = fun _ => 0) ∨ img.decl.recover s₀.durable = true →
    img.decl.recover s.durable = true

/-- A protocol walk from a state over questions: each follows a transition of the protocol. -/
def walks (ts : List (Nat × Nat × Nat)) : Nat → List Nat → Bool
  | _, [] => true
  | st, q :: rest =>
    match ts.find? fun t => t.1 == st && t.2.1 == q with
    | some t => walks ts t.2.2 rest
    | none => false

/-- The questions of the outputs on channel `ch` in the steps `[a, b)`, in order, whichever thread of the
    program makes them. -/
def sentKinds (ch a b : Nat) : List Nat :=
  (List.range (b - a)).filterMap fun m =>
    match tr[a + m]? with
    | some (_, SEv.call _ n args _ _) =>
      match img.io.output n args with
      | some (ch', q, _) => if ch' = ch then some q else none
      | none => none
    | _ => none

/-- A start begins at step `a`: the first step, or the step after a crash. -/
def StartsAt (a : Nat) : Prop := a = 0 ∨ ∃ (s : SState), tr[a - 1]? = some (s,
  SEv.crash) ∨ ∃ (s : SState), tr[a - 1]? = some (s, SEv.crashWarm)

/-- Protocols on S, as in A and B: in every start, the outputs on a channel with a declared protocol, of all
    threads together, walk it from its first state, and two outputs on such a channel with no crash between them
    are ordered by happens-before; inputs are the outside's choice. -/
def ProtocolsKept : Prop :=
  ∀ ch ts, img.decl.protocol ch = some ts →
    (∀ a b, StartsAt tr a → ¬ CrashBetween tr (a - 1) b → walks ts 0 (sentKinds tr img ch a b) = true) ∧
    ∀ i j k k' q q' v v', i < j → tr.output img i k ch q v → tr.output img j k' ch q' v' → ¬ CrashBetween tr i j →
      SHb tr img i j

/-- Reach on S: a context uses declared channels only (a random question goes to no party), and one with a declared
    reach outputs only on its channels, asks only its questions, gives nothing to an outside party or a device, and
    starts only contexts within its reach. -/
def ReachKept : Prop :=
  (∀ i k ch q v, tr.output img i k ch q v → (img.decl.channel ch).isSome = true) ∧
  (∀ i k q, (∃ l r, tr.input img i k q l r) ∨ tr.missed img i k q → img.decl.random q = [] →
    (img.decl.channel q).isSome = true) ∧
  ∀ i k c chs qs, tr.thread i = some k → tr.ctx img i k = some c → img.decl.reach c = some (chs, qs) →
    (∀ ch q v, tr.output img i k ch q v → ch ∈ chs) ∧
    (∀ q, (∃ l r, tr.input img i k q l r) ∨ tr.missed img i k q → q ∈ qs) ∧
    (∀ to base keep w, tr.op img i = some (.give to base keep w) → img.decl.outside to = false ∧
      img.decl.device to = false) ∧
    (∀ t c', tr.starts i t → tr.ctx img (i + 1) t = some c' → ∃ chs' qs', img.decl.reach c' = some (chs', qs') ∧
      (∀ ch ∈ chs', ch ∈ chs) ∧ ∀ q ∈ qs', q ∈ qs)

/-- The argument registers of a system call, in order. -/
def argRegs : List GReg := [.rdi, .rsi, .rdx, .r10, .r8, .r9]

/-- Releases on S: an output marked as a release is made by a thread of a context that may release on its
    channel, and its payload is the result of a release function (a keyed hash or a comparison in constant time), as
    A's `Ctl.rel` requires; and a context reveals at most as many comparisons between two crashes as the text allows. -/
def ReleasesDeclared : Prop :=
  (∀ c i j, (∀ k s, i ≤ k → k < j → tr[k]? ≠ some (s, .crash) ∧ tr[k]? ≠ some (s, .crashWarm)) →
    ((List.range tr.length).countP fun k => decide (i ≤ k ∧ k < j) && (tr.reveals img k).any (·.1 == c)) ≤
      img.decl.reveal c) ∧
  (∀ i k ch q v, tr.output img i k ch q v → tr.op img i = some .released →
    ∃ c, tr.ctx img i k = some c ∧ img.decl.release c ch = true) ∧
  ∀ (i : Nat) (s : SState) k n args r ps, tr[i]? = some (s, SEv.call k n args r ps) → tr.op img i = some .released →
    ∀ j g, img.io.payloadArg n = some j → argRegs[j]? = some g → (tr.taint img i).rel k g = true

/-- Stored data stays within the label of its region on S, as A's and B's `StoresWithinLabel`: a write stores
    data whose label flows into the label of every live region it writes into, and so do the stores the
    operating system makes answering a call (of the label of the answer). -/
def StoresWithinLabel : Prop :=
  (∀ i a, tr.access img i = some a → a.writes = true → ∀ c base size label, Allocates tr img c base size label →
    base ≤ a.addr → a.addr + 8 ≤ base + size → LiveAt tr img c i → LFlows (tr.writeLabel img i) label) ∧
  ∀ i (s : SState) k n args r ps p, tr[i]? = some (s, SEv.call k n args r ps) → p ∈ ps →
    ∀ c base size label, Allocates tr img c base size label → base < p.addr + p.bytes.length → p.addr < base + size →
      LiveAt tr img c i → LFlows (((tr.taint img (i + 1)).buf k).getLastD 0) label

/-- Domain changes on S are declared, as A's and B's `SwitchesDeclared`: a thread enters a domain only where the
    text lets its current domain go; a started thread starts in the domain the text declares for its context. -/
def SwitchesDeclared : Prop :=
  ∀ i k d, tr.thread i = some k → tr.op img i = some (.switchDomain d) → ∀ d0, DomainAt tr img k i d0 →
    img.decl.switches d0 d = true

/-- Every context is started once per start, and the context of the first thread is never started by a
    system call. An input call is its own ask and answer, consumed once (`SStep.call`, `Prob.OnceS`), so a
    second input is a new ask after a consumed answer, as A's `AskOnceRun` and B's `AskOnce` count per
    context and question since the last crash; provenance/currency are `AskProvenance` and `Current`. -/
def OncePerStart : Prop :=
  (∀ i j t t' c, i < j → tr.starts i t → tr.starts j t' → tr.ctx img (i + 1) t = some c →
    tr.ctx img (j + 1) t' = some c → CrashBetween tr i j) ∧
  ∀ i t, tr.starts i t → tr.ctx img (i + 1) t ≠ img.decl.ctxOf (0, 0)

/-- The registers an operation of the language acts on: every register operand its marks read, as A's
    instructions name in their flow (an allocation's base and size, a wrap's key and destination, a
    cryptographic operation's key and nonce). -/
def SOp.effectRegs : SOp → List GReg
  | .alloc b s .. => [b, s]
  | .finishRegion b _ => [b]
  | .give t b _ _ => [t, b]
  | .clause h => [h]
  | .use _ v => [v]
  | .crypto k n _ => k :: n.toList
  | .wrap k d => [k, d]
  | .protect b | .revoke b | .finishPrivate b | .join b => [b]
  | _ => []

/-- Current answers on S, as on A and B: an answer stored to memory and loaded back is followed through memory
    (`Taint.memAns`, buffered stores included). Every input that an effect of a thread depends on, through registers,
    flags, control or memory, is the last input to its question of the thread that received it, before the effect,
    whichever thread acts on it (as `takenBy` on A and `TakenByB` on B): a system call by its number and arguments, a
    write by its value and address, a load by the answers of the bytes it reads, an operation of the language by its
    register, a lock or a change of domain by its control; an operation of the language by every register it reads.
    A draw and an item (`declare items`) need not be the last. -/
def AnswersCurrent : Prop :=
  ∀ i k, tr.thread i = some k →
    ∀ q j, (q, j) ∈ (match tr[i]? with
      | some (s, SEv.call k n args r ps) =>
        (tr.taint img i).argsAns k ++
          (match (s.threads k).bind (fun t => img.ann t.rip) with
           | some o => o.effectRegs.flatMap ((tr.taint img i).ans k)
           | none => []) ++
          (match s.threads k, img.io.reads n args with
           | some t, some (a, len) => (tr.taint img i).rangeAns t k a len
           | _, _ => [])
      | some (_, SEv.exec _ rip) =>
        (match img.code rip with
          | some (.store o r) => (tr.taint img i).ans k r ++ (tr.taint img i).ans k o.base ++ (tr.taint img i).pcAns k
          | some (.load _ o) => (tr.taint img i).ans k o.base ++ (tr.taint img i).pcAns k ++
            (match (tr[i]?).bind (fun p => p.1.threads k) with
             | some t => (tr.taint img i).wordAns t k (t.addr o)
             | none => [])
          | some (.locked l o r) => (l.srcs r).flatMap ((tr.taint img i).ans k) ++ (tr.taint img i).ans k o.base ++
            (tr.taint img i).pcAns k ++
            (match (tr[i]?).bind (fun p => p.1.threads k) with
             | some t => (tr.taint img i).wordAns t k (t.addr o)
             | none => [])
          | some (.mac _ kk a) => (tr.taint img i).ans k a ++ (tr.taint img i).ans k kk ++ (tr.taint img i).pcAns k
          | _ => []) ++
        (match img.ann rip with
          | some o => o.effectRegs.flatMap ((tr.taint img i).ans k) ++
            (if o.effectRegs = [] then
              (match o with
               | .acquire .. | .release _ | .switchDomain _ => (tr.taint img i).pcAns k
               | _ => [])
             else (tr.taint img i).pcAns k)
          | none => [])
      | some (s, SEv.flush k _) =>
        (match (s.threads k).bind (fun t => img.code t.rip) with
         | some (.clflush o) => (tr.taint img i).ans k o.base ++ (tr.taint img i).pcAns k
         | _ => [])
      | some (s, SEv.trap k) =>
        (match (s.threads k).bind (fun t => img.code t.rip) with
         | some (.div r) => (tr.taint img i).ans k r ++ (tr.taint img i).ans k .rax ++
           (tr.taint img i).ans k .rdx ++ (tr.taint img i).pcAns k
         | _ => [])
      | _ => []) → (∃ k', tr.thread j = some k' ∧ (tr.taint img i).taken k' q = some j) ∨
        img.decl.items q = true ∨ img.decl.random q ≠ []

/-- Between the steps `i` and `j` a region with the word at `a` was allocated, and the word is not durable: its memory
    began anew, zero for every thread (`MemSafe`). Durable memory never does, and a crash alone renews nothing: what is
    lost at it is allocated again before its next access. -/
def Renewed (i j a : Nat) : Prop :=
  (∀ x, a ≤ x → x < a + 8 → ¬ Taint.inDurable img x) ∧ ∃ m b n l, (i < m ∧ m < j ∨ j < m ∧ m < i) ∧
    Allocates tr img m b n l ∧ b ≤ a ∧ a + 8 ≤ b + n

/-- Accesses others can see are marked: a plain load or store of a word that another thread or a party outside the
image accesses in the same life of its memory (`Renewed`), before or after, that lies in a window open to a party
(which reads it), in a region another thread allocated or ends (unless a stop stands the accessing thread still
before), in a line another thread flushes or in a revoked region it wipes (`Wipes`), carries the mark `shared` (or is
atomic), so S's ideal run shows it, as A shows an access to a cell that was given or shared; a thread that polls a
window reaches the end of a unit at each poll. -/
def SharedMarked : Prop :=
  ∀ (i : Nat) (acc : SAccess) (s : SState) (k rip : Nat), tr.access img i = some acc →
    tr[i]? = some (s, SEv.exec k rip) → acc.locked = false →
    ((∃ (j : Nat) (y : STouch), y ∈ tr.touches img j ∧ (y.outside = true ∨ y.who ≠ acc.thread) ∧
        acc.addr < y.addr + y.len ∧ y.addr < acc.addr + 8 ∧ ¬ Renewed tr img i j acc.addr) ∨
      (∃ party a, acc.addr ≤ a ∧ a < acc.addr + 8 ∧ WindowOpen tr img hw party a i false) ∨
      (∃ c base size label k', Allocates tr img c base size label ∧ LiveAt tr img c i ∧ base ≤ acc.addr ∧
        acc.addr + 8 ≤ base + size ∧ k' ≠ acc.thread ∧ (tr.thread c = some k' ∨ ∃ f, i < f ∧
          tr.thread f = some k' ∧ EndsRegion tr img f base ∧ (∀ m s l, c < m → m < f → ¬ Allocates tr img m base s l) ∧
          ∀ m s' kk, i < m → m < f → tr[m]? ≠ some (s', SEv.stopNow acc.thread kk))) ∨
      (∃ (j : Nat) (s' : SState) (k' a : Nat), tr[j]? = some (s', SEv.flush k' a) ∧ k' ≠ acc.thread ∧
        a / 64 * 64 < acc.addr + 8 ∧ acc.addr < a / 64 * 64 + 64) ∨ Wipes tr img i acc) →
    img.ann rip = some .shared ∨ isAtomicMark (img.ann rip) = true

/-- The further guarantees of a run of a compiled program on S. -/
structure Guarantees2 : Prop where
  current : Current tr img
  cryptoHygiene : CryptoHygiene tr img
  constTime : ConstTime tr img
  budgetsMet : BudgetsMet tr img
  holdWithin : HoldWithin tr img
  crashConsistent : CrashConsistent tr img
  protocolsKept : ProtocolsKept tr img
  reachKept : ReachKept tr img
  releasesDeclared : ReleasesDeclared tr img
  oncePerStart : OncePerStart tr img
  switchesDeclared : SwitchesDeclared tr img
  storesWithinLabel : StoresWithinLabel tr img
  answersCurrent : AnswersCurrent tr img
  sharedMarked : SharedMarked tr img hw

end

end Gabbro.Core.S
