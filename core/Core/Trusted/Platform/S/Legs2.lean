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
variable (tr : STrace) (img : SImage)

/-- The step at `i` is an instruction, a system call or a flush of a thread: it takes time of that thread. -/
def Timed (i : Nat) : Prop := (tr.thread i).isSome

/-- Answers acted on are current: a thread acts only on the value of the newest answer to the question it
    received in the same start. -/
def Current : Prop :=
  ∀ i k q v, tr.thread i = some k → tr.op img i = some (.use q v) →
    ∃ j l, j < i ∧ tr.input img j k q l v ∧ ¬ CrashBetween tr j i ∧
      ∀ j' l' v', j < j' → j' < i → ¬ tr.input img j' k q l' v'

/-- The allocation at `c` created a region of kind `kind` covering the address `a`, live at `i`. -/
def LiveKindAt (c i kind a : Nat) : Prop :=
  ∃ base size label purpose, tr.op img c = some (.alloc base size label kind purpose) ∧ base ≤ a ∧
    a < base + size ∧ LiveAt tr img c i

/-- The cryptographic operation at `i` uses the nonce value `v`: the word at its nonce address as its thread
    reads it, whether the operation is an instruction or a system call. -/
def NonceAt (i v : Nat) : Prop :=
  ∃ s k t key nonce p, (tr[i]?).map Prod.fst = some s ∧ tr.thread i = some k ∧ s.threads k = some t ∧
    tr.op img i = some (.crypto key nonce p) ∧ read64 (t.view s.mem) nonce = v

/-- The key region the cryptographic operation at `i` uses was created by the allocation at `c`. -/
def KeyOf (i c : Nat) : Prop :=
  ∃ key nonce p, tr.op img i = some (.crypto key nonce p) ∧ LiveKindAt tr img c i 1 key

/-- Cryptographic hygiene on S (kind `1` is a key region, kind `2` a nonce region): no access reaches a live
    key region; a cryptographic operation uses a live key region of its own purpose and a nonce from a live
    nonce region, whose value no other operation with the same key region uses; a wrap takes a live key
    region and writes into a live region. -/
def CryptoHygiene : Prop :=
  (∀ i a c, tr.access img i = some a → ¬ LiveKindAt tr img c i 1 a.addr) ∧
  (∀ i key nonce p, tr.op img i = some (.crypto key nonce p) →
    (∃ c size label, tr.op img c = some (.alloc key size label 1 p) ∧ LiveAt tr img c i) ∧
    (∃ c, LiveKindAt tr img c i 2 nonce) ∧
    ∀ j c v, j ≠ i → KeyOf tr img i c → KeyOf tr img j c → NonceAt tr img i v → ¬ NonceAt tr img j v) ∧
  (∀ i key dest, tr.op img i = some (.wrap key dest) →
    (∃ c size label p, tr.op img c = some (.alloc key size label 1 p) ∧ LiveAt tr img c i) ∧
    ∃ c kind, LiveKindAt tr img c i kind dest)

/-- The instructions, system calls and flushes of thread `k` strictly between `i` and `j`. -/
def stepsOf (k i j : Nat) : Nat := ((List.range (j - (i + 1))).filter fun m => tr.thread (i + 1 + m) == some k).length

/-- Constant time on S: with a declared duration, every comparison takes exactly that many instructions of
    its thread from its beginning to its end. -/
def ConstTime : Prop :=
  ∀ n, img.decl.ctDuration = some n → ∀ i j k, tr.thread i = some k → tr.op img i = some .ctBegin → i < j →
    tr.thread j = some k → tr.op img j = some .ctEnd →
    (∀ m, i < m → m < j → tr.thread m = some k → tr.op img m ≠ some .ctEnd) → stepsOf tr k i j = n

/-- Budgets on S: the instructions that threads of a domain with a budget take in one start are at most the
    budget. -/
def BudgetsMet : Prop :=
  ∀ d b, img.decl.budget d = some b → ∀ is : List Nat, is.Nodup →
    (∀ i j, i ∈ is → j ∈ is → ¬ CrashBetween tr i j) →
    (∀ i ∈ is, ∃ k, tr.thread i = some k ∧ DomainAt tr img k i d) → is.length ≤ b

/-- Hold limits on S: while a thread holds a lock it acquired at `i`, the instructions threads of its domain at
    `i` take before the lock is released, in the same start, are at most the lock's limit. -/
def HoldWithin : Prop :=
  ∀ i k l rank lim, tr.thread i = some k → tr.op img i = some (.acquire l rank) → img.decl.holdLimit l = some lim →
    ∀ ks : List Nat, ks.Nodup →
      (∀ m ∈ ks, i < m ∧ ¬ CrashBetween tr i (m + 1) ∧
        (∃ d k', DomainAt tr img k i d ∧ tr.thread m = some k' ∧ DomainAt tr img k' m d) ∧
        ∀ j, i < j → j < m → tr.thread j = some k → tr.op img j ≠ some (.release l)) →
      ks.length ≤ lim

/-- Crash consistency on S: wherever a crash comes before any fault, the durable memory it falls back to
    satisfies the declared recovery invariant (lines the cache wrote back by itself are durable). -/
def CrashConsistent : Prop :=
  ∀ (i : Nat) (s : SState), tr[i]? = some (s, SEv.crash) →
    (∀ m (sm : SState) a v, m < i → tr[m]? ≠ some (sm, SEv.fault a v)) → img.decl.recover s.durable = true

/-- A protocol walk from a state over questions: each follows a transition of the protocol. -/
def walks (ts : List (Nat × Nat × Nat)) : Nat → List Nat → Bool
  | _, [] => true
  | st, q :: rest =>
    match ts.find? fun t => t.1 == st && t.2.1 == q with
    | some t => walks ts t.2.2 rest
    | none => false

/-- The questions of the outputs of context `c` on channel `ch` in the steps `[a, b)`, in order. -/
def sentKinds (c ch a b : Nat) : List Nat :=
  (List.range (b - a)).filterMap fun m =>
    match tr[a + m]? with
    | some (s, SEv.call k n args _ _) =>
      if (s.threads k).bind (fun t => img.decl.ctxOf t.entry) = some c then
        match img.io.output n args with
        | some (ch', q, _) => if ch' = ch then some q else none
        | none => none
      else none
    | _ => none

/-- A start begins at step `a`: the first step, or the step after a crash. -/
def StartsAt (a : Nat) : Prop := a = 0 ∨ ∃ (s : SState), tr[a - 1]? = some (s, SEv.crash)

/-- Protocols on S: in every start, the outputs of each context on a channel with a declared protocol walk it
    from its first state. -/
def ProtocolsKept : Prop :=
  ∀ c ch ts a b, img.decl.protocol ch = some ts → StartsAt tr a → ¬ CrashBetween tr (a - 1) b →
    walks ts 0 (sentKinds tr img c ch a b) = true

/-- Reach on S: a context with a declared reach outputs only on its channels, asks only its questions, gives
    nothing to an outside party, and starts only contexts within its reach. -/
def ReachKept : Prop :=
  ∀ i k c chs qs, tr.thread i = some k → tr.ctx img i k = some c → img.decl.reach c = some (chs, qs) →
    (∀ ch q v, tr.output img i k ch q v → ch ∈ chs) ∧
    (∀ q l r, tr.input img i k q l r → q ∈ qs) ∧
    (∀ to base keep, tr.op img i = some (.give to base keep) → img.decl.outside to = false) ∧
    (∀ t c', tr.starts i t → tr.ctx img (i + 1) t = some c' → ∃ chs' qs', img.decl.reach c' = some (chs', qs') ∧
      (∀ ch ∈ chs', ch ∈ chs) ∧ ∀ q ∈ qs', q ∈ qs)

/-- Releases on S: an output marked as a release goes on a channel on which its context may release. -/
def ReleasesDeclared : Prop :=
  ∀ i k c ch q v, tr.output img i k ch q v → tr.op img i = some .released → tr.ctx img i k = some c →
    img.decl.release c ch = true

/-- Every question is asked once per start, every context started once per start, and the context of the
    first thread never started by a system call. -/
def OncePerStart : Prop :=
  (∀ i j k k' q l l' r r', i < j → tr.input img i k q l r → tr.input img j k' q l' r' → CrashBetween tr i j) ∧
  (∀ i j t t' c, i < j → tr.starts i t → tr.starts j t' → tr.ctx img (i + 1) t = some c →
    tr.ctx img (j + 1) t' = some c → CrashBetween tr i j) ∧
  ∀ i t, tr.starts i t → tr.ctx img (i + 1) t ≠ img.decl.ctxOf 0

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

end

end Gabbro.Core.S
