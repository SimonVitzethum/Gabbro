module

public import Core.Trusted.Platform.S.Legs

/-
  The further guarantees of a run on S, again on S's trace alone: answers acted on are the newest, the
  cryptographic hygiene of key and nonce regions, constant-duration comparisons, budgets and hold limits
  counted in instructions, crash consistency of durable memory, protocols, reach and declared releases, and
  every question asked and every thread started once per start. Time on S is the number of steps a thread
  takes; a crash restarts the program.
-/

@[expose] public section

namespace Gabbro.Core.S

section
variable (tr : STrace) (img : SImage)

/-- A crash lies strictly between the steps `a` and `b`. -/
def CrashBetween (a b : Nat) : Prop := ∃ k s, a < k ∧ k < b ∧ tr[k]? = some (s, .crash)

/-- The step at `i` is an instruction, a system call or a flush of a thread: it takes time of that thread. -/
def Timed (i : Nat) : Prop :=
  ∃ s, (∃ k r, tr[i]? = some (s, .exec k r)) ∨ (∃ k n a r ps, tr[i]? = some (s, .call k n a r ps)) ∨
    ∃ k a, tr[i]? = some (s, .flush k a)

/-- Answers acted on are current: a thread acts on an answer only when it is the newest answer to its
    question the thread received, with no crash since. -/
def Current : Prop :=
  ∀ i k q v, tr.thread i = some k → tr.op img i = some (.use q v) →
    ∃ j l, j < i ∧ tr.thread j = some k ∧ tr.op img j = some (.recv q l v) ∧ ¬ CrashBetween tr j i ∧
      ∀ j' l' v', j < j' → j' < i → tr.thread j' = some k → tr.op img j' ≠ some (.recv q l' v')

/-- The region the allocation at `c` created is live at `i`, of kind `kind`, covers the address `a`. -/
def LiveKindAt (c i kind a : Nat) : Prop :=
  ∃ base size label purpose, tr.op img c = some (.alloc base size label kind purpose) ∧ base ≤ a ∧
    a < base + size ∧ LiveAt tr img c i

/-- The nonce a cryptographic operation at `i` uses: the word at its nonce address as its thread reads it. -/
def NonceAt (i v : Nat) : Prop :=
  ∃ s k t key nonce p, tr[i]? = some (s, .exec k t.rip) ∧ s.threads k = some t ∧
    tr.op img i = some (.crypto key nonce p) ∧ read64 (t.view s.mem) nonce = v

/-- Cryptographic hygiene on S (kind `1` is a key region, kind `2` a nonce region): no access reaches a live
    key region; a cryptographic operation uses a live key region of its own purpose and a nonce from a live
    nonce region, whose value no other operation with a key at the same base uses; a wrap takes a live key
    region and writes into a live region. -/
def CryptoHygiene : Prop :=
  (∀ i a c, tr.access img i = some a → ¬ LiveKindAt tr img c i 1 a.addr) ∧
  (∀ i key nonce p, tr.op img i = some (.crypto key nonce p) →
    (∃ c size label, tr.op img c = some (.alloc key size label 1 p) ∧ LiveAt tr img c i) ∧
    (∃ c, LiveKindAt tr img c i 2 nonce) ∧
    ∀ j key' nonce' p' v, j ≠ i → tr.op img j = some (.crypto key' nonce' p') → key' = key →
      NonceAt tr img i v → ¬ NonceAt tr img j v) ∧
  (∀ i key dest, tr.op img i = some (.wrap key dest) →
    (∃ c size label p, tr.op img c = some (.alloc key size label 1 p) ∧ LiveAt tr img c i) ∧
    ∃ c kind, LiveKindAt tr img c i kind dest)

/-- The steps of thread `k` strictly between `i` and `j`. -/
def stepsOf (k i j : Nat) : Nat := ((List.range (j - (i + 1))).filter fun m => tr.thread (i + 1 + m) == some k).length

/-- Constant time on S: with a declared duration, every comparison takes exactly that many steps of its
    thread from its beginning to its end. -/
def ConstTime : Prop :=
  ∀ n, img.decl.ctDuration = some n → ∀ i j k, tr.thread i = some k → tr.op img i = some .ctBegin → i < j →
    tr.thread j = some k → tr.op img j = some .ctEnd →
    (∀ m, i < m → m < j → tr.thread m = some k → tr.op img m ≠ some .ctEnd) → stepsOf tr k i j = n

/-- Budgets on S: the steps that threads of a domain with a budget take, with no crash between them, are at
    most the budget. -/
def BudgetsMet : Prop :=
  ∀ d b, img.decl.budget d = some b → ∀ is : List Nat, is.Nodup →
    (∀ i j, i ∈ is → j ∈ is → ¬ CrashBetween tr i j) →
    (∀ i ∈ is, Timed tr i ∧ ∃ k, tr.thread i = some k ∧ DomainAt tr img k i d) → is.length ≤ b

/-- Hold limits on S: while a thread holds a lock it acquired at `i`, the steps threads of its domain at `i`
    take before the lock is released, with no crash, are at most the lock's limit. -/
def HoldWithin : Prop :=
  ∀ i k l rank lim, tr.thread i = some k → tr.op img i = some (.acquire l rank) → img.decl.holdLimit l = some lim →
    ∀ ks : List Nat, ks.Nodup →
      (∀ m ∈ ks, i < m ∧ Timed tr m ∧ ¬ CrashBetween tr i (m + 1) ∧
        (∃ d k', DomainAt tr img k i d ∧ tr.thread m = some k' ∧ DomainAt tr img k' m d) ∧
        ∀ j, i < j → j < m → tr.thread j = some k → tr.op img j ≠ some (.release l)) →
      ks.length ≤ lim

/-- Crash consistency on S: every contents a crash may fall back to (each byte its durable value or the value
    memory held) satisfies the declared recovery invariant. -/
def CrashConsistent : Prop :=
  ∀ (i : Nat) (s : SState), tr[i]? = some (s, SEv.crash) → ∀ img' : Bytes, (∀ a, img' a = s.durable a ∨ img' a = s.mem a) →
    img.decl.recover img' = true

/-- A protocol walk from a state over message kinds: each kind follows a transition of the protocol. -/
def walks (ts : List (Nat × Nat × Nat)) : Nat → List Nat → Bool
  | _, [] => true
  | st, q :: rest =>
    match ts.find? fun t => t.1 == st && t.2.1 == q with
    | some t => walks ts t.2.2 rest
    | none => false

/-- The kinds of the messages thread `k` sends on channel `ch`, in order. -/
def sentKinds (k ch : Nat) : List Nat :=
  (List.range tr.length).filterMap fun i =>
    if tr.thread i = some k then
      match tr.op img i with
      | some (.send ch' _ q _ _) => if ch' = ch then some q else none
      | _ => none
    else none

/-- Protocols on S: the messages each thread sends on a channel with a declared protocol walk it. -/
def ProtocolsKept : Prop :=
  ∀ k ch ts, img.decl.protocol ch = some ts → walks ts 0 (sentKinds tr img k ch) = true

/-- The step at `i` is a system call that starts thread `t`. -/
def Starts (i t : Nat) : Prop :=
  ∃ s k n args r ps, tr[i]? = some (s, .call k n args r ps) ∧ (s.threads t).isNone ∧
    ((tr[i + 1]?).bind fun p => p.1.threads t).isSome

/-- Reach on S: a thread with a declared reach sends only on its channels, asks only its questions, gives
    nothing to an outside party, and starts only threads within its reach. -/
def ReachKept : Prop :=
  ∀ i k chs qs, tr.thread i = some k → img.decl.reach k = some (chs, qs) →
    (∀ ch l q r v, tr.op img i = some (.send ch l q r v) → ch ∈ chs) ∧
    (∀ q, tr.op img i = some (.ask q) → q ∈ qs) ∧
    (∀ to base keep, tr.op img i = some (.give to base keep) → img.decl.outside to = false) ∧
    (∀ t, Starts tr i t → ∃ chs' qs', img.decl.reach t = some (chs', qs') ∧ (∀ ch ∈ chs', ch ∈ chs) ∧
      ∀ q ∈ qs', q ∈ qs)

/-- Releases on S: a send marked as a release goes on a channel on which its thread may release. -/
def ReleasesDeclared : Prop :=
  ∀ i k ch l q v, tr.thread i = some k → tr.op img i = some (.send ch l q true v) → img.decl.release k ch = true

/-- Every question is asked once per start, and every thread started once per start. -/
def OncePerStart : Prop :=
  (∀ i j q, i < j → tr.op img i = some (.ask q) → tr.op img j = some (.ask q) → CrashBetween tr i j) ∧
  (∀ i j t, i < j → Starts tr i t → Starts tr j t → CrashBetween tr i j) ∧ ∀ i, ¬ Starts tr i 0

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
