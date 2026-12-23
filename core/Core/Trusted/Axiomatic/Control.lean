module

public import Core.Trusted.Axiomatic.Memory

/-
  The control guarantees of machine B: lock discipline, answer provenance, constant
  time, crash consistency and order obligations. Each is a statement over the
  event graph; none refers to a state.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref
/-- The context `c` holds the lock `l` at event `i`: it acquired it before `i` in program order and has not
    released it since, and no crash freed it since. -/
def Execution.HoldsLock (x : Execution) (c l i : Nat) : Prop :=
  ∃ s rank, x.po s i ∧ x.event s = some (.lockAcquire c l rank) ∧ ¬ x.CrashBetween s i ∧
    ∀ t, x.po s t → x.po t i → x.event t ≠ some (.lockRelease c l)
/-- Lock discipline: a lock is acquired at a rank above every rank the context already holds, a lock the
    context already holds is not acquired again, and a lock is released only by a context that holds it; that
    every acquisition carries the one rank of its lock is `LockRanked`. -/
def LockDiscipline (x : Execution) : Prop :=
  (∀ i c l rank, x.event i = some (.lockAcquire c l rank) →
    ¬ x.HoldsLock c l i ∧
    ∀ s l' r', x.po s i → x.event s = some (.lockAcquire c l' r') → x.HoldsLock c l' i → r' < rank) ∧
  (∀ i c l, x.event i = some (.lockRelease c l) → x.HoldsLock c l i)
/-- Ticket order for locks (machine A's `lockDisciplineAt` ticket clause): the waits for one lock are
    ordered, a lock goes to its waiters in the order they came, a context acquires a lock only after waiting
    for it since its last acquisition and the last crash, and waits for a lock once per acquisition
    (`Runtime`'s four lock clauses). -/
def LockFifo (x : Execution) : Prop :=
  (∀ i j c c' l, x.event i = some (.lockWait c l) → x.event j = some (.lockWait c' l) → i ≠ j →
    Hb x i j ∨ Hb x j i) ∧
  (∀ w₁ w₂ a₂ c₁ c₂ l r₂, x.event w₁ = some (.lockWait c₁ l) → x.event w₂ = some (.lockWait c₂ l) →
    c₁ ≠ c₂ → Hb x w₁ w₂ → x.event a₂ = some (.lockAcquire c₂ l r₂) → Hb x w₂ a₂ → ¬ x.CrashBetween w₁ a₂ →
    ∃ a₁ r₁, x.event a₁ = some (.lockAcquire c₁ l r₁) ∧ Hb x w₁ a₁ ∧ Hb x a₁ a₂) ∧
  (∀ a c l r, x.event a = some (.lockAcquire c l r) →
    ∃ w, x.event w = some (.lockWait c l) ∧ Hb x w a ∧ ¬ x.CrashBetween w a ∧
      ∀ k r', x.event k = some (.lockAcquire c l r') → Hb x w k → ¬ Hb x k a) ∧
  ∀ w₁ w₂ c l, x.event w₁ = some (.lockWait c l) → x.event w₂ = some (.lockWait c l) → Hb x w₁ w₂ →
    x.CrashBetween w₁ w₂ ∨ ∃ a r, x.event a = some (.lockAcquire c l r) ∧ Hb x w₁ a ∧ Hb x a w₂

/-- Every acquisition of a lock carries the one rank of the lock, in every start. -/
def LockRanked (x : Execution) : Prop :=
  ∀ i j c c' l r r', x.event i = some (.lockAcquire c l r) → x.event j = some (.lockAcquire c' l r') → r = r'
/-- Mutual exclusion: of two acquisitions of one lock, the first is released before the second in
    happens-before, or a crash, which frees every lock, lies between them. -/
def LockExclusive (x : Execution) : Prop :=
  ∀ i j c c' l r r', x.event i = some (.lockAcquire c l r) → x.event j = some (.lockAcquire c' l r') → i ≠ j →
    (∃ t, x.event t = some (.lockRelease c l) ∧ Hb x i t ∧ Hb x t j) ∨
    (∃ t, x.event t = some (.lockRelease c' l) ∧ Hb x j t ∧ Hb x t i) ∨
    x.CrashBetween i j ∨ x.CrashBetween j i
/-- The answer an event cites as its authority, if any. -/
def Ev.cites : Ev → Option Nat
  | .access _ _ a _ => a
  | .send _ _ _ _ a => a
  | .grant _ _ _ a _ => a
  | .crypto _ _ _ _ a _ _ => a
  | _ => none
/-- Answer provenance: the outside may send any message at any time, so an event takes as its authority only
    an answer its own context received, before the event, to a question that context asked before the answer
    arrived, all in one start: no crash between the asking and the answer, nor between the answer and the event
    (as A's `prompted`, which a crash clears). -/
def AskProvenance (x : Execution) : Prop :=
  ∀ i e a c m, x.event i = some e → e.cites = some a → x.event a = some (.recv c m) →
    e.ctx = c ∧ Hb x a i ∧ ∃ q, x.event q = some (.ask c m.qid) ∧ Hb x q a ∧ ¬ x.CrashBetween q a ∧
      ¬ x.CrashBetween a i
/-- Domain changes are declared, as A's `SwitchesDeclared`: a context switches to a domain only where its
    current domain may go, and spawns a context only into the domain the text declares for it. -/
def Execution.SwitchesDeclared (x : Execution) (sw : Nat → Nat → Bool) : Prop :=
  (∀ i c d shp, x.event i = some (.switchDomain c d shp) → ∀ d0, x.DomainAt c i d0 → sw d0 d = true) ∧
  ∀ i c c' d, x.event i = some (.spawn c c' d) → d = x.domain0 c'

/-- A crash among the first `j` events comes after event `k`: `k` is not of the start that runs at `j`. -/
def Execution.CutBefore (x : Execution) (k j : Nat) : Prop :=
  ∃ i, i < j ∧ (x.event i = some .crash ∨ x.event i = some .crashWarm) ∧ Hb x k i
open Classical in
/-- The asks of context `c` to question `q` among the first `j` events, in the start that runs at `j`. -/
noncomputable def Execution.askCount (x : Execution) (j c q : Nat) : Nat :=
  ((List.range j).countP fun k => match x.event k with
    | some (.ask c' q') => (c' == c && q' == q) && !(decide (x.CutBefore k j))
    | _ => false)

open Classical in
/-- The answers to question `q` that context `c` received among the first `j` events, in the start that runs at `j`. -/
noncomputable def Execution.recvCount (x : Execution) (j c q : Nat) : Nat :=
  ((List.range j).countP fun k => match x.event k with
    | some (.recv c' m) => (c' == c && m.qid == q) && !(decide (x.CutBefore k j))
    | _ => false)
/-- Context `c` has an open question `q` at `j`: in this start more of its events before `j` ask `q` than receive an
    answer to `q`. -/
def Execution.OpenAsk (x : Execution) (j c q : Nat) : Prop := x.recvCount j c q < x.askCount j c q
/-- A question is asked only when no question of the same context to the same question is still
    unanswered in this start: at every ask, the asks of the context to the question before it with no
    crash between them are no more than the answers to the question it received before it with no
    crash between them, as A's `AskProvenance` counts asks against received answers per context and
    question since the last crash. -/
def AskOnce (x : Execution) : Prop :=
  ∀ j c q, x.event j = some (.ask c q) → x.askCount j c q ≤ x.recvCount j c q
/-- Spawns are confined: every context is spawned once per start and context `0` never (two spawns of one
    context have a crash between them), and a context forces out only a context it spawned in the same start
    that runs no declared device (`device`); a device is forced out only by its bus side, when it is compromised (A's
    confinement of spawns and forced exits). -/
def SpawnsConfined (x : Execution) (device : Ctx → Bool) : Prop :=
  (∀ i c d, x.event i ≠ some (.spawn c 0 d)) ∧
    (∀ i j c₁ c₂ c' d₁ d₂, x.event i = some (.spawn c₁ c' d₁) → x.event j = some (.spawn c₂ c' d₂) → i ≠ j →
      x.CrashBetween i j ∨ x.CrashBetween j i) ∧
    ∀ j c c' hs shp, x.event j = some (.preempt c c' hs shp) →
      device c' = true ∧ c = busSide c' ∨ device c' = false ∧ ∃ s d, x.event s = some (.spawn c c' d) ∧
      s < j ∧ ∀ k, s < k → k < j → x.event k ≠ some .crash ∧ x.event k ≠ some .crashWarm
/-- Constant time: when a fixed duration `d` is declared, every comparison carries it. It carries the selected
    row `compare` into the execution; timing secrecy is the timed noninterference of the goal. -/
def ConstTime (x : Execution) (d : Option Nat) : Prop :=
  ∀ i c a b dur fa fb told n, x.event i = some (.ctEq c a b dur fa fb told) → d = some n → dur = n
/-- `v` is torn from the values satisfying `vals`: every byte of `v` is the byte at that position
of some value satisfying `vals` — the closure of repeated tears within a word, as in A. -/
def Execution.TornOf (vals : Nat → Prop) (v : Nat) : Prop :=
  ∀ i, ∃ a, vals a ∧ (v / 256 ^ i) % 256 = (a / 256 ^ i) % 256
/-- `img` may be the durable contents at the crash `k`: every word holds the value of an update before `k` that may be
    durable at `k` and that no later certainly durable update replaced, or the seed word when none is certainly
    durable. Without word atomicity (`atomic = false`) a word may be torn byte-wise between the seed and values of
    updates that may persist, except across a certainly durable word-setting update (`SetsWord`:
    a zeroing, fresh creation, partial reset, fault or undeclared write), exactly as in A
    (`DurableImageStep`), so A and B admit the same torn images. -/
def Execution.DurableImage (x : Execution) (k : Nat) (img : Nat → Nat) (atomic : Bool) : Prop :=
  match atomic with
  | true => ∀ l, (∃ u, x.Updates u l ∧ x.UpdateValue u l (img l) ∧ Hb x u k ∧ x.MayPersist u l k ∧
            ∀ u', x.Updates u' l → Hb x u u' → Hb x u' k → x.MustPersist u' l k → False) ∨
         (img l = x.seedVal l ∧ ∀ u, x.Updates u l → Hb x u k → x.MustPersist u l k → False)
  | false => ∀ l, (∃ u, x.Updates u l ∧ Hb x u k ∧ x.MayPersist u l k ∧
            Execution.TornOf (fun a => (a = x.seedVal l ∨
              ∃ u', x.Updates u' l ∧ Hb x u' k ∧ x.MayPersist u' l k ∧ x.UpdateValue u' l a) ∧
              ∀ us vs, x.SetsWord us l → x.MustPersist us l k → x.UpdateValue us l vs → a = vs ∨
                ∃ u', x.Updates u' l ∧ Hb x u' k ∧ x.MayPersist u' l k ∧ x.UpdateValue u' l a ∧ ¬ Hb x u' us) (img l)) ∨
         (Execution.TornOf (fun a => a = x.seedVal l) (img l) ∧
            ∀ u, x.Updates u l → Hb x u k → x.MustPersist u l k → False)
/-- Crash consistency: wherever a crash comes, every durable contents it may fall back to satisfy the
    declared recovery invariant `recover`. -/
def CrashConsistent (x : Execution) (recover : (Nat → Nat) → Bool) (atomic : Bool) : Prop :=
  ∀ k, (x.event k = some .crash ∨ x.event k = some .crashWarm) → ∀ img, x.DurableImage k img atomic →
    recover img = true
/-- Order obligations: every required point was marked before the requirement, in the same start (a crash
    forgets every point reached, as in A). -/
def Required (x : Execution) : Prop :=
  ∀ i c p, x.event i = some (.require c p) → ∃ j c', x.event j = some (.mark c' p) ∧ Hb x j i ∧ ¬ x.CrashBetween j i

end Gabbro.Core.Axiomatic
