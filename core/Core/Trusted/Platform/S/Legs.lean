module

public import Core.Trusted.Platform.S.Trace

/-
  The guarantees of a run of a compiled program on S, stated on S's trace alone: memory safety, race freedom,
  lock discipline and mutual exclusion, confinement, leak freedom, memory limits, erasure, flow, clauses,
  order obligations and answer provenance. Regions are the ranges the marked allocations hand out; a thread
  holds a region it allocated or was given and has not given away or ended; a region is live at a step
  when its allocation happens before the step and its end, if any, not before it.
-/

@[expose] public section

namespace Gabbro.Core.S

section
variable (tr : STrace) (img : SImage)

/-- The step at `c` allocates the region at `base` of `size` with a label. -/
def Allocates (c base size label : Nat) : Prop := ∃ k p, tr.op img c = some (.alloc base size label k p)

/-- The step at `f` ends the region at `base`. -/
def EndsRegion (f base : Nat) : Prop := ∃ r, tr.op img f = some (.finishRegion base r)

/-- The region the allocation at `c` created is live at the step `i`: the allocation happens before `i`, and
    every later end of it before another allocation at its base is `i` itself or happens after `i`. -/
def LiveAt (c i : Nat) : Prop :=
  ∃ base size label, Allocates tr img c base size label ∧ SHb tr img c i ∧
    ∀ f, c < f → EndsRegion tr img f base → (∀ m s l, c < m → m < f → ¬ Allocates tr img m base s l) →
      f = i ∨ SHb tr img i f

/-- The step at `g` gives thread `k` the region at `base`: its allocation by `k`, or a give to `k`. -/
def GivesTo (k base g : Nat) : Prop :=
  (∃ s l, Allocates tr img g base s l ∧ tr.thread g = some k) ∨
  ∃ keep, tr.op img g = some (.give k base keep)

/-- The step at `l` makes thread `k` lose the region at `base`: a grant away, an end of it or of `k`. -/
def LosesAt (k base l : Nat) : Prop :=
  tr.thread l = some k ∧ ((∃ to, tr.op img l = some (.give to base false)) ∨ EndsRegion tr img l base ∨
    tr.op img l = some .finish)

/-- Thread `k` holds the region at `base` at step `i`. -/
def HoldsAt (k base i : Nat) : Prop :=
  ∃ g, SHb tr img g i ∧ GivesTo tr img k base g ∧ ∀ l, SHb tr img g l → SHb tr img l i → ¬ LosesAt tr img k base l

/-- Memory safety on S: every access lies inside a live region its thread holds. -/
def MemSafe : Prop :=
  ∀ i a, tr.access img i = some a → ∃ c base size label, Allocates tr img c base size label ∧
    base ≤ a.addr ∧ a.addr + 8 ≤ base + size ∧ LiveAt tr img c i ∧ HoldsAt tr img a.thread base i

/-- Race freedom on S: two accesses of different threads to overlapping words, one of them writing and one
    not atomic, are ordered by happens-before. -/
def RaceFree : Prop :=
  ∀ i j a b, tr.access img i = some a → tr.access img j = some b → a.thread ≠ b.thread →
    overlap8 a.addr b.addr → (a.writes = true ∨ b.writes = true) → (a.atomic = false ∨ b.atomic = false) →
    SHb tr img i j ∨ SHb tr img j i

/-- Thread `k` holds the lock `l` at step `i`, acquired at `s` with a rank. -/
def HoldsLock (k l i s rank : Nat) : Prop :=
  s < i ∧ tr.thread s = some k ∧ tr.op img s = some (.acquire l rank) ∧
    ∀ t, s < t → t < i → tr.thread t = some k → tr.op img t ≠ some (.release l)

/-- Lock discipline on S: a thread takes a lock it does not hold, at a rank above every rank it holds, and
    releases only a lock it holds. -/
def LockDiscipline : Prop :=
  (∀ i k l rank, tr.thread i = some k → tr.op img i = some (.acquire l rank) →
    (∀ s r, ¬ HoldsLock tr img k l i s r) ∧ ∀ l' s r, HoldsLock tr img k l' i s r → r < rank) ∧
  ∀ i k l, tr.thread i = some k → tr.op img i = some (.release l) → ∃ s r, HoldsLock tr img k l i s r

/-- Mutual exclusion on S: of two acquisitions of one lock, the first is released, in happens-before, before
    the second. -/
def LockExclusive : Prop :=
  ∀ i j k k' l r r', i < j → tr.thread i = some k → tr.op img i = some (.acquire l r) →
    tr.thread j = some k' → tr.op img j = some (.acquire l r') →
    ∃ t, tr.thread t = some k ∧ tr.op img t = some (.release l) ∧ SHb tr img i t ∧ SHb tr img t j

/-- Confinement on S: a give passes a live region the giving thread holds, and a region given to an outside
    party carries a label within its clearance. -/
def Confined : Prop :=
  ∀ i k to base keep, tr.thread i = some k → tr.op img i = some (.give to base keep) →
    HoldsAt tr img k base i ∧ (∃ c s l, Allocates tr img c base s l ∧ LiveAt tr img c i) ∧
    (img.decl.outside to = true → ∀ c s l, Allocates tr img c base s l → c < i → l ≤ img.decl.clearance to)

/-- Leak freedom on S: when a thread ends, every region it holds has ended before, in happens-before. -/
def NoLeak : Prop :=
  ∀ i k base, tr.thread i = some k → tr.op img i = some .finish → HoldsAt tr img k base i →
    ∃ f, EndsRegion tr img f base ∧ SHb tr img f i

/-- The domain of thread `k` at step `i`: the last domain it entered before `i`, or its starting one. -/
def DomainAt (k i d : Nat) : Prop :=
  (∃ s, s < i ∧ tr.thread s = some k ∧ tr.op img s = some (.switchDomain d) ∧
    ∀ t d', s < t → t < i → tr.thread t = some k → tr.op img t ≠ some (.switchDomain d')) ∨
  ((∀ s d', s < i → tr.thread s = some k → tr.op img s ≠ some (.switchDomain d')) ∧ img.decl.domain0 k = d)

/-- The step at `z` zeroes the address `a`: an allocation or an erasure of a region covering it. -/
def Zeroes (z a : Nat) : Prop :=
  (∃ base size label, Allocates tr img z base size label ∧ base ≤ a ∧ a < base + size) ∨
  ∃ base, tr.op img z = some (.erase base) ∧
    ∃ c size label, c < z ∧ Allocates tr img c base size label ∧ base ≤ a ∧ a < base + size ∧
      ∀ m s l, c < m → m < z → ¬ Allocates tr img m base s l

/-- Erasure on S: when a thread leaves a domain, every secret a thread of the domain stored before has been
    zeroed after the store and before the leaving. -/
def Erasure : Prop :=
  ∀ i k d', tr.thread i = some k → tr.op img i = some (.switchDomain d') → ∀ d, DomainAt tr img k i d →
    ∀ w a l at', tr.access img w = some a → a.writes = true → tr.op img w = some (.access l at') → 0 < l →
      DomainAt tr img a.thread w d → SHb tr img w i →
      ∃ z, Zeroes tr img z a.addr ∧ SHb tr img w z ∧ SHb tr img z i

/-- Memory limits on S: at every step, the live regions allocated in a domain with a limit, distinct, add up
    to at most the limit. -/
def MemoryWithin : Prop :=
  ∀ i d lim, img.decl.memLimit d = some lim → ∀ cs : List Nat, cs.Nodup →
    (∀ c ∈ cs, ∃ base size label k, Allocates tr img c base size label ∧ tr.thread c = some k ∧
      DomainAt tr img k c d ∧ LiveAt tr img c i) →
    (cs.map fun c => match tr.op img c with
      | some (.alloc _ size ..) => size
      | _ => 0).sum ≤ lim

/-- No downward flow on S: a send carries data within its channel's label, unless it is a declared release. -/
def NoDownFlow : Prop :=
  ∀ i ch l r v, tr.op img i = some (.send ch l r v) → r = true ∨ l ≤ img.decl.channel ch

/-- Clauses on S: every checked clause holds. -/
def ClausesKept : Prop := ∀ i h, tr.op img i = some (.clause h) → h = true

/-- Order obligations on S: every required point was marked before, in happens-before. -/
def Required : Prop :=
  ∀ i p, tr.op img i = some (.require p) → ∃ j, tr.op img j = some (.mark p) ∧ SHb tr img j i

/-- Answer provenance on S: every receipt of an answer comes after its question was asked. -/
def AskProvenance : Prop :=
  ∀ i q v, tr.op img i = some (.recv q v) → ∃ j, tr.op img j = some (.ask q) ∧ SHb tr img j i

/-- The guarantees of a run of a compiled program on S. -/
structure Guarantees : Prop where
  memSafe : MemSafe tr img
  raceFree : RaceFree tr img
  lockDiscipline : LockDiscipline tr img
  lockExclusive : LockExclusive tr img
  confined : Confined tr img
  noLeak : NoLeak tr img
  erasure : Erasure tr img
  memoryWithin : MemoryWithin tr img
  noDownFlow : NoDownFlow tr img
  clausesKept : ClausesKept tr img
  required : Required tr img
  askProvenance : AskProvenance tr img

end

/-- The state an image starts in: thread `0` at `entry`, every register zero, no other thread, any memory. -/
def SInit (entry : Nat) (s : SState) : Prop :=
  s.threads 0 = some ⟨entry, fun _ => 0, ⟨false, false, false⟩, [], false⟩ ∧ ∀ k, k ≠ 0 → s.threads k = none

/-- The goal on S for a translation `compile` of programs to images (with their entry), under an operating
    system within its contract: every run of an accepted program's image keeps every guarantee. It names
    neither machine A nor machine B. -/
def SGoal (accepts : String → Prop) (compile : String → SImage × Nat) (contract : Os → Prop) : Prop :=
  ∀ p, accepts p → ∀ os, contract os → ∀ s₀ tr s, SInit (compile p).2 s₀ → SRun (compile p).1 os s₀ tr s →
    Guarantees tr (compile p).1

end Gabbro.Core.S
