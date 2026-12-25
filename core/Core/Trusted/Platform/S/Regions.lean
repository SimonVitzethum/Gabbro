module

public import Core.Trusted.Platform.S.Contract

/-
  Regions and threads on S, by the index of a trace: which step makes or ends a region, where it is mapped and live, who
  holds it, and in which domain a thread runs. The legs of S are stated over these (`Platform/S/Legs.lean`).
-/

@[expose] public section

namespace Gabbro.Core.S

section
variable (tr : STrace) (img : SImage) (hw : SHw)

/-- The step at `c` allocates the region at `base` of `size` with a label. -/
def Allocates (c base size label : Nat) : Prop := ∃ k p ly, tr.op img c = some (.alloc base size label k p ly)

/-- The step at `f` ends the region at `base`: it frees or quarantines it, revokes it, or ends it as private memory. -/
def EndsRegion (f base : Nat) : Prop := (∃ r, tr.op img f = some (.finishRegion base r)) ∨
  tr.op img f = some (.revoke base) ∨ tr.op img f = some (.finishPrivate base)

/-- The call at `u` gives the mapping `p` back: the host answers zero. -/
def Unmaps (u : Nat) (p : Nat × Nat) : Prop :=
  ∃ s k n args ps, tr[u]? = some (s, SEv.call k n args 0 ps) ∧ img.io.unmaps n args = some p

/-- The region the allocation at `c` creates lies in memory mapped into the program before it in the same start, by the
    loader or a system call, and not unmapped since. -/
def Mapped (c : Nat) : Prop :=
  (∃ base size label p, Allocates tr img c base size label ∧ p ∈ img.loaded ∧ p.1 ≤ base ∧ base + size ≤ p.1 + p.2 ∧
    ∀ u, u < c → Unmaps tr img u p → CrashBetween tr u c) ∨
  ∃ base size label m k s n args r ps mb ms, Allocates tr img c base size label ∧
    tr[m]? = some (s, SEv.call k n args r ps) ∧ img.io.maps n args r = some (mb, ms) ∧ SHb tr img m c ∧
    ¬ CrashBetween tr m c ∧ mb ≤ base ∧ base + size ≤ mb + ms ∧ ∀ u, m < u → u < c → ¬ Unmaps tr img u (mb, ms)

/-- The region the allocation at `c` created is live at the step `i`: the allocation happens before `i` in the
    same start, and every later end of it before another allocation at its base is `i` itself or happens
    after `i`. -/
def LiveAt (c i : Nat) : Prop :=
  ∃ base size label, Allocates tr img c base size label ∧ SHb tr img c i ∧ ¬ CrashBetween tr c i ∧
    ∀ f, c < f → EndsRegion tr img f base → (∀ m s l, c < m → m < f → ¬ Allocates tr img m base s l) →
      f = i ∨ SHb tr img i f

/-- A window of the host onto the byte `a` is open for `party` at step `i` (with the right to write when `w`):
    a system call of the same start that the contract classifies as a grant to the party covers its page (the
    host maps whole pages of 4 KiB), and no call
    that closes that window came since (up to `i` itself); or a party holding such a window, but no device (its bus
    side passes nothing on, as on A and B), handed it to `party` inside the host (`giveWin`, as a grant/share
    between parties on A and B), no crash or
    closing call since, and the window handed on stayed open since: closing a window closes what was handed on from
    it, as a `revoke` on A and B takes the cell from every holder. The host sees these calls, never the marks. -/
inductive WindowOpen : Nat → Nat → Nat → Bool → Prop where
  | program {party a i g s k n args r ps base size w'} :
      g < i → tr[g]? = some (s, SEv.call k n args r ps) →
      img.io.grants n args = some (party, base, size, w') →
      base / hw.pageBytes * hw.pageBytes ≤ a →
      a < (base + size + hw.pageBytes - 1) / hw.pageBytes * hw.pageBytes →
      (w = true → w' = true) → ¬ CrashBetween tr g i →
      (∀ j s' k' n' args' r' ps', g < j → j ≤ i → tr[j]? = some (s', SEv.call k' n' args' r' ps') →
        img.io.revokes n' args' ≠ some (party, base)) →
      WindowOpen party a i w
  | transfer {party a i g s src base size w'} : img.decl.device src = false →
      g < i → tr[g]? = some (s, SEv.giveWin src party base size w') →
      base / hw.pageBytes * hw.pageBytes ≤ a →
      a < (base + size + hw.pageBytes - 1) / hw.pageBytes * hw.pageBytes →
      (w = true → w' = true) → (∀ j, g ≤ j → j ≤ i → WindowOpen src a j w') → ¬ CrashBetween tr g i →
      (∀ j s' k' n' args' r' ps', g < j → j ≤ i → tr[j]? = some (s', SEv.call k' n' args' r' ps') →
        img.io.revokes n' args' ≠ some (party, base)) →
      WindowOpen party a i w

/-- The accesses of the outside on S are those of a party (an outside party or a device the text declares, which is
    part of the host on S, never a thread of the image); a party the platform confines (`conf`, the row `confined`, as
    A's `Hw.confined`) writes only through a window the program opened to it with the right to write and has not
    closed, and reads only through a window the program opened to it and has not closed; every other party reads and
    writes any byte. -/
def OutsideKeeps (conf : Nat → Bool) : Prop :=
  (∀ i s party a v, tr[i]? = some (s, SEv.outside party a v) →
    (img.decl.outside party = true ∨ img.decl.device party = true) ∧
    (conf party = true → WindowOpen tr img hw party a i true)) ∧
  ∀ i s party a, tr[i]? = some (s, SEv.outsideRead party a) →
    (img.decl.outside party = true ∨ img.decl.device party = true) ∧
    (conf party = true → WindowOpen tr img hw party a i false)

/-- The step at `g` gives thread `k` the region at `base`, with the right to write it when `w`: its allocation by
    `k` (which may write), a give to the context of `k` (with the right the give passes), or a protect of it by a
    thread of the context of `k` (read-only: after `protect` every thread of the context holds the region only
    to read it, as the held list in A and `Holds` in B also read only from here on). -/
def GivesWith (k base g : Nat) (w : Bool) : Prop :=
  (∃ s l, Allocates tr img g base s l ∧ tr.thread g = some k ∧ w = true) ∨
  (∃ keep c, tr.op img g = some (.give c base keep w) ∧ tr.ctx img g k = some c) ∨
  (∃ k' c, tr.op img g = some (.protect base) ∧ tr.thread g = some k' ∧ tr.ctx img g k' = some c ∧
    tr.ctx img g k = some c ∧ w = false)

/-- The step at `l` makes thread `k` lose the region at `base`: a grant away, an end of it by any thread (so no
    hold outlives its region into a later region at the same base), a protect of it by a thread of its context
    (after which the context holds it read-only), its revocation by any thread, its end, its domain switch
    (at which A and B drop the handles, as does this thread, whose exit otherwise passes them to its stopper),
    or a stop of it by another thread: the stop call passes the obligation for its regions to the stopper
    at the call (the victim stands still only later, at its `stopNow`, as on A at the `preempt`). -/
def LosesAt (k base l : Nat) : Prop :=
  (tr.thread l = some k ∧ ∃ to w, tr.op img l = some (.give to base false w)) ∨ EndsRegion tr img l base ∨
  (∃ k' c, tr.thread l = some k' ∧ tr.op img l = some (.protect base) ∧ tr.ctx img l k' = some c ∧
    tr.ctx img l k = some c) ∨
  tr.op img l = some (.revoke base) ∨ tr.ends l k ∨ tr.stops img l k ∨
  ∃ d, tr.thread l = some k ∧ tr.op img l = some (.switchDomain d)

/-- Thread `k` holds the region at `base` at step `i` under the order `before` (happens-before for `HoldsWith`, the
  index for what stays in a domain), with the right to write it when `w` (and possibly with
    it otherwise): a step before `i` in the same start gave it the region, or `k` stopped a thread holding
    it at a stop call before `i` (`stops`: the regions of a thread forced out pass to the thread that stopped
    it at the call, as A's handles pass to the context that forces another out at its `preempt`; the
    victim's buffer drains and its registers are cleared up to the later `stopNow`), and
    `k` has not lost it since. The victim loses it at that call (`LosesAt`), so the region stands in
    exactly one thread's holding from the call on, and the stopper's end checks it even when the stopper
    ends before the victim stands still. -/
inductive HoldsBy (before : Nat → Nat → Prop) : Nat → Nat → Nat → Bool → Prop where
  | given {k base i g : Nat} {w w' : Bool} : before g i → ¬ CrashBetween tr g i → GivesWith tr img k base g w' →
      (w = true → w' = true) → (∀ l, before g l → before l i → ¬ LosesAt tr img k base l) →
      HoldsBy before k base i w
  | stopped {k base i g j : Nat} {w : Bool} : before g i → ¬ CrashBetween tr g i →
      tr.stops img g j →
      tr.thread g = some k → HoldsBy before j base g w →
      (∀ l, before g l → before l i → ¬ LosesAt tr img k base l) → HoldsBy before k base i w

/-- Thread `k` holds the region at `base` at step `i` in happens-before, with the right to write it when `w`. -/
def HoldsWith : Nat → Nat → Nat → Bool → Prop := HoldsBy tr img (SHb tr img)

/-- The step at `f` frees a region revoked before it in the same start, once, giving its memory back: its thread held
  the
    region with the right to write it when it was revoked (as on A and B only a handle with write gives back). -/
def Reclaims (f base : Nat) : Prop :=
  tr.op img f = some (.finishRegion base true) ∧ ∃ r k, tr.op img r = some (.revoke base) ∧ SHb tr img r f ∧
    tr.thread f = some k ∧ HoldsWith tr img k base r true ∧ ¬ CrashBetween tr r f ∧
    ∀ m, r < m → m < f → tr.op img m ≠ some (.finishRegion base true) ∧ ∀ s l, ¬ Allocates tr img m base s l

/-- Thread `k` holds the region at `base` at step `i`. -/
def HoldsAt (k base i : Nat) : Prop := HoldsWith tr img k base i false

/-- The access at `i` belongs to the work on a lock, in the words the image declares for that lock alone: memory the
    loader maps, zero at every start, never unmapped before and not durable, which no region covers (`Disjoint`) and no
    end takes away. It is a locked instruction, writes nothing secret, and the next thing its thread does, this step
    included, by a system call or an operation of the language, is to take or to release that lock. -/
def OnLock (i : Nat) (a : SAccess) : Prop :=
  a.locked = true ∧ a.addr % 8 = 0 ∧ LFlows (tr.writeLabel img i) 0 ∧ ∃ l b n, (l, b, n) ∈ img.decl.locks ∧
    b ≤ a.addr ∧ a.addr + 8 ≤ b + n ∧
    (∀ q ∈ img.decl.locks, q.2.1 < a.addr + 8 → a.addr < q.2.1 + q.2.2 → q.1 = l) ∧
    (∃ p ∈ img.loaded, p.1 ≤ b ∧ b + n ≤ p.1 + p.2 ∧ ∀ u, u < i → Unmaps tr img u p → CrashBetween tr u i) ∧
    (∀ x, b ≤ x → x < b + n → ¬ Taint.inDurable img x) ∧
    ∀ j, i ≤ j → tr.thread j = some a.thread → ¬ CrashBetween tr i j →
      ((∃ s n args r ps, tr[j]? = some (s, SEv.call a.thread n args r ps)) ∨ (tr.op img j).isSome) →
      ∃ m, i ≤ m ∧ m ≤ j ∧ tr.thread m = some a.thread ∧
        (tr.op img m = some (.release l) ∨ ∃ r, tr.op img m = some (.acquire l r))

/-- The domain of thread `k` at step `i`: the last domain it entered before `i` in the same start, or the
    starting domain of its context. -/
def DomainAt (k i d : Nat) : Prop :=
  (∃ s, s < i ∧ tr.thread s = some k ∧ tr.op img s = some (.switchDomain d) ∧ ¬ CrashBetween tr s i ∧
    ∀ t d', s < t → t < i → tr.thread t = some k → tr.op img t ≠ some (.switchDomain d')) ∨
  ((∀ s d', s < i → tr.thread s = some k → tr.op img s = some (.switchDomain d') → CrashBetween tr s i) ∧
    ∃ c, tr.ctx img i k = some c ∧ img.decl.domain0 c = d)

/-- The domain of thread `k` at the end of the trace `tr`, in its final thread state `t`: the last domain
    it entered in the same start, or the starting domain of its context. (At the trace's end index there
    is no step to ask, so the final thread's entry names the context.) -/
def DomainAtEnd (k : Nat) (t : Thread) (d : Nat) : Prop :=
  (∃ w, w < tr.length ∧ tr.thread w = some k ∧ tr.op img w = some (.switchDomain d) ∧
    ¬ CrashBetween tr w tr.length ∧
    ∀ w' d', w < w' → w' < tr.length → tr.thread w' = some k → tr.op img w' ≠ some (.switchDomain d')) ∨
  ((∀ w d', w < tr.length → tr.thread w = some k → tr.op img w = some (.switchDomain d') →
      CrashBetween tr w tr.length) ∧
    ∃ c, img.decl.ctxOf t.entry = some c ∧ img.decl.domain0 c = d)

end

end Gabbro.Core.S
