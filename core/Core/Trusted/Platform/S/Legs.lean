module

public import Core.Trusted.Platform.S.Contract

/-
  The guarantees of a run on S, stated on S's trace alone: memory safety and disjoint regions, race freedom,
  lock discipline and mutual exclusion, confinement, leak freedom, memory limits, erasure, flow, clauses,
  order obligations and answer provenance. Regions are the ranges marked allocations hand out inside memory
  the operating system mapped into the program; a thread holds a region it allocated or was given and has
  not given away or ended; a region is live at a step when its allocation happens before the step in the same
  start and its end, if any, not before it. A crash ends every region, lock, holding and thread of the start;
  what durable memory keeps stays at its address, and the program maps the durable region the text declares
  again at its fixed address (the fixed mapping of the host contract).
  Erasure is read from the bytes written, flow from the labels of the data, the end of a thread from its
  exit. S fetches every instruction from the image, never from memory, so no data is ever executed: that
  silicon fetches likewise, from read-only pages holding an intact image, is a named platform assumption
  (`Goal.Legs`: the platform keeps the image intact and no party reaches it), and `MemSafe` with the
  contracts' map floor at `2 ^ 32` (the image lies below it) keeps every program access out of the image.
  Memory on S is untyped bytes: the typed slots of A's and B's cells are the language's, so S checks every
  access against the live regions its thread holds (with the right to write for a write), not against types.
-/

@[expose] public section

namespace Gabbro.Core.S

section
variable (tr : STrace) (img : SImage) (hw : SHw)

/-- The step at `c` allocates the region at `base` of `size` with a label. -/
def Allocates (c base size label : Nat) : Prop := ∃ k p ly, tr.op img c = some (.alloc base size label k p ly)

/-- The step at `f` ends the region at `base`: it frees or quarantines it, or revokes it. -/
def EndsRegion (f base : Nat) : Prop := (∃ r, tr.op img f = some (.finishRegion base r)) ∨ tr.op img f = some (.revoke
  base)

/-- The region the allocation at `c` creates lies in memory a system call of the same start mapped into the
    program before it. -/
def Mapped (c : Nat) : Prop :=
  ∃ base size label m k s n args r ps mb ms, Allocates tr img c base size label ∧
    tr[m]? = some (s, SEv.call k n args r ps) ∧ img.io.maps n args r = some (mb, ms) ∧ SHb tr img m c ∧
    ¬ CrashBetween tr m c ∧ mb ≤ base ∧ base + size ≤ mb + ms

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

/-- The accesses of the outside on S are those of a party (an outside party or a device the text declares, which is part
of the host on S, never a
    thread of the image); a party the platform confines (`conf`, the row `confined`, as A's `Hw.confined`) writes only
    through a window the program
    opened to it with the right to write and has not closed, and reads only through a window the program opened to it
    and has not closed; every other
    party reads and writes any byte. -/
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

/-- Thread `k` holds the region at `base` at step `i`, with the right to write it when `w` (and possibly with
    it otherwise): a step before `i` in the same start gave it the region, or `k` stopped a thread holding
    it at a stop call before `i` (`stops`: the regions of a thread forced out pass to the thread that stopped
    it at the call, as A's handles pass to the context that forces another out at its `preempt`; the
    clearing of the victim's registers and the draining of its buffer stay with the later `stopNow`), and
    `k` has not lost it since. The victim loses it at that call (`LosesAt`), so the region stands in
    exactly one thread's holding from the call on, and the stopper's end checks it even when the stopper
    ends before the victim stands still. -/
inductive HoldsWith : Nat → Nat → Nat → Bool → Prop where
  | given {k base i g : Nat} {w w' : Bool} : SHb tr img g i → ¬ CrashBetween tr g i → GivesWith tr img k base g w' →
      (w = true → w' = true) → (∀ l, SHb tr img g l → SHb tr img l i → ¬ LosesAt tr img k base l) →
      HoldsWith k base i w
  | stopped {k base i g j : Nat} {w : Bool} : SHb tr img g i → ¬ CrashBetween tr g i →
      tr.stops img g j →
      tr.thread g = some k → HoldsWith j base g w →
      (∀ l, SHb tr img g l → SHb tr img l i → ¬ LosesAt tr img k base l) → HoldsWith k base i w

/-- Thread `k` holds the region at `base` at step `i`. -/
def HoldsAt (k base i : Nat) : Prop := HoldsWith tr img k base i false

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

/-- Memory safety on S: every access lies inside a live, mapped region its thread holds, a write one it holds with the
right to write (as A's and B's
    write right); the memory a call reads or the operating system stores into likewise (neither a key region, kind `1`);
    a flush flushes a line of a
    held live region; a new region outside the durable region reads zero as every thread of the state sees memory, where
    no fault hit it in this start
    (as A's fresh cells, and no buffered store of another thread into the fresh range stands past its mapping); every
    region and mapping overlapping
    the durable region is that region, and its allocations keep kind, domain and a flowing label (`CrashScoped` as in A
    and B); no mapping overlaps an
    earlier mapping of the same start (S has no unmap: `mapped` only grows within a start and resets at a crash, and a
    revoke closes a window only, so
    even a fixed remap after a revoke overlaps the earlier mapping and is refused); a region ends only by a holding
    thread while live, a free one needs the write right or comes from the region's creator
    context; and no step is a trap (a faulting division or split lock ends the program, unreachable for accepted
    programs: the checker decides
    divisor and alignment). -/
def MemSafe : Prop :=
  (∀ c base size label s e k t, Allocates tr img c base size label → tr[c]? = some (s, e) → tr.thread c = some k →
    s.threads k = some t → ∀ x, base ≤ x → x < base + size →
    (∀ b n, img.decl.durable = some (b, n) → x < 8 * b ∨ 8 * b + 8 * n ≤ x) →
    (∀ m s' v, m < c → ¬ CrashBetween tr m c → tr[m]? ≠ some (s', SEv.fault x v)) →
      t.view s.mem x = 0 ∧ ∀ j t', s.threads j = some t' → t'.view s.mem x = 0) ∧
  (∀ c base size label b n, Allocates tr img c base size label → img.decl.durable = some (b, n) →
    base < 8 * b + 8 * n → 8 * b < base + size → base = 8 * b ∧ size = 8 * n) ∧
  (∀ c c' b n size l k p ly size' l' k' p' ly', img.decl.durable = some (b, n) → c < c' →
    tr.op img c = some (.alloc (8 * b) size l k p ly) → tr.op img c' = some (.alloc (8 * b) size' l' k' p' ly') →
    k = k' ∧ LFlows l l' ∧ ∀ t t' d d', tr.thread c = some t → tr.thread c' = some t' → DomainAt tr img t c d →
      DomainAt tr img t' c' d' → d = d') ∧
  (∀ i j s s' k k' n n' args args' r r' ps ps' a len a' len', i < j → ¬ CrashBetween tr i j →
    tr[i]? = some (s, SEv.call k n args r ps) → tr[j]? = some (s', SEv.call k' n' args' r' ps') →
    img.io.maps n args r = some (a, len) → img.io.maps n' args' r' = some (a', len') →
    a + len ≤ a' ∨ a' + len' ≤ a) ∧
  (∀ (i : Nat) (s : SState) k n args r ps a len b m, tr[i]? = some (s, SEv.call k n args r ps) →
    img.io.maps n args r = some (a, len) →
    img.decl.durable = some (b, m) → a < 8 * b + 8 * m → 8 * b < a + len → a = 8 * b ∧ len = 8 * m) ∧
  (∀ i a, tr.access img i = some a → ∃ c base size label, Allocates tr img c base size label ∧
    base ≤ a.addr ∧ a.addr + 8 ≤ base + size ∧ LiveAt tr img c i ∧ Mapped tr img c ∧
    HoldsWith tr img a.thread base i a.writes) ∧
  (∀ i s k n args r ps a len, tr[i]? = some (s, SEv.call k n args r ps) →
    ∀ w, (img.io.reads n args = some (a, len) ∧ w = false ∨ img.io.fills n args = some (a, len) ∧ w = true) →
    0 < len → ∃ c base size label kind purpose ly, tr.op img c = some (.alloc base size label kind purpose ly) ∧ kind ≠
      1 ∧
      base ≤ a ∧ a + len ≤ base + size ∧ LiveAt tr img c i ∧ Mapped tr img c ∧ HoldsWith tr img k base i w) ∧
  (∀ i (s : SState) k a, tr[i]? = some (s, SEv.flush k a) → ∃ c base size label, Allocates tr img c base size label ∧
    base ≤ a ∧ a < base + size ∧ LiveAt tr img c i ∧ HoldsAt tr img k base i) ∧
  (∀ f k b, tr.thread f = some k → EndsRegion tr img f b → HoldsAt tr img k b f ∧
    (tr.op img f = some (.finishRegion b true) → HoldsWith tr img k b f true ∨
      ∃ c₀ s₀ l₀ k₀ ctx₀, Allocates tr img c₀ b s₀ l₀ ∧ LiveAt tr img c₀ f ∧
        tr.thread c₀ = some k₀ ∧ tr.ctx img c₀ k₀ = some ctx₀ ∧ tr.ctx img f k = some ctx₀) ∧
    ∃ c s l, Allocates tr img c b s l ∧ LiveAt tr img c f) ∧
  (∀ (i : Nat) (s : SState) k, tr[i]? ≠ some (s, SEv.trap k)) ∧
    /- An undeclared access (row 24), a copy out of memory (row 25) and a physical observation
      (row 26) are accesses by a party outside the declarations: never memory-safe. They occur
      only on hardware without the row, which `hwOkS` binds to `SHw` and every accepted text
      selects. -/
  (∀ (i : Nat) (s : SState) party a v, tr[i]? ≠ some (s, SEv.undWrite party a v)) ∧
  (∀ (i : Nat) (s : SState) party a, tr[i]? ≠ some (s, SEv.undRead party a)) ∧
  (∀ (i : Nat) (s : SState) k r v, tr[i]? ≠ some (s, SEv.undSet k r v)) ∧
  (∀ (i : Nat) (s : SState) k npc, tr[i]? ≠ some (s, SEv.undRip k npc)) ∧
  (∀ (i : Nat) (s : SState) a v, tr[i]? ≠ some (s, SEv.copyOut a v)) ∧
  (∀ (i : Nat) (s : SState) a v, tr[i]? ≠ some (s, SEv.physObs a v)) ∧
  (∀ (i : Nat) (s : SState) k r v, tr[i]? ≠ some (s, SEv.undRegRead k r v)) ∧
  (∀ (i : Nat) (s : SState) k v, tr[i]? ≠ some (s, SEv.undFlagsRead k v)) ∧
  (∀ (i : Nat) (s : SState) k v, tr[i]? ≠ some (s, SEv.undFlagsSet k v)) ∧
  (∀ (i : Nat) (s : SState) k rip nxt, tr[i]? ≠ some (s, SEv.physObsCF k rip nxt)) ∧
  (∀ (i : Nat) (s : SState) vp ps sz, tr[i]? ≠ some (s, SEv.aliasPage vp ps sz)) ∧
  (∀ (i : Nat) (s : SState) (e : SEv) (a : SAccess), tr[i]? = some (s, e) → tr.access img i = some a →
    ∀ vp ps sz, (vp, ps, sz) ∈ s.aliases → vp ≠ ps → ¬ (vp ≤ a.addr ∧ a.addr < vp + sz)) ∧
  (∀ (i : Nat) (s : SState) (e : SEv) (x : STouch), tr[i]? = some (s, e) → x ∈ tr.touches img i →
    ∀ vp ps sz, (vp, ps, sz) ∈ s.aliases → vp ≠ ps → ¬ (vp ≤ x.addr ∧ x.addr < vp + sz)) ∧
    /- A mid-run flip of a row field (row 29) is never memory-safe: every accepted text selects
      the row (`hwOkS` binds it), and only hardware without it takes the step. -/
  (∀ (i : Nat) (s : SState) (k v : Nat), tr[i]? ≠ some (s, SEv.hwFlip k v))

/-- Disjoint regions on S: every region has a size of whole words above zero (so its base names it alone), and two
    regions live at one step that overlap are one allocation. -/
def Disjoint : Prop :=
  (∀ c b s l, Allocates tr img c b s l → 0 < s ∧ s % 8 = 0 ∧ b % 8 = 0) ∧
  (∀ c b s l k p ly, tr.op img c = some (.alloc b s l k p ly) → ∀ o ∈ ly, o.2 = 8) ∧
  ∀ i c c' b s l b' s' l', LiveAt tr img c i → LiveAt tr img c' i → Allocates tr img c b s l →
    Allocates tr img c' b' s' l' → b < b' + s' → b' < b + s → c = c'

/-- Race freedom on S over every memory access (`STrace.touches`: instructions, system calls, drained buffered stores,
    outside parties): two accesses by different actors to overlapping bytes, one of them writing, are ordered by
    happens-before unless both are atomic and either one is an outside party's (a device writes bytes of a word the
    program accesses atomically) or both are atomic accesses of the same word. -/
def RaceFree : Prop :=
  ∀ i j x y, x ∈ tr.touches img i → y ∈ tr.touches img j → (x.who, x.outside) ≠ (y.who, y.outside) →
    x.addr < y.addr + y.len → y.addr < x.addr + x.len → (x.writes = true ∨ y.writes = true) →
    ¬ (x.atomic = true ∧ y.atomic = true ∧ (x.outside = true ∨ y.outside = true ∨ (x.addr = y.addr ∧ x.len = y.len))) →
    SHb tr img i j ∨ SHb tr img j i

/-- Thread `k` holds the lock `l` at step `i`, acquired at `s` with a rank in the same start. -/
def HoldsLock (k l i s rank : Nat) : Prop :=
  s < i ∧ tr.thread s = some k ∧ tr.op img s = some (.acquire l rank) ∧ ¬ CrashBetween tr s i ∧
    ∀ t, s < t → t < i → tr.thread t = some k → tr.op img t ≠ some (.release l)

/-- Lock discipline on S: a thread takes a lock it does not hold, at a rank above every rank it holds and at the
    one rank the lock keeps in every start, and releases only a lock it holds. -/
def LockDiscipline : Prop :=
  (∀ i k l rank, tr.thread i = some k → tr.op img i = some (.acquire l rank) →
    (∀ s r, ¬ HoldsLock tr img k l i s r) ∧ ∀ l' s r, HoldsLock tr img k l' i s r → r < rank) ∧
  (∀ i k l, tr.thread i = some k → tr.op img i = some (.release l) → ∃ s r, HoldsLock tr img k l i s r) ∧
  ∀ i j l r r', tr.op img i = some (.acquire l r) → tr.op img j = some (.acquire l r') → r = r'

/-- Mutual exclusion on S: of two acquisitions of one lock, the first is released, in happens-before, before
    the second, or a crash lies between them. -/
def LockExclusive : Prop :=
  ∀ i j k k' l r r', i < j → tr.thread i = some k → tr.op img i = some (.acquire l r) →
    tr.thread j = some k' → tr.op img j = some (.acquire l r') →
    (∃ t, tr.thread t = some k ∧ tr.op img t = some (.release l) ∧ SHb tr img i t ∧ SHb tr img t j) ∨
      CrashBetween tr i j

/-- Confinement on S: a give passes a live region the giving thread holds, the right to write only when it holds that
    right itself (as in A and B, where a protect only ever clears the write right); a region given to an outside party
    or a device carries a label within the party's (`SDecl.partyLabel`), and the give is the host's grant of exactly
    that region with that right, and the region fills whole pages of 4 KiB (the host maps whole pages, `WindowOpen`,
    so no other data shares a page the party reaches, as in A and B), none of them durable; every grant the host sees
    is such a give; no region ends while a window onto it is open; a region given to a context of the image goes to
    one that runs (a thread of it that has not exited), as in A and B, so no give parks a region where no exit checks
    it (a window handed on inside the host, `giveWin`, is the parties' act, not the program's: it opens nothing the
    giver has not, and `Secure` sees what its receiver reads); and a stop forces out only a thread that a thread of
    the stopping thread's context started in the same start (as A forces out only a context the forcing one spawned). -/
def Confined : Prop :=
  (∀ i k to base keep w, tr.thread i = some k → tr.op img i = some (.give to base keep w) →
    HoldsWith tr img k base i w ∧ (∃ c s l, Allocates tr img c base s l ∧ LiveAt tr img c i) ∧
    (img.decl.outside to = true ∨ img.decl.device to = true → (∀ c s l, Allocates tr img c base s l →
      LiveAt tr img c i → LFlows l (img.decl.partyLabel to)) ∧
      ∃ s n args r ps c size l, tr[i]? = some (s, SEv.call k n args r ps) ∧
        img.io.grants n args = some (to, base, size, w) ∧ Allocates tr img c base size l ∧ LiveAt tr img c i ∧
        base % hw.pageBytes = 0 ∧ size % hw.pageBytes = 0 ∧
        ∀ b n, img.decl.durable = some (b, n) → base + size ≤ 8 * b ∨ 8 * (b + n) ≤ base)) ∧
  (∀ i s k n args r ps to base size w, tr[i]? = some (s, SEv.call k n args r ps) →
    img.io.grants n args = some (to, base, size, w) → ∃ keep, tr.op img i = some (.give to base keep w)) ∧
  (∀ f base party, EndsRegion tr img f base → ¬ WindowOpen tr img hw party base f false) ∧
  (∀ i k to base keep w, tr.thread i = some k → tr.op img i = some (.give to base keep w) →
    img.decl.outside to = false → img.decl.device to = false →
    ∃ s e j t, tr[i]? = some (s, e) ∧ s.threads j = some t ∧ t.done = false ∧ img.decl.ctxOf t.entry = some to) ∧
  (∀ i j, tr.stops img i j → ∃ g k k' c, g < i ∧ tr.starts g j ∧ tr.thread g = some k ∧ tr.thread i = some k' ∧
    tr.ctx img g k = some c ∧ tr.ctx img i k' = some c ∧ ¬ CrashBetween tr g i)

/-- Leak freedom on S: when a thread exits by its own call, or the program traps (ending every thread, so the obligation
    binds every thread the trap ends and not only the trapping one), every region it holds has ended before, in
    happens-before, after its last allocation (the regions of a thread forced out pass to the thread that stopped it at
    the stop call, whose exit checks them — even when the stopper ends before the victim's `stopNow`, so no region falls
    through the pending-stop window). A domain switch drops the thread's regions (`LosesAt`), so it owes the same. A
    thread that ends in any way, is stopped by another or switches its domain holds no lock, as in A and B. -/
def NoLeak (s : SState) : Prop :=
  (∀ i k base, ((tr.ends i k ∨ tr.endsEnd s i k) ∧ (tr.thread i = some k ∨ ∃ s kt, tr[i]? = some (s, SEv.trap kt)) ∨
      ∃ d, tr.thread i = some k ∧ tr.op img i = some (.switchDomain d)) → HoldsAt tr img k base i →
    ∃ c s l f, Allocates tr img c base s l ∧ c < f ∧ (∀ m s' l', c < m → m < i → ¬ Allocates tr img m base s' l') ∧
      EndsRegion tr img f base ∧ SHb tr img f i) ∧
  ∀ i k, (tr.ends i k ∨ tr.endsEnd s i k ∨ tr.stops img i k ∨
      ∃ d, tr.thread i = some k ∧ tr.op img i = some (.switchDomain d)) →
    ∀ l j rank, ¬ HoldsLock tr img k l i j rank

/-- The step at `w` stores secret data (a label above zero) into the word at `a` for thread `k`: an
    instruction of `k` that writes it, or a system call of `k` whose operating system stores data of a secret
    label there (an answer, or what it computed from secret arguments or memory). -/
def StoresSecret (w k a : Nat) : Prop :=
  (∃ acc, tr.access img w = some acc ∧ acc.writes = true ∧ acc.thread = k ∧ acc.addr = a ∧
    0 < tr.writeLabel img w) ∨
  ∃ s n args r ps p, tr[w]? = some (s, SEv.call k n args r ps) ∧ 0 < ((tr.taint img (w + 1)).buf k).getLastD 0 ∧
    p ∈ ps ∧ p.addr ≤ a ∧ a < p.addr + p.bytes.length ∧ (a - p.addr) % 8 = 0

/-- The byte `a` lies in the durable region the text declares (words of eight bytes). -/
def InDurable (a : Nat) : Prop := ∃ b n, img.decl.durable = some (b, n) ∧ 8 * b ≤ a ∧ a < 8 * b + 8 * n

/-- Erasure on S: at a domain leaving (buffer empty; after it, or in final state `s` at the trace's end, registers but
`rsp` zero, flags dataless,
    `rsp`/quotient taints within the new level; secret words stored before overwritten with zero in happens-before,
    durably where applicable) and at a
    trap ending every thread (likewise registers but `rsp`, flags, the trapping thread's buffer and the `rsp` and
    quotient taints at level zero, in
    `s` at the trace's end; a trap keeps foreign buffers, which stay sampleable until drained, so by the end state every
    buffer is drained and every
    secret word stored before the trap reads zero in memory, and in durable memory where it lies). -/
def Erasure (s : SState) : Prop :=
  (∀ i k kt st, tr[i]? = some (st, SEv.trap kt) →
    (∀ t, tr.threadAt (i + 1) k = some t → (∀ r, r ≠ .rsp → t.reg r = 0) ∧ t.flags = cmpFlags 0 0 ∧ (k = kt → t.buf =
      [])) ∧
    (∀ t, i + 1 = tr.length → s.threads k = some t → (∀ r, r ≠ .rsp → t.reg r = 0) ∧ t.flags = cmpFlags 0 0 ∧ (k = kt →
      t.buf = [])) ∧
    (∀ j t, s.threads j = some t → t.buf = []) ∧
    (∀ w k' a, w < i → StoresSecret tr img w k' a → ∀ x, a ≤ x → x < a + 8 → s.mem x = 0 ∧ (InDurable img x → s.durable
      x = 0)) ∧
    LFlows ((tr.taint img (i + 1)).reg k .rsp) 0 ∧ LFlows (tr.taint img (i + 1)).quot 0) ∧
  ∀ i k d', tr.thread i = some k → tr.op img i = some (.switchDomain d') →
    (∀ t, tr.threadAt i k = some t → t.buf = []) ∧
    (∀ t, tr.threadAt (i + 1) k = some t → (∀ r, r ≠ .rsp → t.reg r = 0) ∧ t.flags = cmpFlags 0 0) ∧
    (∀ t, i + 1 = tr.length → s.threads k = some t → (∀ r, r ≠ .rsp → t.reg r = 0) ∧ t.flags = cmpFlags 0 0) ∧
    LFlows ((tr.taint img (i + 1)).reg k .rsp) (img.decl.level d') ∧
    LFlows (tr.taint img (i + 1)).quot (img.decl.level d') ∧
    ∀ d, DomainAt tr img k i d → ∀ w k' a, w < i → StoresSecret tr img w k' a →
      DomainAt tr img k' w d → (CrashBetween tr w i → ∃ x, a ≤ x ∧ x < a + 8 ∧ InDurable img x) →
      ∃ z b, tr.access img z = some b ∧ b.writes = true ∧ b.value = 0 ∧ b.addr = a ∧ SHb tr img w z ∧
        SHb tr img z i ∧
        (∀ th, tr.threadAt i b.thread = some th → ∀ p ∈ th.buf, ¬ (p.addr < a + 8 ∧ a < p.addr + p.bytes.length)) ∧
        ∀ x, a ≤ x → x < a + 8 → InDurable img x →
          ∃ f s' k'' a', z < f ∧ f < i ∧ tr[f]? = some (s', SEv.flushDone k'' a') ∧ a' ≤ x ∧ x < a' + 8 ∧ s'.mem x = 0

/-- Memory limits on S: at every step, the distinct live regions allocated by threads of a domain with a
    limit add up to at most the limit, counted in words of eight bytes as the declaration (and A and B) count. -/
def MemoryWithin : Prop :=
  ∀ i d lim, img.decl.memLimit d = some lim → ∀ cs : List Nat, cs.Nodup →
    (∀ c ∈ cs, ∃ base size label k, Allocates tr img c base size label ∧ tr.thread c = some k ∧
      DomainAt tr img k c d ∧ LiveAt tr img c i) →
    (cs.map fun c => match tr.op img c with
      | some (.alloc _ size ..) => (size + 7) / 8
      | _ => 0).sum ≤ lim

/-- The output at `i` of thread `k` on channel `ch` is a declared release: marked as one, and its context may
    release on the channel. -/
def DeclaredRelease (i k ch : Nat) : Prop :=
  tr.op img i = some .released ∧ ∃ c, tr.ctx img i k = some c ∧ img.decl.release c ch = true

/-- No downward flow on S (labels per run, which a join does not raise for the arm not taken: noninterference, `Secure`,
carries what an implicit flow
    shows): every output that is not a declared release sends data, from its arguments, its control and the memory it
    sends, whose label flows to its
    channel; a declared release too, but for its payload (the memory it sends and its other arguments are no release).
    Every other system call (an
    input, a mapping, the start or the exit of a thread) shows the operating system, the outside, its number, its
    arguments and that it happens at
    all: their label and the control of its thread are zero (as A's question is seen at every level). -/
def NoDownFlow : Prop :=
  (∀ i k ch q v, tr.output img i k ch q v → (¬ DeclaredRelease tr img i k ch → LFlows (tr.outLabel img i k) ch) ∧
    LFlows (tr.releaseLabel img i k) ch) ∧
  ∀ i (s : SState) k n args r ps, tr[i]? = some (s, SEv.call k n args r ps) → (img.io.output n args).isNone →
    LFlows ((tr.taint img i).args k) 0

/-- Every thread that runs belongs to a context: the address it started at names one. -/
def CtxKnown : Prop :=
  ∀ i k t, tr.threadAt i k = some t → ∃ c, img.decl.ctxOf t.entry = some c

/-- Clauses on S: every checked clause holds. -/
def ClausesKept : Prop := ∀ i h, tr.op img i = some (.clause h) → h = true

/-- Order obligations on S: every required point was marked before, in happens-before, in the same start (a
    crash forgets every point reached, as in A and B). -/
def Required : Prop :=
  ∀ i p, tr.op img i = some (.require p) → ∃ j, tr.op img j = some (.mark p) ∧ SHb tr img j i ∧
    ¬ CrashBetween tr j i

/-- Answer provenance on S: a thread acts only on an answer to a question it asked before, in the same start. -/
def AskProvenance : Prop :=
  ∀ i k q v, tr.thread i = some k → tr.op img i = some (.use q v) →
    ∃ j l, j < i ∧ tr.input img j k q l v ∧ ¬ CrashBetween tr j i

/-- Typed memory on S, as A's and B's: every access reads or writes a whole slot of the layout of the live region
    it lies in (eight bytes at an offset the layout lists). -/
def Typed : Prop :=
  ∀ i a, tr.access img i = some a → ∃ c base size label kind purpose ly,
    tr.op img c = some (.alloc base size label kind purpose ly) ∧ base ≤ a.addr ∧ a.addr + 8 ≤ base + size ∧
    LiveAt tr img c i ∧ (a.addr - base, 8) ∈ ly ∧ a.addr % 8 = 0

/-- The guarantees of a run of a compiled program on S, ending in state `s`. -/
structure Guarantees (s : SState) : Prop where
  memSafe : MemSafe tr img
  disjoint : Disjoint tr img
  raceFree : RaceFree tr img
  lockDiscipline : LockDiscipline tr img
  lockExclusive : LockExclusive tr img
  confined : Confined tr img hw
  noLeak : NoLeak tr img s
  erasure : Erasure tr img s
  memoryWithin : MemoryWithin tr img
  noDownFlow : NoDownFlow tr img
  clausesKept : ClausesKept tr img
  required : Required tr img
  askProvenance : AskProvenance tr img
  ctxKnown : CtxKnown tr img
  typed : Typed tr img

end

end Gabbro.Core.S
