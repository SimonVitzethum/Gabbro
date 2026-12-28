module

public import Core.Trusted.Platform.S.Regions

/-
  The guarantees of a run on S, stated on S's trace alone: memory safety and disjoint regions, race freedom,
  lock discipline and mutual exclusion, confinement, leak freedom, memory limits, erasure, flow, clauses,
  order obligations and answer provenance. Regions are the ranges marked allocations hand out inside memory
  the loader or the operating system mapped into the program; a thread holds a region it allocated or was given and has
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

/-- The step at `f` ends the region the allocation at `c` made at `base` and gives its memory back for another region,
    as a `free` on A and B; memory quarantined or revoked is not given back by that. -/
def FreesFrom (c f base : Nat) : Prop :=
  c < f ∧ (tr.op img f = some (.finishRegion base true) ∨ tr.op img f = some (.finishPrivate base)) ∧
    ∀ m s l, c < m → m < f → ¬ Allocates tr img m base s l

/-- The access at `i` writes zero into a region revoked before it and not given back yet, by a thread that held it with
    the right to write at the revoke: it overwrites what a party left there, before the memory is used again (as an
    erasure of a revoked cell on A and B, whose races order it before the free). -/
def Wipes (i : Nat) (a : SAccess) : Prop :=
  a.writes = true ∧ a.value = 0 ∧ a.addr % 8 = 0 ∧ ∃ c base size label r, Allocates tr img c base size label ∧
    base ≤ a.addr ∧ a.addr + 8 ≤ base + size ∧ Mapped tr img c ∧ tr.op img r = some (.revoke base) ∧ SHb tr img r i ∧
    ¬ CrashBetween tr r i ∧ LiveAt tr img c r ∧ HoldsWith tr img a.thread base r true ∧
    ∀ f, FreesFrom tr img c f base → SHb tr img i f

/-- Memory safety on S: every access lies inside a live, mapped region its thread holds, a write one it holds with the
    right to write (as A's and B's write right), or works on a lock in the words of that lock (`OnLock`), or wipes a
    revoked region (`Wipes`); the memory a
    call reads or the operating system stores into likewise
    (neither a key region, kind `1`); a flush flushes a line of a held live region; a new region outside the durable
    region reads zero as every thread of the state sees memory, where no fault hit it in this start (as A's fresh
    cells, and no buffered store of another thread into the fresh range stands past its mapping); every region and
    mapping overlapping the durable region is that region, and its allocations keep kind, domain and a flowing label
    (`CrashScoped` as in A and B); no mapping overlaps one still mapped (`SState.mapped`; a revoke closes a window
    only); an unmap names one whole mapping, not the durable one, in which every region was given back before
    (`FreesFrom`: memory quarantined or revoked may not be mapped again either); a region
    ends only by a holding thread while live, or is given back after a revoke (`Reclaims`), a free one needs the write
    right or comes from the region's creator context; and no step is a trap (a faulting division or split lock ends
    the program, unreachable for accepted programs: the checker decides divisor and alignment). -/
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
  (∀ (j : Nat) (s : SState) k n args r ps a len, tr[j]? = some (s, SEv.call k n args r ps) →
    img.io.maps n args r = some (a, len) → ∀ q ∈ s.mapped, a + len ≤ q.1 ∨ q.1 + q.2 ≤ a) ∧
  (∀ (u : Nat) (s : SState) k n args r ps a len, tr[u]? = some (s, SEv.call k n args r ps) →
    img.io.unmaps n args = some (a, len) → (a, len) ∈ s.mapped ∧
    (∀ b m, img.decl.durable = some (b, m) → a + len ≤ 8 * b ∨ 8 * b + 8 * m ≤ a) ∧
    ∀ c base size label, Allocates tr img c base size label → c ≤ u → ¬ CrashBetween tr c u → base < a + len →
      a < base + size → ∃ f, FreesFrom tr img c f base ∧ SHb tr img f u) ∧
  (∀ (i : Nat) (s : SState) k n args r ps a len b m, tr[i]? = some (s, SEv.call k n args r ps) →
    img.io.maps n args r = some (a, len) →
    img.decl.durable = some (b, m) → a < 8 * b + 8 * m → 8 * b < a + len → a = 8 * b ∧ len = 8 * m) ∧
  (∀ i a, tr.access img i = some a → (∃ c base size label, Allocates tr img c base size label ∧
    base ≤ a.addr ∧ a.addr + 8 ≤ base + size ∧ LiveAt tr img c i ∧ Mapped tr img c ∧
    HoldsWith tr img a.thread base i a.writes) ∨ OnLock tr img i a ∨ Wipes tr img i a) ∧
  (∀ i s k n args r ps a len, tr[i]? = some (s, SEv.call k n args r ps) →
    ∀ w, (img.io.reads n args = some (a, len) ∧ w = false ∨ img.io.fills n args = some (a, len) ∧ w = true) →
    0 < len → ∃ c base size label kind purpose ly, tr.op img c = some (.alloc base size label kind purpose ly) ∧ kind ≠
      1 ∧
      base ≤ a ∧ a + len ≤ base + size ∧ LiveAt tr img c i ∧ Mapped tr img c ∧ HoldsWith tr img k base i w) ∧
  (∀ i (s : SState) k a, tr[i]? = some (s, SEv.flush k a) → ∃ c base size label, Allocates tr img c base size label ∧
    base ≤ a ∧ a < base + size ∧ LiveAt tr img c i ∧ HoldsAt tr img k base i) ∧
  (∀ f k b, tr.thread f = some k → EndsRegion tr img f b → Reclaims tr img f b ∨ HoldsAt tr img k b f ∧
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

/-- Disjoint regions on S: every region has a size of whole words above zero (so its base names it alone) and no word
    of a lock, two regions live at one step that overlap are one allocation, and memory of a region is allocated again
    only where the region was freed before, in happens-before, or a crash ended it, as on A and B: so two threads never
    hold one word as their own, whether or not they ever synchronise. -/
def Disjoint : Prop :=
  (∀ c b s l, Allocates tr img c b s l → (0 < s ∧ s % 8 = 0 ∧ b % 8 = 0) ∧
    ∀ q ∈ img.decl.locks, b + s ≤ q.2.1 ∨ q.2.1 + q.2.2 ≤ b) ∧
  (∀ c b s l k p ly, tr.op img c = some (.alloc b s l k p ly) → ∀ o ∈ ly, o.2 = 8) ∧
  (∀ i c c' b s l b' s' l', LiveAt tr img c i → LiveAt tr img c' i → Allocates tr img c b s l →
    Allocates tr img c' b' s' l' → b < b' + s' → b' < b + s → c = c') ∧
  ∀ c c' b s l b' s' l', c < c' → Allocates tr img c b s l → Allocates tr img c' b' s' l' → b < b' + s' →
    b' < b + s → CrashBetween tr c c' ∨ ∃ f, FreesFrom tr img c f b ∧ SHb tr img f c'

/-- Race freedom on S over every memory access (`STrace.touches`: instructions, system calls, drained buffered stores,
    outside parties): two accesses by different actors to a common byte, one of them writing, are ordered by
    happens-before unless both are atomic and either one is an outside party's (a device writes bytes of a word the
    program accesses atomically) or both are atomic accesses of the same word. -/
def RaceFree : Prop :=
  ∀ i j x y b, x ∈ tr.touches img i → y ∈ tr.touches img j → (x.who, x.outside) ≠ (y.who, y.outside) →
    x.addr ≤ b ∧ b < x.addr + x.len → y.addr ≤ b ∧ b < y.addr + y.len → (x.writes = true ∨ y.writes = true) →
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

/-- The last allocation at `base` before step `i`, the one at `c`, is private memory of the image. -/
def PrivateAt (c base i : Nat) : Prop :=
  (∃ s l p ly, tr.op img c = some (.alloc base s l privateKind p ly)) ∧ c < i ∧
    ∀ m s l, c < m → m < i → ¬ Allocates tr img m base s l

/-- Private memory stays the image's own: it is never durable, never given to another context or a party, never made
    read-only, and ends only as private memory, which nothing else does; so no context but its thread's (or the one that
    forces that thread out and ends it) holds it, and an exit or a domain switch finds it ended (`NoLeak`), its secrets
    overwritten (`Erasure`). It counts against the memory limit, as every region. -/
def PrivateKept : Prop :=
  (∀ c base s l p ly b n, tr.op img c = some (.alloc base s l privateKind p ly) → img.decl.durable = some (b, n) →
    base + s ≤ 8 * b ∨ 8 * (b + n) ≤ base) ∧
  (∀ i base, tr.op img i = some (.finishPrivate base) → ∃ c, PrivateAt tr img c base i) ∧
  ∀ i c base, PrivateAt tr img c base i → (∀ to keep w, tr.op img i ≠ some (.give to base keep w)) ∧
    tr.op img i ≠ some (.protect base) ∧ tr.op img i ≠ some (.revoke base) ∧
    ∀ r, tr.op img i ≠ some (.finishRegion base r)

/-- Confinement on S: a give passes a live region the giving thread holds, the right to write only when it holds that
    right itself (as in A and B, where a protect only ever clears the write right); a region given to an outside party
    or a device carries a label within the party's (`SDecl.partyLabel`), and the give is the host's grant of exactly
    that region with that right, and the region fills whole pages of 4 KiB (the host maps whole pages, `WindowOpen`,
    so no other data shares a page the party reaches, as in A and B), none of them durable; every grant the host sees
    is such a give; no region ends while a window onto it is open; a region given to a context of the image goes to
    one that runs (a thread of it that has not exited), as in A and B, so no give parks a region where no exit checks
    it (a window handed on inside the host, `giveWin`, is the parties' act, not the program's: it opens nothing the
    giver has not, and `Secure` sees what its receiver reads); and a stop forces out only a thread that a thread of
    the stopping thread's context started in the same start (as A forces out only a context the forcing one spawned);
    private memory of the image stays its own (`PrivateKept`). -/
def Confined : Prop :=
  PrivateKept tr img ∧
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
    through the pending-stop window). An exit or a trap may leave the durable region in place, as a crash does, but an
    end of it by another thread happens before the exit, as over A and B. A
    domain switch drops the thread's regions (`LosesAt`), so it owes the same and the durable region too. A
    thread that ends in any way, is stopped by another or switches its domain holds no lock, as in A and B. -/
def NoLeak (s : SState) : Prop :=
  (∀ i k base, ((tr.ends i k ∨ tr.endsEnd s i k) ∧ (tr.thread i = some k ∨ ∃ s kt, tr[i]? = some (s, SEv.trap kt)) ∨
      ∃ d, tr.thread i = some k ∧ tr.op img i = some (.switchDomain d)) → HoldsAt tr img k base i →
    ∃ c s l, Allocates tr img c base s l ∧ c < i ∧ (∀ m s' l', c < m → m < i → ¬ Allocates tr img m base s' l') ∧
      ((∃ f, c < f ∧ EndsRegion tr img f base ∧ SHb tr img f i) ∨
        (∀ d, tr.op img i ≠ some (.switchDomain d)) ∧
          (∀ f, c < f → f < i → EndsRegion tr img f base → SHb tr img f i) ∧
          ∃ b n, img.decl.durable = some (b, n) ∧ base = 8 * b ∧ s = 8 * n)) ∧
  ∀ i k, (tr.ends i k ∨ tr.endsEnd s i k ∨ tr.stops img i k ∨
      ∃ d, tr.thread i = some k ∧ tr.op img i = some (.switchDomain d)) →
    ∀ l j rank, ¬ HoldsLock tr img k l i j rank

/-- The step at `w` stores secret data (a label above zero) into the
    word at `a` for thread `k`: an instruction of `k` that writes it, or a system call of `k` whose operating system
    stores data of a secret label there (an answer, or what it computed from secret arguments or memory). -/
def StoresSecret (w k a : Nat) : Prop :=
  (∃ acc, tr.access img w = some acc ∧ acc.writes = true ∧ acc.thread = k ∧ acc.addr = a ∧
    0 < tr.writeLabel img w) ∨
  ∃ s n args r ps p, tr[w]? = some (s, SEv.call k n args r ps) ∧
    0 < ((tr.taint img (w + 1)).buf k).getLastD 0 ∧ p ∈ ps ∧ p.addr ≤ a ∧ a < p.addr + p.bytes.length ∧
      (a - p.addr) % 8 = 0

/-- The byte `a` lies in the durable region the text declares (words of eight bytes). -/
def InDurable (a : Nat) : Prop := ∃ b n, img.decl.durable = some (b, n) ∧ 8 * b ≤ a ∧ a < 8 * b + 8 * n

/-- Thread `k` runs at step `i` in domain `d`, by index: alive, under no pending stop, and in the domain. -/
def RunsIn (k d i : Nat) : Prop :=
  (∃ s e t, tr[i]? = some (s, e) ∧ s.threads k = some t ∧ t.done = false ∧ k ∉ s.stopping.map Prod.fst) ∧
    DomainAt tr img k i d

/-- The word at `a` stays at step `i` in the domain `d` that thread `k` leaves there: another running thread of the
  domain
    holds a live region with it, by index as on A and B (the two need not synchronise). -/
def StaysInDomain (k d a i : Nat) : Prop :=
  ∃ j c base size label, j ≠ k ∧ RunsIn tr img j d i ∧ Allocates tr img c base size label ∧ c < i ∧
    ¬ CrashBetween tr c i ∧ (∀ f, c < f → f < i → ¬ EndsRegion tr img f base) ∧ base ≤ a ∧ a + 8 ≤ base + size ∧
    HoldsBy tr img (· < ·) j base i false

/-- The word at `a` lies at step `i` in the durable region of the domain `d`, left in place: a thread of `d` allocated
    the region the text declares durable, and in this start, live, while no thread holds it and no give of it went to a
    context without a thread (a party outside, or one not started yet), or a crash ended it and no start allocated it
    again since; by index as on A and B. -/
def LeftDurable (d a i : Nat) : Prop :=
  ∃ c k b n label, Allocates tr img c (8 * b) (8 * n) label ∧ tr.thread c = some k ∧ DomainAt tr img k c d ∧ c < i ∧
    img.decl.durable = some (b, n) ∧ 8 * b ≤ a ∧ a + 8 ≤ 8 * b + 8 * n ∧
    ((¬ CrashBetween tr c i ∧ (∀ f, c < f → f < i → ¬ EndsRegion tr img f (8 * b)) ∧
        (∀ j, ¬ HoldsBy tr img (· < ·) j (8 * b) i false) ∧
        ∀ g keep c' w, c < g → g < i → tr.op img g = some (.give c' (8 * b) keep w) → ∃ j, tr.ctx img g j = some c') ∨
      (CrashBetween tr c i ∧ ∀ c' size l, c < c' → c' < i → ¬ Allocates tr img c' (8 * b) size l))

/-- The domain `d` answers at step `i` for the secret thread `k` stored at `w` into the word at `a`: the domain of `k`
    in the same start; after a crash the domain of the thread that made, last before the last crash, a region over the
    word, whoever stored, as on A and B. -/
def AnswersFor (k w a d i : Nat) : Prop :=
  (¬ CrashBetween tr w i ∧ DomainAt tr img k w d) ∨
  ∃ c s n j base size label, (tr[c]? = some (s, SEv.crash) ∨ tr[c]? = some (s, SEv.crashWarm)) ∧ w < c ∧ c < i ∧
    ¬ CrashBetween tr c i ∧ Allocates tr img n base size label ∧ n < c ∧ base ≤ a ∧ a < base + size ∧
    tr.thread n = some j ∧ DomainAt tr img j n d ∧
    ∀ m b' s' l', n < m → m < c → Allocates tr img m b' s' l' → ¬ (b' ≤ a ∧ a < b' + s')

/-- Where the word at `a` lies in the durable region, the zero stored at `z` is durable before step `i`. -/
def ZeroDurable (z a i : Nat) : Prop :=
  ∀ x, a ≤ x → x < a + 8 → InDurable img x →
    ∃ f s' k'' a', z < f ∧ f < i ∧ tr[f]? = some (s', SEv.flushDone k'' a') ∧ a' ≤ x ∧ x < a' + 8 ∧ s'.mem x = 0

/-- Erasure on S. When a region ends, private memory included, every secret word stored in it since its allocation, and
    in the durable region ever, was
    overwritten with zero before the end, in happens-before, as A and B ask at every end of a cell: what the program
    unmaps, maps again or leaves to the host at its exit holds none; and before a region of a label above zero gives its
    memory back, what an outside party wrote into it is overwritten too. A store that itself writes zero is its own
    overwrite, however secret the control it stands under; a run in which it writes another value owes one. When a
    thread exits by its own call, its registers and flags hold no secret (the quotient is shared by the threads:
    `Secure` compares what is sampled of it).
    At a domain leaving (buffer empty; after it, or in final state `s` at the trace's end, registers but
    `rsp` zero, flags dataless, `rsp`/quotient taints within the new level; secret words stored before that stay with
    no other thread of the domain, and not in the durable region nobody holds (`LeftDurable`), overwritten with zero
    in happens-before, or by a thread that still runs in the domain and leaves it later, durably where applicable) and
    at a trap ending every thread (likewise registers but `rsp`, flags, the trapping thread's buffer and the `rsp` and
    quotient taints at level zero, in `s` at the trace's end; a trap keeps foreign buffers, which stay sampleable
    until drained, so by the end state every buffer is drained and every secret word stored before the trap outside
    the durable region, which a trap leaves as a crash does, reads zero). -/
def Erasure (s : SState) : Prop :=
  (∀ f base c size label, EndsRegion tr img f base → Allocates tr img c base size label → c < f →
    (∀ m s' l', c < m → m < f → ¬ Allocates tr img m base s' l') → ∀ w k a, w < f → StoresSecret tr img w k a →
      c < w ∨ InDurable img a → base ≤ a → a < base + size → ∃ z b, tr.access img z = some b ∧ b.writes = true ∧
        b.value = 0 ∧ b.addr = a ∧ (z = w ∨ SHb tr img w z) ∧ SHb tr img z f ∧ ZeroDurable tr img z a f) ∧
  (∀ f base c size label, tr.op img f = some (.finishRegion base true) → Allocates tr img c base size label → c < f →
    (∀ m s' l', c < m → m < f → ¬ Allocates tr img m base s' l') → 0 < label →
    ∀ w st party a v, tr[w]? = some (st, SEv.outside party a v) → c < w → w < f → base ≤ a → a < base + size →
      ∃ z b, tr.access img z = some b ∧ b.writes = true ∧ b.value = 0 ∧ b.addr ≤ a ∧ a < b.addr + 8 ∧ w < z ∧
        SHb tr img z f) ∧
  (∀ (i : Nat) (st : SState) k n args r ps, tr[i]? = some (st, SEv.call k n args r ps) →
    tr.ends i k ∨ tr.endsEnd s i k →
    (∀ q, (tr.taint img i).reg k q % 2 ^ 64 = 0) ∧ (tr.taint img i).flag k % 2 ^ 64 = 0) ∧
  (∀ i k kt st, tr[i]? = some (st, SEv.trap kt) →
    (∀ t, tr.threadAt (i + 1) k = some t → (∀ r, r ≠ .rsp → t.reg r = 0) ∧ t.flags = cmpFlags 0 0 ∧ (k = kt → t.buf =
      [])) ∧
    (∀ t, i + 1 = tr.length → s.threads k = some t → (∀ r, r ≠ .rsp → t.reg r = 0) ∧ t.flags = cmpFlags 0 0 ∧ (k = kt →
      t.buf = [])) ∧
    (∀ j t, s.threads j = some t → t.buf = []) ∧
    (∀ w k' a, w < i → StoresSecret tr img w k' a → ∀ x, a ≤ x → x < a + 8 → ¬ InDurable img x →
      s.mem x = 0) ∧
    LFlows ((tr.taint img (i + 1)).reg k .rsp) 0 ∧ LFlows (tr.taint img (i + 1)).quot 0) ∧
  ∀ i k d', tr.thread i = some k → tr.op img i = some (.switchDomain d') →
    (∀ t, tr.threadAt i k = some t → t.buf = []) ∧
    (∀ t, tr.threadAt (i + 1) k = some t → (∀ r, r ≠ .rsp → t.reg r = 0) ∧ t.flags = cmpFlags 0 0) ∧
    (∀ t, i + 1 = tr.length → s.threads k = some t → (∀ r, r ≠ .rsp → t.reg r = 0) ∧ t.flags = cmpFlags 0 0) ∧
    LFlows ((tr.taint img (i + 1)).reg k .rsp) (img.decl.level d') ∧
    LFlows (tr.taint img (i + 1)).quot (img.decl.level d') ∧
    ∀ d, DomainAt tr img k i d → ∀ w k' a, w < i → StoresSecret tr img w k' a →
      AnswersFor tr img k' w a d i → ¬ StaysInDomain tr img k d a i → ¬ LeftDurable tr img d a i →
      (CrashBetween tr w i → ∃ x, a ≤ x ∧ x < a + 8 ∧ InDurable img x) →
      ∃ z b, tr.access img z = some b ∧ b.writes = true ∧ b.value = 0 ∧ b.addr = a ∧
        (z = w ∨ SHb tr img w z) ∧
        (z < i ∧ RunsIn tr img b.thread d i ∨ SHb tr img z i ∧
          ∀ th, tr.threadAt i b.thread = some th → ∀ p ∈ th.buf, ¬ (p.addr < a + 8 ∧ a < p.addr + p.bytes.length)) ∧
        ZeroDurable tr img z a i

/-- The range `[a, a + len)` the call at `j` mapped is still the program's at `i`: no crash came between, and no call
    asked the host to take it back. What the host keeps mapped after it was asked is the host's. -/
def HeldMap (j i a len : Nat) : Prop :=
  (∃ s k n args r ps, tr[j]? = some (s, SEv.call k n args r ps) ∧ img.io.maps n args r = some (a, len)) ∧
  j < i ∧ ¬ CrashBetween tr j i ∧
  ∀ u s k n args r ps, j < u → u < i → tr[u]? = some (s, SEv.call k n args r ps) →
    img.io.unmaps n args ≠ some (a, len)

/-- The words of the pages the image is loaded with, which belong to the domain of its first context. -/
def loadedWords (d : Nat) : Nat :=
  if img.decl.domain0 0 = d then (img.loaded.map fun r => img.io.mappedWords r.2).sum else 0

/-- Memory limits on S, in words of eight bytes as the declaration (and A and B) count. At every step, the distinct live
    regions allocated by threads of a domain with a limit add up to at most the limit; and so do the pages the host has
    given away for it, those the image is loaded with and those the calls of its threads mapped, whatever the image
    marks: memory that is mapped and not marked, not taken back after its region ended, or taken and then reported as
    refused counts like any other, and from the moment of the call. -/
def MemoryWithin : Prop :=
  (∀ i d lim, img.decl.memLimit d = some lim → ∀ ms : List (Nat × Nat × Nat), ms.Nodup →
    (∀ m ∈ ms, HeldMap tr img m.1 i m.2.1 m.2.2 ∧ ∃ k, tr.thread m.1 = some k ∧ DomainAt tr img k m.1 d) →
    loadedWords img d + (ms.map fun m => img.io.mappedWords m.2.2).sum ≤ lim) ∧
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
    carries what an implicit flow shows): every output that is not a declared release sends data, from its arguments,
    its control and the memory it sends, whose label flows to its channel's level; a declared release too, but for its
    payload (the memory it sends and its other arguments are no release). Every other system call (an input, a mapping,
    the start or the exit of a thread) shows the operating system, the outside, its number, its arguments and that it
    happens at all: their label and the control of its thread are zero (as A's question is seen at every level). A
    secret of the program in an address or a branch is judged by `Secure`. The outcome of an exchange, its flags, has
    the label zero, as over A and B. -/
def FlowsWithin : Prop :=
  (∀ i k ch q v, tr.output img i k ch q v → (¬ DeclaredRelease tr img i k ch → LFlows (tr.outLabel img i k)
    (img.decl.channelLevel ch)) ∧ LFlows (tr.releaseLabel img i k) (img.decl.channelLevel ch)) ∧
  (∀ i (s : SState) k n args r ps, tr[i]? = some (s, SEv.call k n args r ps) → (img.io.output n args).isNone →
    LFlows ((tr.taint img i).args k) 0) ∧
  ∀ i (s : SState) k rip m r, tr[i]? = some (s, SEv.exec k rip) → img.code rip = some (.locked .cmpxchg m r) →
    LFlows ((tr.taint img (i + 1)).flag k) 0

/-- Every thread, wherever it stands, and every way on from a keyed hash, a transient one too, clears first what a
    loader, a crash or the key left in a register or the flags (`SImage.ClearsFirst`): both runs `Secure` compares hold
    the same leftovers, so it does not see them. -/
def ClearedFirst : Prop :=
  (∀ i k t, tr.threadAt i k = some t → img.ClearsFirst ((tr.taint img i).reg k) ((tr.taint img i).flag k) t.rip) ∧
  ∀ rip d k a, img.code rip = some (.mac d k a) →
    img.ClearsFirst (fun q => if q ≠ d ∧ (q = .rcx ∨ q = .r11) then 1 <<< 64 else 0) (1 <<< 64) (rip + 1)

/-- No downward flow on S: what the program shows flows to those who see it, and no leftover reaches an instruction. -/
def NoDownFlow : Prop := FlowsWithin tr img ∧ ClearedFirst tr img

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
    it lies in (eight bytes at an offset the layout lists), or a word of a lock (`OnLock`), or wipes a revoked region
    (`Wipes`). -/
def Typed : Prop :=
  ∀ i a, tr.access img i = some a → (∃ c base size label kind purpose ly,
    tr.op img c = some (.alloc base size label kind purpose ly) ∧ base ≤ a.addr ∧ a.addr + 8 ≤ base + size ∧
    LiveAt tr img c i ∧ (a.addr - base, 8) ∈ ly ∧ a.addr % 8 = 0) ∨ OnLock tr img i a ∨ Wipes tr img i a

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
