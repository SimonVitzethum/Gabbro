module

public import Core.Trusted.Axiomatic.Execution

/- The memory guarantees of machine B, stated over the event graph: spatial and temporal safety of every use of a cell,
disjoint allocations, race freedom in the C11
   sense, answers that are still current, no leak of a handle at the end of a context, confinement of grants and
   joins, the silence of a forced-out context, and erasure. -/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- Event `i` uses the handle `h` of the context `c`: an access, a free, a quarantine, a protect, a cryptographic
operation, a wrap, an erase, a persist, a revoke or a comparison. -/
def Ev.Uses : Ev → Ctx → Handle → Prop
  | .access h e .., c, h' => h' = h ∧ e.ctx = c
  | .devWrite h e, c, h' => h' = h ∧ e.ctx = c
  | .free c h .., c', h' => c' = c ∧ h' = h
  | .quarantine c h shp, c', h' => c' = c ∧ h' = h
  | .protect c h _, c', h' => c' = c ∧ h' = h
  | .crypto c key .., c', h' => c' = c ∧ h' = key
  | .wrap c key _, c', h' => c' = c ∧ h' = key
  | .erase c h, c', h' => c' = c ∧ h' = h
  | .persist c h, c', h' => c' = c ∧ h' = h
  | .revoke c h shp, c', h' => c' = c ∧ h' = h
  | .ctEq c a b _ _ _ _, c', h' => c' = c ∧ (h' = a ∨ h' = b)
  | _, _, _ => False

/-- A word an event reads from memory besides an access: a word a comparison compares, the nonce of a cryptographic
operation, as A's `Step.ReadsMem`. -/
def Ev.ReadsMem : Ev → Nat → Prop
  | .ctEq _ a b _ _ _ _, l => l = a.base ∨ l = b.base
  | .crypto _ _ (some (n, _)) .., l => l = n
  | _, _ => False

/-- A word an event writes to memory besides an access: the destination of a wrap, as A's `Step.WritesMem`. -/
def Ev.WritesMem : Ev → Nat → Prop
  | .wrap _ _ dest, l => l = dest
  | _, _ => False

/-- Spatial safety of accesses: an access lies inside the extent of the cell of its handle, inside the 64-bit address
    word, on bytes hardware accesses at once, the cell was created
    before it, and a write needs the write right and never goes to a cell of code. A
    queued device write is a write (`kind = .write`, as in A) and is checked exactly as a writing access, so incoherent
    DMA is no less checked than coherent. -/
def SpatialAccess (x : Execution) : Prop :=
  (∀ i h e a d, x.event i = some (.access h e a d) →
    (e.kind.writes = true ∨ e.exch.isSome = true → h.write = true) ∧ e.loc < 2 ^ 64 ∧
    ∃ n size owner label kind purpose, x.Created n h.base size h.gen owner label kind purpose ∧
      h.base ≤ e.loc ∧ e.loc < h.base + size ∧ n < i ∧ h.base + size ≤ 2 ^ 64 ∧
      (e.kind.writes = true ∨ e.exch.isSome = true → kind ≠ .code) ∧ e.part.Ok) ∧
  (∀ i h e, x.event i = some (.devWrite h e) →
    e.kind = .write ∧ (e.kind.writes = true → h.write = true) ∧ e.loc < 2 ^ 64 ∧
    ∃ n size owner label kind purpose, x.Created n h.base size h.gen owner label kind purpose ∧
      h.base ≤ e.loc ∧ e.loc < h.base + size ∧ n < i ∧ h.base + size ≤ 2 ^ 64 ∧
      (e.kind.writes = true → kind ≠ .code))

/-- Spatial safety of comparisons: a comparison compares the base words of two cells of positive size created before the
comparison, so neither word lies outside its cell. -/
def SpatialCompare (x : Execution) : Prop :=
  ∀ i c a b dur fa fb told, x.event i = some (.ctEq c a b dur fa fb told) → ∀ h, h = a ∨ h = b →
    ∃ n size owner label kind purpose, x.Created n h.base size h.gen owner label kind purpose ∧ 0 < size ∧ n < i

/-- Spatial safety: accesses and comparisons stay inside the cells of their handles. -/
def Spatial (x : Execution) : Prop := SpatialAccess x ∧ SpatialCompare x

/-- The cell `(base, gen)` is freed by event `f`. -/
def Execution.Frees (x : Execution) (f base gen : Nat) : Prop :=
  ∃ c h d shp, x.event f = some (.free c h d shp) ∧ h.base = base ∧ h.gen = gen

/-- The free `i` gives back the memory of a revoked cell of the handle: once, after the revoke, in the same start (as
    A's `Reclaims`). -/
def Execution.Reclaims (x : Execution) (i : Nat) (h : Handle) : Prop :=
  h.write = true ∧ x.Frees i h.base h.gen ∧ (∀ f, x.Frees f h.base h.gen → f = i) ∧
    ∃ r c h' shp, x.event r = some (.revoke c h' shp) ∧ h'.base = h.base ∧ h'.gen = h.gen ∧ Hb x r i ∧
      ¬ x.CrashBetween r i

/-- The handle names, with the right to write, a cell revoked before `i` in the same start and not freed yet, whose
    words may be erased before its memory is given back (as A's `Reclaims`). -/
def Execution.Revoked (x : Execution) (i : Nat) (h : Handle) : Prop :=
  h.write = true ∧ (∀ f, x.Frees f h.base h.gen → i < f) ∧
    ∃ r c h' shp, x.event r = some (.revoke c h' shp) ∧ h'.base = h.base ∧ h'.gen = h.gen ∧ Hb x r i ∧
      ¬ x.CrashBetween r i

/-- Temporal safety: every handle-using event (other than grant/share, see `Confined`/`SharesConfined`) uses a held
handle of a cell alive there, or frees or erases a revoked cell (`Reclaims`, `Revoked`); a wrap destination and crypto
nonce cell likewise. A
drain lands a pending device write present at its word (the newest one for `drainDev`, the named one for `drainDevTo`):
no drain of an empty queue. The newest queued device write a drain takes: its cell alive at the write, not ended before
the drain, and its handle not lost by the writing context after the write and before the drain without a giving-back in
between (loss need not happen-before the drain; lost-given-back-lost bars it even without a happens-before path, as A's
index-ordered `Usable` recheck bars it; a protect/revoke/free/quarantine between bars it); a read-only handle is never
healed by a protect (protect is loss and, for read-only alone, giving-back, so any such loss bars the drain; in the
package `SpatialAccess` bars a read-only writing device write). A cell is ended at most once and created once. -/
def Temporal (x : Execution) : Prop :=
  (∀ i ev c h, x.event i = some ev → ev.Uses c h → x.Holds c h i ∧ x.LiveAt i h.base h.gen ∨ x.Reclaims i h ∨
    ev = .erase c h ∧ x.Revoked i h) ∧
  (∀ i c key dest, x.event i = some (.wrap c key dest) →
    ∃ hd, x.Holds c hd i ∧ hd.base = dest ∧ hd.write = true ∧ x.LiveAt i hd.base hd.gen) ∧
  (∀ i c key nl v purpose algo dur nf, x.event i = some (.crypto c key (some (nl, v)) purpose algo dur nf) →
    ∃ hn, x.Holds c hn i ∧ hn.base = nl ∧ x.LiveAt i hn.base hn.gen) ∧
  (∀ f g base gen, x.Ends f base gen → x.Ends g base gen → f = g) ∧
  (∀ a b base size1 size2 gen o1 o2 l1 l2 k1 k2 p1 p2,
      x.Created a base size1 gen o1 l1 k1 p1 → x.Created b base size2 gen o2 l2 k2 p2 → a = b) ∧
  (∀ i l w h e, x.event i = some (.drainDev l) → newestDevWriteAt x.event l w i h e →
    x.LiveAt w h.base h.gen ∧ ¬ x.EndedBefore h.base h.gen i ∧
    ¬ ∃ k, Hb x w k ∧ k < i ∧ x.Loses e.ctx h k ∧
      (h.write = false ∨ ∀ g, k ≤ g → g < i → ¬ x.Gives e.ctx h g)) ∧
  (∀ i l, x.event i = some (.drainDev l) → ∃ w h e, newestDevWriteAt x.event l w i h e) ∧
  (∀ i h e v, x.event i = some (.drainDevTo h e v) →
    ∃ w, pendingDevWriteAt x.event e.loc w i h e) ∧
  (∀ i h e v w, x.event i = some (.drainDevTo h e v) →
    pendingDevWriteAt x.event e.loc w i h e →
    x.LiveAt w h.base h.gen ∧ ¬ x.EndedBefore h.base h.gen i ∧
    ¬ ∃ k, Hb x w k ∧ k < i ∧ x.Loses e.ctx h k ∧
      (h.write = false ∨ ∀ g, k ≤ g → g < i → ¬ x.Gives e.ctx h g))

/-- Allocations do not overlap: every created cell has positive size within the address word, and of two
    cells with overlapping extents, one is freed before the other is created, or a crash, which ends every
    cell, lies between them; a quarantined cell is never reused in its start, a revoked one after it is freed. -/
def Disjoint (x : Execution) : Prop :=
  (∀ a b s g o l k p, x.Created a b s g o l k p → 0 < s ∧ b + s ≤ 2 ^ 64) ∧
  ∀ a b b1 s1 g1 o1 l1 k1 p1 b2 s2 g2 o2 l2 k2 p2,
    x.Created a b1 s1 g1 o1 l1 k1 p1 → x.Created b b2 s2 g2 o2 l2 k2 p2 → a ≠ b →
    b1 < b2 + s2 → b2 < b1 + s1 →
    0 < s1 ∧ 0 < s2 ∧ ((∃ f, x.Frees f b1 g1 ∧ Hb x f b) ∨ (∃ f, x.Frees f b2 g2 ∧ Hb x f a) ∨ x.CrashBetween a b ∨
      x.CrashBetween b a)

/-- The context `c` belongs to the running program at event `i`: it is context `0`, or it was spawned before `i` with no
crash since (an outside party is never spawned). -/
def Execution.StartedAt (x : Execution) (c : Ctx) (i : Nat) : Prop :=
  c = 0 ∨ ∃ s c₀ d, x.event s = some (.spawn c₀ c d) ∧ s < i ∧
    ∀ k, s < k → k < i → x.event k ≠ some .crash ∧ x.event k ≠ some .crashWarm

/-- Race freedom: two conflicting accesses of different contexts to a common byte, one of which writes and one of which
is non-atomic, are ordered by happens-before, and so are two atomic ones of contexts of the program that cover different
bytes: no vendor says what a read finds then (an outside party's event stands for the whole word at any value). An
access and the drain that makes another context's queued device write visible at its word are likewise ordered (the
drain is the visibility point of the write; the write itself happens-before its drain, `Sw`), in either order of the two
events. -/
def RaceFree (x : Execution) : Prop :=
  (∀ i j h1 e1 a1 d1 h2 e2 a2 d2, x.event i = some (.access h1 e1 a1 d1) →
    x.event j = some (.access h2 e2 a2 d2) → e1.ctx ≠ e2.ctx → e1.loc = e2.loc →
    (e1.kind.writes = true ∨ e2.kind.writes = true) → e1.part.meets e2.part = true →
    (e1.order.atomic = false ∨ e2.order.atomic = false ∨
      (e1.part ≠ e2.part ∧ x.StartedAt e1.ctx i ∧ x.StartedAt e2.ctx j)) → Hb x i j ∨ Hb x j i) ∧
  (∀ i j h e a d l w h' e', x.event i = some (.access h e a d) → x.event j = some (.drainDev l) →
    e.loc = l → e'.ctx ≠ e.ctx → newestDevWriteAt x.event l w j h' e' → Hb x i j ∨ Hb x j i) ∧
  (∀ i j l w h' e' h e a d, x.event i = some (.drainDev l) → x.event j = some (.access h e a d) →
    e.loc = l → e'.ctx ≠ e.ctx → newestDevWriteAt x.event l w i h' e' → Hb x i j ∨ Hb x j i) ∧
  (∀ i j h e a d h' e' v w, x.event i = some (.access h e a d) →
    x.event j = some (.drainDevTo h' e' v) → e.loc = e'.loc → e'.ctx ≠ e.ctx →
    pendingDevWriteAt x.event e'.loc w j h' e' → Hb x i j ∨ Hb x j i) ∧
  ∀ i j h' e' v w h e a d, x.event i = some (.drainDevTo h' e' v) →
    x.event j = some (.access h e a d) → e.loc = e'.loc → e'.ctx ≠ e.ctx →
    pendingDevWriteAt x.event e'.loc w i h' e' → Hb x i j ∨ Hb x j i

/-- Erasures and the words of comparisons, nonces and wraps are ordered: an access or device write of a context of the
    program through a handle, or the drain of one, and an erasure of its cell are ordered by happens-before, so no
    access of the program sees or leaves half-erased data (an outside party's are not: what it writes is no secret of
    the program, what it reads it was cleared for, and only the revoke after the erasure orders them, as in A); and a
    word a comparison, a nonce or a wrap touches is ordered by happens-before with every access or other such event that
    writes it and with every erasure of its cell, as A's race freedom orders them. -/
def ErasesOrdered (x : Execution) : Prop :=
  (∀ i j h e a d c h', x.event i = some (.access h e a d) → x.event j = some (.erase c h') →
    x.StartedAt e.ctx i → ¬ x.TakenOver e.ctx j → h'.base = h.base → h'.gen = h.gen → Hb x i j ∨ Hb x j i) ∧
  (∀ i j e l h2 e2 a2 d2, x.event i = some e → (e.ReadsMem l ∨ e.WritesMem l) →
    x.event j = some (.access h2 e2 a2 d2) → e2.loc = l → (e2.kind.writes = true ∨ e.WritesMem l) →
    Hb x i j ∨ Hb x j i) ∧
  (∀ i j e e' l, x.event i = some e → x.event j = some e' → e.WritesMem l → (e'.ReadsMem l ∨ e'.WritesMem l) →
    i ≠ j → Hb x i j ∨ Hb x j i) ∧
  (∀ i j e l c h, x.event i = some e → (e.ReadsMem l ∨ e.WritesMem l) → x.event j = some (.erase c h) →
    (∃ a size o lb kd pu, x.Created a h.base size h.gen o lb kd pu ∧ h.base ≤ l ∧ l < h.base + size) →
    Hb x i j ∨ Hb x j i) ∧
  (∀ i j h e c h', x.event i = some (.devWrite h e) → x.event j = some (.erase c h') → x.StartedAt e.ctx i →
    ¬ x.TakenOver e.ctx j → h'.base = h.base → h'.gen = h.gen → Hb x i j ∨ Hb x j i) ∧
  (∀ i j l w h' e' c h, x.event i = some (.drainDev l) → x.event j = some (.erase c h) →
    newestDevWriteAt x.event l w i h' e' → x.StartedAt e'.ctx w → ¬ x.TakenOver e'.ctx j →
    (∃ a size o lb kd pu, x.Created a h.base size h.gen o lb kd pu ∧ h.base ≤ l ∧ l < h.base + size) →
    Hb x i j ∨ Hb x j i) ∧
  ∀ i j h' e' v w c h, x.event i = some (.drainDevTo h' e' v) → x.event j = some (.erase c h) →
    pendingDevWriteAt x.event e'.loc w i h' e' → x.StartedAt e'.ctx w → ¬ x.TakenOver e'.ctx j →
    (∃ a size o lb kd pu, x.Created a h.base size h.gen o lb kd pu ∧ h.base ≤ e'.loc ∧
      e'.loc < h.base + size) →
    Hb x i j ∨ Hb x j i

/-- The answer `a` is the current answer to its question at event `i`: it is an answer that happened before `i`, and no
    other answer to the same question for the same context lies between. -/
def Execution.Current (x : Execution) (a i : Nat) : Prop :=
  ∃ c m, x.event a = some (.recv c m) ∧ Hb x a i ∧ ¬ x.CrashBetween a i ∧
    ∀ b m', x.event b = some (.recv c m') → m'.qid = m.qid → b ≠ a → ¬ (Hb x a b ∧ Hb x b i)

/-- No effect rests on an answer that a newer answer has replaced. -/
def Current (x : Execution) : Prop :=
  (∀ i h e a d, x.event i = some (.access h e (some a) d) → x.Current a i) ∧
  (∀ i c m ch r a, x.event i = some (.send c m ch r (some a)) → x.Current a i) ∧
  (∀ i c d h a shp, x.event i = some (.grant c d h (some a) shp) → x.Current a i)

/-- Every creation of the cell of `h` is by a context of the program at event `i`. -/
def Execution.ByProgram (x : Execution) (h : Handle) (i : Nat) : Prop :=
  ∀ n c' size o lb k pu du ly shp, (x.event n = some (.alloc c' h.base size h.gen o lb k pu du ly shp) ∨
    ∃ content, x.event n = some (.allocFresh c' h.base size h.gen o lb k pu du ly shp content)) → x.StartedAt c' i
/-- The event uses or passes on a handle of the cell at `l`, or reads or writes the cell by its address, as A's
    `Step.Touches`. -/
def Ev.Touches (ev : Ev) (l : Nat) : Prop :=
  (∃ c h, (ev.Uses c h ∨ (∃ d a shp, ev = .grant c d h a shp) ∨ ∃ d shp, ev = .share c d h shp) ∧ h.base = l) ∨
    ev.ReadsMem l ∨ ev.WritesMem l
/-- The context `c` has kept the handle `h` from the event `s` to the event `i`: no event between took it away. -/
def Execution.Keeps (x : Execution) (c : Ctx) (h : Handle) (s i : Nat) : Prop :=
  Hb x s i ∧ ∀ l, Hb x s l → Hb x l i → ¬ x.Loses c h l
/-- The context `c` owes the handle `h` at event `i`: it holds it, and what gave it is `c`'s own creation, a grant or a
share by a context of the program, a protect of a handle `c` owed, or a forced exit by `c` of a context owing it; or
`c` used the cell, one a context of the program created, while holding the handle. A handle an outside party pushes on
`c` is held but not owed until `c` uses it: no program can refuse it or wait for its end. -/
inductive Execution.Owes (x : Execution) : Ctx → Handle → Nat → Prop
  | made {c h s i} : ((∃ size o lb kd pu du ly shp,
        x.event s = some (.alloc c h.base size h.gen o lb kd pu du ly shp)) ∨
      ∃ size o lb kd pu du ly shp w, x.event s = some (.allocFresh c h.base size h.gen o lb kd pu du ly shp w)) →
      h.write = true → x.Keeps c h s i → x.Owes c h i
  | give {c h s i d} : ((∃ a shp, x.event s = some (.grant d c h a shp)) ∨ ∃ shp, x.event s = some (.share d c h shp)) →
      x.StartedAt d s → x.Keeps c h s i → x.Owes c h i
  | protect {c h s i h0 h1 shp} : x.event s = some (.protect c h0 shp) → h0.base = h.base → h0.gen = h.gen →
      h.write = false → x.Owes c h1 s → h1.base = h.base → h1.gen = h.gen → x.Keeps c h s i → x.Owes c h i
  | force {c h s i c' hs shp} : x.event s = some (.preempt c c' hs shp) → c' ≠ c → h ∈ hs → x.Owes c' h s →
      x.Keeps c h s i → x.Owes c h i
  | used {c h g s i ev z st} : x.Gives c h g → x.Keeps c h g i → (g = s ∨ Hb x g s) → Hb x s i →
      x.event s = some ev → ev.ctx = c → ev.Touches h.base → x.cellsAt s h.base = some (z, h.gen, st) →
      x.ByProgram h s → x.Owes c h i

/-- The cell of `h` is the durable cell: its creation has exactly the extent of the declared durable region. -/
def Execution.DurableCell (x : Execution) (h : Handle) : Prop :=
  ∃ a size d label kind purpose, x.durRegion = some (h.base, size) ∧ x.Created a h.base size h.gen d label kind purpose

/-- No leak: when a context ends or changes its domain, every earlier end of a cell whose handle it owes
    happens-before the end (as A's `RaceFree` orders it, with no restriction on the cell's creator), and
    every cell whose handle it owes and that a context of the program created (`StartedAt`: memory an outside
    party provided is its own to take back, as A's `LeakFree` premise `started`) has been ended (a crash loses
    every handle, so this is per start), and it holds no lock and has no outstanding ticket (a crash releases
    every lock and ticket). An end may leave the durable cell in place, as a crash does; a later start recreates it
    (`KeepsAt`). A domain change loses the context's handles as an end does, so it owes the same clauses and the
    durable cell too. When a context is forced out, its handles pass to the context forcing it out (named by the forced
    exit's handle list); the clause checks only that it holds no lock and has no outstanding ticket. -/
def NoLeak (x : Execution) : Prop :=
  (∀ i c h shp, x.event i = some (.endCtx c shp) → x.Owes c h i →
    (∀ f, x.Ends f h.base h.gen → f < i → Hb x f i) ∧
    (x.ByProgram h i ∧ ¬ x.DurableCell h → ∃ f, x.Ends f h.base h.gen ∧ Hb x f i)) ∧
  (∀ i c l r shp, x.event i = some (.endCtx c shp) → (∀ a, x.event a = some (.lockAcquire c l r) → Hb x a i →
        x.CrashBetween a i ∨ ∃ t, Hb x a t ∧ Hb x t i ∧ x.event t = some (.lockRelease c l)) ∧
      ∀ w, x.event w = some (.lockWait c l) → Hb x w i →
        x.CrashBetween w i ∨ ∃ a r', x.event a = some (.lockAcquire c l r') ∧ Hb x w a ∧ Hb x a i) ∧
  (∀ i c d h shp, x.event i = some (.switchDomain c d shp) → x.Owes c h i →
    (∀ f, x.Ends f h.base h.gen → f < i → Hb x f i) ∧
    (x.ByProgram h i → ∃ f, x.Ends f h.base h.gen ∧ Hb x f i)) ∧
  (∀ i c d l r shp, x.event i = some (.switchDomain c d shp) → (∀ a, x.event a = some (.lockAcquire c l r) → Hb x a i →
        x.CrashBetween a i ∨ ∃ t, Hb x a t ∧ Hb x t i ∧ x.event t = some (.lockRelease c l)) ∧
      ∀ w, x.event w = some (.lockWait c l) → Hb x w i →
        x.CrashBetween w i ∨ ∃ a r', x.event a = some (.lockAcquire c l r') ∧ Hb x w a ∧ Hb x a i) ∧
  ∀ i c₀ c hs l r shp, x.event i = some (.preempt c₀ c hs shp) →
      (∀ a, x.event a = some (.lockAcquire c l r) → Hb x a i →
        x.CrashBetween a i ∨ ∃ t, Hb x a t ∧ Hb x t i ∧ x.event t = some (.lockRelease c l)) ∧
      ∀ w, x.event w = some (.lockWait c l) → Hb x w i →
        x.CrashBetween w i ∨ ∃ a r', x.event a = some (.lockAcquire c l r') ∧ Hb x w a ∧ Hb x a i

/-- Confinement: a grant passes only a handle that the granting context holds and whose cell is alive. -/
def Confined (x : Execution) : Prop :=
  ∀ i c d h a shp, x.event i = some (.grant c d h a shp) → x.Holds c h i ∧ x.LiveAt i h.base h.gen

/-- A join is confined to an ended context: every join has an end or a forced exit of the joined context
    before it with no crash between (as A's `confinementAt` join clause and `Runtime.joinEnded`). -/
def JoinEnded (x : Execution) : Prop :=
  ∀ j c c', x.event j = some (.join c c') → ∃ e shp, (x.event e = some (.endCtx c' shp) ∨
    ∃ c₀ hs shp, x.event e = some (.preempt c₀ c' hs shp)) ∧ e < j ∧ ∀ k, e < k →
      k < j → x.event k ≠ some .crash ∧ x.event k ≠ some .crashWarm

/-- Reads-from is real for the reads that name their source: an access that names the event it reads from names a write
    access to a byte of it, or an allocation or erasure that set it to zero, or a fault that set the word, each
    occurring before it and none of them happening after it, and the value it returns is the one written there. A plain
    read (`rf = none`) is not bound by this leg over abstract executions; it is bound by `FaithfulB`, which ties its
    value to the start word (and a named source to that source, coherently). A run that breaks this is still a run of B;
    it violates this guarantee. -/
def ReadsFromReal (x : Execution) : Prop :=
  ∀ j h e a d i, x.event j = some (.access h e a d) → e.rf = some i →
    (∃ h' e' a' d', x.event i = some (.access h' e' a' d') ∧ e'.kind.writes = true ∧ e'.loc = e.loc ∧
      e'.part.meets e.part = true ∧ i < j ∧ ¬ Hb x j i ∧ (e.kind = .read → e.value = e.part.keep e'.value)) ∨
    (x.Zeroes i e.loc ∧ i < j ∧ ¬ Hb x j i ∧ (e.kind = .read → e.value = 0)) ∨
    (∃ v, x.Faults i e.loc v ∧ i < j ∧ ¬ Hb x j i ∧ (e.kind = .read → e.value = e.part.keep v)) ∨
    (∃ l' w h e', x.event i = some (.drainDev l') ∧ l' = e.loc ∧ x.event w = some (.devWrite h e') ∧
      e'.kind.writes = true ∧ e'.loc = e.loc ∧ w < i ∧ i < j ∧ ¬ Hb x j i ∧
      (∀ w' h'' e'', w < w' → w' < i → x.event w' = some (.devWrite h'' e'') →
        e''.kind.writes = true → e''.loc ≠ l' ∨
          ∃ k, w' < k ∧ k < i ∧ (x.event k = some (.drainDev l') ∨ x.event k = some .crash ∨
            (∃ d, x.event k = some (.resetDev d)) ∨
            ∃ v, x.event k = some (.drainDevTo h'' e'' v) ∧
              identAlive x.event l' h'' e'' w' (k + 1) = false)) ∧
      (∀ k, w < k → k < i → x.event k ≠ some (.drainDev l')) ∧
      (∀ k, w < k → k < i → x.event k ≠ some .crash) ∧
      (∀ k, w < k → k < i → ∀ h'' e'' v, x.event k ≠ some (.drainDevTo h'' e'' v) ∨
        ¬(h'' = h ∧ e'' = e') ∨ identAlive x.event l' h e' w (k + 1) = true) ∧
      (e.kind = .read → e.value = e.part.keep e'.value)) ∨
    (∃ h' e' v w, x.event i = some (.drainDevTo h' e' v) ∧ e'.loc = e.loc ∧
      pendingDevWriteAt x.event e.loc w i h' e' ∧ w < i ∧ i < j ∧ ¬ Hb x j i ∧
      (e.kind = .read → e.value = e.part.keep v)) ∨
    (∃ c base size gen owner label kind purpose d ly shp content,
      x.event i = some (.allocFresh c base size gen owner label kind purpose d ly shp content) ∧
      base ≤ e.loc ∧ e.loc < base + size ∧ i < j ∧ ¬ Hb x j i ∧
      (e.kind = .read → e.value = e.part.keep (content e.loc))) ∨
    (x.ResetsAt i e.loc ∧ i < j ∧ ¬ Hb x j i ∧ (e.kind = .read → e.value = 0))

/-- A crash ends the memory of its start, as on S and in A: an event of a program context uses, grants or shares no
    handle to a cell created before a crash that lies between the creation and the event (the durable cell is created
    again after a crash, and keeps its contents); and every cell that overlaps the durable region the text declares
    (`dur`: word address and number of words) is that region and keeps its contents (`KeepsAt`). -/
def CrashScoped (x : Execution) (outside : Ctx → Bool) (dur : Option (Nat × Nat)) : Prop :=
  (∀ i e c h, x.event i = some e → (e.Uses c h ∨ (∃ d a shp, e = .grant c d h a shp) ∨ ∃ d shp, e = .share c d h shp) →
    outside c = false → ∀ a size owner label kind purpose, x.Created a h.base size h.gen owner label kind purpose →
      ¬ x.CrashBetween a i) ∧
  ∀ a base size gen owner label kind purpose b n, x.Created a base size gen owner label kind purpose →
    dur = some (b, n) → base < b + n → b < base + size → base = b ∧ size = n ∧ x.KeepsAt a

end Gabbro.Core.Axiomatic
