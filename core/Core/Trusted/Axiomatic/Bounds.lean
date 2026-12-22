module

public import Core.Trusted.Platform.Hardware
public import Core.Trusted.Axiomatic.Execution

/- Further guarantees of machine B stated over the event graph alone: memory limits (at every event, the cells a domain
  owns that are alive there take together at most the domain's declared limit), labels of stored data (no write stores
  data above the label of its cell), outside clearance (no handle granted to an outside party names a cell above the
  party's clearance), shares kept to their parties, hold limits of locks, declared clauses kept, and typed access. -/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The size of the cell created by event `a` (an `alloc` or an `allocFresh`), or zero when `a`
    creates none. -/
def Execution.allocSize (x : Execution) (a : Nat) : Nat :=
  match x.event a with
  | some (.alloc _ _ size _ _ _ _ _ _ _ _) => size
  | some (.allocFresh _ _ size _ _ _ _ _ _ _ _ _) => size
  | _ => 0

/-- Memory limits: at every event `i`, every duplicate-free list of creation events (`alloc` or
    `allocFresh`, as `Created` counts both) of cells owned by a domain with a declared limit, made
    since the machine last started and alive at `i` (the creation event itself counts, as in A, where
    the bound is read in the state after the step), has sizes summing to at most that limit (a crash
    restarts the machine, so each start has the whole limit). -/
def MemoryWithin (x : Execution) (limit : Nat → Option Nat) : Prop :=
  ∀ i d lim, limit d = some lim → ∀ cs : List Nat, cs.Nodup →
    (∀ a ∈ cs, ∃ c base size gen label kind purpose dur ly shp,
      ((x.event a = some (.alloc c base size gen d label kind purpose dur ly shp)) ∨
        ∃ content, x.event a = some (.allocFresh c base size gen d label kind purpose dur ly shp content)) ∧
      x.DomainAt c a d ∧ (x.LiveAt i base gen ∨ a = i) ∧ ¬ x.CrashBetween a i) →
    (cs.map x.allocSize).sum ≤ lim

/-- `lb` is the label of the cell of handle `h` at index `i`: its creation label when that creation is
    the current version at `i` (the recorded cell at its base then has its generation and is not freed),
    else top (`1 <<< 64`), as on A (`cellLabel`). Only a creation before `i` counts. The label is functional
    where `(base, gen)` is created at most once (`Runtime.freshGen`): a stale/freed/empty handle names no
    current cell of its generation, so what it touches is labelled as by nothing known, never by another
    generation's cell at the same base. -/
def Execution.CellLabel (x : Execution) (i : Nat) (h : Handle) (lb : Nat) : Prop :=
  (∃ a size owner kind purpose st, a < i ∧ x.Created a h.base size h.gen owner lb kind purpose ∧
    x.cellsAt i h.base = some (size, h.gen, st) ∧ st ≠ CellState.freed) ∨
  ((∀ a size owner l kind purpose st, ¬ (a < i ∧ x.Created a h.base size h.gen owner l kind purpose ∧
    x.cellsAt i h.base = some (size, h.gen, st) ∧ st ≠ CellState.freed)) ∧ lb = 1 <<< 64)

/-- No write stores data of a higher label than the label of its cell; a queued device write is a
    write for this leg exactly as a coherent one. -/
def StoresWithinLabel (x : Execution) : Prop :=
  (∀ i h e a d, x.event i = some (.access h e a d) → e.kind.writes = true → ∀ lb, x.CellLabel i h lb →
    Flows e.label lb) ∧
  ∀ i h e, x.event i = some (.devWrite h e) → e.kind.writes = true → ∀ lb, x.CellLabel i h lb → Flows e.label lb

/-- No cell reaches an outside party above its clearance through a grant or a share of the program (what an outside
party passes on is its own act, seen by `NoninterferentAt`), no key cell reaches one so at all (a key leaves only by
    wrap), and every cell that reaches one so fills its pages, as in A (a device recipient is judged by the level of its
    current domain at the event, by index as A's `dom`); and a grant or share by a context of
    the program to one of the program goes to
    one that runs: `0` or one spawned before
    with no crash since, and neither ended nor forced out since its last crash; and no context spawns an outside party
    (so none forces one out), as in A: forcing out
    a guest never stops a bus master. -/
def OutsideCleared (x : Execution) (hw : Hw) (outside : Ctx → Bool) (clearance : Ctx → Nat)
    (device : Ctx → Bool := fun _ => false) (level : Nat → Nat := fun _ => 0) : Prop :=
  (∀ i c d h, ((∃ a shp, x.event i = some (.grant c d h a shp)) ∨ ∃ shp, x.event i = some (.share c d h shp)) →
    outside c = false → (outside d = true ∨ device d = true) →
      (∃ a size owner l k purpose, x.Created a h.base size h.gen owner l k purpose) ∧
      (∀ lb, x.CellLabel i h lb → (outside d = true → Flows lb (clearance d)) ∧
        (outside d = false → Flows lb (level (x.domainAtIdx d i)))) ∧
      (∀ a size owner l purpose, ¬ x.Created a h.base size h.gen owner l .key purpose) ∧
      ∀ a size owner l k purpose, x.Created a h.base size h.gen owner l k purpose →
        h.base % hw.pageWords = 0 ∧ size % hw.pageWords = 0) ∧
  (∀ i c d h a shp, x.event i = some (.grant c d h a shp) → outside c = false → outside d = false →
    (d = 0 ∨ ∃ s c₀ dm, x.event s = some (.spawn c₀ d dm) ∧ s < i ∧ ∀ k,
      s < k → k < i → x.event k ≠ some .crash ∧ x.event k ≠ some .crashWarm) ∧
    ∀ e shp, e < i → (x.event e = some (.endCtx d shp) ∨ ∃ c₀ hs shp, x.event e = some (.preempt c₀ d hs shp)) →
      ∃ k, e ≤ k ∧ k < i ∧ (x.event k = some .crash ∨ x.event k = some .crashWarm)) ∧
  (∀ i c d h shp, x.event i = some (.share c d h shp) → outside c = false → outside d = false →
    (d = 0 ∨ ∃ s c₀ dm, x.event s = some (.spawn c₀ d dm) ∧ s < i ∧
      ∀ k, s < k → k < i → x.event k ≠ some .crash ∧ x.event k ≠ some .crashWarm) ∧
    ∀ e shp, e < i → (x.event e = some (.endCtx d shp) ∨ ∃ c₀ hs shp, x.event e = some (.preempt c₀ d hs shp)) →
      ∃ k, e ≤ k ∧ k < i ∧ (x.event k = some .crash ∨ x.event k = some .crashWarm)) ∧
  ∀ i c c' d, x.event i = some (.spawn c c' d) → outside c' = false

/-- A share passes only a handle the sharing context holds, of a cell alive there. -/
def SharesConfined (x : Execution) : Prop :=
  ∀ i c d h shp, x.event i = some (.share c d h shp) → x.Holds c h i ∧ x.LiveAt i h.base h.gen

/-- The duration of the event at `k`, or zero. -/
def Execution.durAt (x : Execution) (k : Nat) : Nat := (x.event k).elim 0 Ev.duration

/-- Hold-time limits, measured as in A in the domain of the holder: while a context holds a lock it acquired at `i`, the
events that contexts of its domain perform
    after `i` and before the lock is released take together at most the lock's declared limit; and the holder does not
    switch domain while it holds the lock (else
    the time it holds it in another domain would count nowhere). -/
def HoldWithin (x : Execution) (holdLimit : Nat → Option Nat) : Prop :=
  ∀ i c l rank lim, x.event i = some (.lockAcquire c l rank) → holdLimit l = some lim →
    (∀ ks : List Nat, ks.Nodup →
      (∀ k ∈ ks, (∃ e dm, x.event k = some e ∧ x.DomainAt c i dm ∧ x.DomainAt e.ctx k dm) ∧ i < k ∧
        ¬ x.CrashBetween i k ∧ ∀ j, i < j → j < k → x.event j ≠ some (.lockRelease c l)) →
      (ks.map fun k => (x.event k).elim 0 Ev.archDuration).sum ≤ lim) ∧
    ∀ j d shp, i < j → x.event j = some (.switchDomain c d shp) → ¬ x.CrashBetween i j →
      (∀ t, i < t → t < j → x.event t ≠ some (.lockRelease c l)) → False

/-- Every declared clause holds where it is reached. -/
def ClausesKept (x : Execution) : Prop :=
  ∀ i c holds, x.event i = some (.clause c holds) → holds = true

/-- Typed memory: every access goes, at an offset at/above its cell's base, to a slot the layout of the
    cell created before the access declares with exactly the access's type and width, positive, ending
    inside the cell, as A's memory safety requires, and no write to a code cell; a free (whole-cell
    overwrite) goes through a write-right handle or by the cell's creator (allocation before it, no crash
    between, every end at/after it), an erase with write right, as in A; an allocation lies apart from the
    durable region or is exactly it; a queued device write is typed exactly as an access; every allocation's
    layout is well formed (`LayoutOk`, as A's `memorySafeAt`). -/
def Typed (x : Execution) : Prop :=
  (∀ i h e a d, x.event i = some (.access h e a d) →
    ∃ n c size owner label kind purpose dur ly shp,
      (x.event n = some (.alloc c h.base size h.gen owner label kind purpose dur ly shp) ∨
        ∃ content, x.event n = some (.allocFresh c h.base size h.gen owner label kind purpose dur ly shp content)) ∧
          n < i ∧ h.base ≤ e.loc ∧
        ly (e.loc - h.base) = some (e.ty, e.width) ∧ 0 < e.width ∧ e.loc - h.base + e.width ≤ size ∧
        (e.kind.writes = true → kind ≠ .code)) ∧
  (∀ i c h d shp, x.event i = some (.free c h d shp) → h.write = true ∨
    ∃ a size owner label kind purpose dur ly shp,
      (x.event a = some (.alloc c h.base size h.gen owner label kind purpose dur ly shp) ∨
        ∃ content, x.event a = some (.allocFresh c h.base size h.gen owner label kind purpose dur ly shp content)) ∧
      Hb x a i ∧ ¬ x.CrashBetween a i ∧
      (∀ f, x.Ends f h.base h.gen → f = i ∨ Hb x i f)) ∧
  (∀ i c h, x.event i = some (.erase c h) → h.write = true) ∧
  (∀ i c base size gen owner label kind purpose dur ly shp,
    x.event i = some (.alloc c base size gen owner label kind purpose dur ly shp) → ∀ b n, x.durRegion = some (b, n) →
      base + size ≤ b ∨ b + n ≤ base ∨ (base = b ∧ size = n)) ∧
  (∀ i c base size gen owner label kind purpose dur ly shp content,
    x.event i = some (.allocFresh c base size gen owner label kind purpose dur ly shp content) → ∀ b n,
      x.durRegion = some (b, n) →
      base + size ≤ b ∨ b + n ≤ base ∨ (base = b ∧ size = n)) ∧
    /- An undeclared access (row 24), a copy out of memory (row 25) and a physical observation
      (row 26) go through no handle of a live cell with a declared layout: never typed. They
      occur only on hardware without the row, which no accepted text selects. -/
  (∀ i l v, x.event i = some (.undRead l v) → False) ∧
  (∀ i l v, x.event i = some (.undWrite l v) → False) ∧
  (∀ i c pc r v h npc, x.event i = some (.undSet c pc r v h npc) → False) ∧
  (∀ i c r v, x.event i = some (.undRegRead c r v) → False) ∧
  (∀ i vp ps sz, x.event i = some (.aliasPage vp ps sz) → False) ∧
  (∀ i h e a d, x.event i = some (.access h e a d) → ∀ j vp ps sz,
    x.event j = some (.aliasPage vp ps sz) → j < i → vp ≠ ps → vp ≤ e.loc → e.loc < vp + sz → False) ∧
  (∀ i h e, x.event i = some (.devWrite h e) → ∀ j vp ps sz,
    x.event j = some (.aliasPage vp ps sz) → j < i → vp ≠ ps → vp ≤ e.loc → e.loc < vp + sz → False) ∧
  (∀ i l, x.event i = some (.drainDev l) → ∀ j vp ps sz,
    x.event j = some (.aliasPage vp ps sz) → j < i → vp ≠ ps → vp ≤ l → l < vp + sz → False) ∧
  (∀ i h e v, x.event i = some (.drainDevTo h e v) → ∀ j vp ps sz,
    x.event j = some (.aliasPage vp ps sz) → j < i → vp ≠ ps → vp ≤ e.loc → e.loc < vp + sz → False) ∧
  (∀ i l v, x.event i = some (.copyOut l v) → False) ∧
  (∀ i l v, x.event i = some (.physObs l v) → False) ∧
  (∀ i c pc nxt, x.event i = some (.physObsCF c pc nxt) → False) ∧
  (∀ i h e, x.event i = some (.devWrite h e) →
    ∃ n c size owner label kind purpose dur ly shp,
      (x.event n = some (.alloc c h.base size h.gen owner label kind purpose dur ly shp) ∨
        ∃ content, x.event n = some (.allocFresh c h.base size h.gen owner label kind purpose dur ly shp content)) ∧
          n < i ∧ h.base ≤ e.loc ∧
        ly (e.loc - h.base) = some (e.ty, e.width) ∧ 0 < e.width ∧ e.loc - h.base + e.width ≤ size ∧
        (e.kind.writes = true → kind ≠ .code)) ∧
  (∀ i c base size gen owner label kind purpose dur ly shp,
    x.event i = some (.alloc c base size gen owner label kind purpose dur ly shp) → LayoutOk size ly) ∧
  (∀ i c base size gen owner label kind purpose dur ly shp content,
    x.event i = some (.allocFresh c base size gen owner label kind purpose dur ly shp content) → LayoutOk size ly) ∧
    /- A mid-run flip of a row field (row 29) is no typed execution: every accepted text selects
      the row, and only hardware without it admits the event. -/
  (∀ i k v, x.event i = some (.hwFlip k v) → False)

end Gabbro.Core.Axiomatic
