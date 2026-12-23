module

public import Core.Trusted.Platform.Hardware
public import Core.Trusted.Decl
public import Core.Trusted.Decl.StepEffect

/- The guarantees over `Ref` runs (PERFECT-MODEL §2.7). Each is a predicate on a run, defined by what a single step may
  do in the state before it. Nothing here mentions `Impl`, `Base` or `Den`.
  Modelled among the steps and events: constant-time comparison (`ctEq`), forced exits (`preempt`), and the value labels
  of writes (`Event.label`; the label of data in memory is the label of its cell). -/

@[expose] public section

namespace Gabbro.Core.Ref
/-- The context that performs a step. -/
def Step.ctx : Step → Ctx
  | .alloc c .. => c
  | .free c .. => c
  | .access c .. => c
  | .send c .. => c
  | .recv c .. => c
  | .grant c .. => c
  | .quarantine c .. => c
  | .endCtx c shp => c
  | .spawn c .. => c
  | .join c .. => c
  | .switchDomain c .. => c
  | .clockRead c .. => c
  | .crypto c .. => c
  | .wrap c .. => c
  | .lockAcquire c .. => c
  | .lockRelease c .. => c
  | .ask c .. => c
  | .ctEq c .. => c
  | .protect c .. => c
  | .fence c .. => c
  | .revoke c .. => c
  | .erase c .. => c
  | .mark c .. => c
  | .require c .. => c
  | .persist c .. => c
  | .crash => 0
  | .crashWarm => 0
  | .clause c .. => c
  | .share c .. => c
  | .fault .. => 0
  | .lockWait c .. => c
  | .tick c .. => c
  | .touch c .. => c
  | .spec c .. => c
  | .noise .. => 0
  | .writeBack .. => 0
  | .glitch c .. => c
  | .preempt c .. => c
  | .allocFail c .. => c
  | .spawnFail c .. => c
  | .devWrite c .. => c
  | .drainDev .. => 0
  | .flushDev c .. => c
  | .clockJump .. => 0
  | .resetDev d => d
  | .allocFresh c .. => c

  | .undRead .. | .undWrite .. | .copyOut .. | .physObs .. | .restore .. => 0
  | .aliasPage .. => 0
  | .physObsCF .. => 0
  | .undReg c .. => c
  | .undRegRead .. => 0
  | .hwFlip .. => 0
  | .fork .. => 0
  | .glitchPc c .. => c
  | .drainDevTo .. => 0
/-- Context `c` holds the handle `cap`, and it names the live allocation of its generation. -/
def Usable (s : State) (c : Ctx) (cap : Cap) : Prop :=
  cap ∈ s.held c ∧ ∃ cell, s.cells cap.loc = some cell ∧ cell.state = .live ∧ cap.gen = cell.gen
/-- A free gives back the memory of a revoked cell of the handle: no holder and no device translation reaches it any
    more (a stale access under hardware without row 21, or a write still queued, would break memory safety itself). -/
def Reclaims (s : State) (via : Cap) : Prop :=
  via.write = true ∧ (via.loc, via.gen) ∈ s.revoked ∧
    ∃ cell, s.cells via.loc = some cell ∧ cell.state = .quarantined ∧ via.gen = cell.gen
/-- Memory safety: every access inside a live allocation, at a layout slot whose width ends inside the cell, through a
    held handle of its generation (write right for writes), address inside the word; every slot positive width; every
    new allocation positive size, ends inside the word, overlaps only freed cells, apart from the durable region or
    exactly it. Persist/protect need a usable handle, free write right or creator, erase write right, crypto usable
    key/nonce handles, wrap a writable live non-executable cell, comparison two usable positive-size handles.
    Grant/share pass only usable handles. Executable memory holds code only, never written, never run (`Confinement`
    beside this one). Queued `devWrite` checked exactly as a writing access, its drain as that write's visibility: the
    pending handle must still be held usable naming the live cell of its generation, so a write/drain after the cell
    ended, or a protect/revoke/free/quarantine of the writable handle between queueing and drain, breaks memory safety
    (a fresh grant before the drain restores usability; B reads loss/giving-back in index order). From an admissible
    start `creator` names every live cell's creator (`creator_live`), so its default `0` never satisfies the free
    clause for a live cell. -/
def memorySafeAt (s : State) : Step → Prop
  | .alloc _ base size _ kind _ _ layout exec _ =>
      (∀ b cell, s.cells b = some cell → cell.state ≠ .freed → b + cell.size ≤ base ∨ base + size ≤ b) ∧
        (∀ cell, s.cells base = some cell → cell.state = .freed) ∧ (exec = true → kind = .data) ∧
        0 < size ∧ base + size ≤ 2 ^ 64 ∧ LayoutOk size layout ∧
        ∀ b n, s.durRegion = some (b, n) → base + size ≤ b ∨ b + n ≤ base ∨ (base = b ∧ size = n)
  | .allocFresh _ base size _ kind _ _ layout exec _ _ =>
      (∀ b cell, s.cells b = some cell → cell.state ≠ .freed → b + cell.size ≤ base ∨ base + size ≤ b) ∧
        (∀ cell, s.cells base = some cell → cell.state = .freed) ∧ (exec = true → kind = .data) ∧
        0 < size ∧ base + size ≤ 2 ^ 64 ∧ LayoutOk size layout ∧
        ∀ b n, s.durRegion = some (b, n) → base + size ≤ b ∨ b + n ≤ base ∨ (base = b ∧ size = n)
  | .access c via ev .. =>
      Usable s c via ∧ ev.loc < 2 ^ 64 ∧ ∃ cell, s.cells via.loc = some cell ∧ via.loc ≤ ev.loc ∧ ev.loc < via.loc +
        cell.size ∧
        (ev.kind.writes = true → via.write = true) ∧ cell.layout (ev.loc - via.loc) = some (ev.ty, ev.width) ∧
        (ev.kind.writes = true → cell.exec = false) ∧ ev.loc - via.loc + ev.width ≤ cell.size ∧
        ∀ vp ps sz, (vp, ps, sz) ∈ s.aliases → vp ≠ ps → ¬ (vp ≤ ev.loc ∧ ev.loc < vp + sz)
  | .free c via .. => Usable s c via ∧ (via.write = true ∨ s.creator via.loc via.gen = c) ∨ Reclaims s via
  | .quarantine c via shp => Usable s c via
  | .crypto c key nonce .. => Usable s c key ∧ ∀ n, nonce = some n → ∃ ncap, Usable s c ncap ∧ ncap.loc = n
  | .wrap c key dest => Usable s c key ∧ ∃ cell, s.cells dest = some cell ∧ cell.state = .live ∧ 0 < cell.size ∧
      cell.exec = false ∧ ∃ dcap, Usable s c dcap ∧ dcap.loc = dest ∧ dcap.write = true
  | .erase c via => Usable s c via ∧ via.write = true
  | .persist c via => Usable s c via
  | .revoke c via shp => Usable s c via
  | .protect c via _ => Usable s c via
  | .ctEq c a b _ _ => Usable s c a ∧ Usable s c b ∧ (∃ cell, s.cells a.loc = some cell ∧ 0 < cell.size) ∧
      ∃ cell, s.cells b.loc = some cell ∧ 0 < cell.size
  | .grant c _ cap _ _ => Usable s c cap
  | .share c _ cap _ => Usable s c cap
  | .drainDev l => ∃ c via ev, s.devPending.find? (fun p => p.2.2.loc = l) = some (c, via, ev) ∧ ev.loc = l ∧
      Usable s c via ∧ via.write = true ∧
      ∃ cell, s.cells via.loc = some cell ∧ via.loc ≤ ev.loc ∧ ev.loc < via.loc + cell.size ∧
        cell.layout (ev.loc - via.loc) = some (ev.ty, ev.width) ∧ cell.exec = false ∧
        ev.loc - via.loc + ev.width ≤ cell.size ∧
        ∀ vp ps sz, (vp, ps, sz) ∈ s.aliases → vp ≠ ps → ¬ (vp ≤ ev.loc ∧ ev.loc < vp + sz)
  | .drainDevTo c via ev _v => (c, via, ev) ∈ s.devPending ∧ ev.loc < 2 ^ 64 ∧
      Usable s c via ∧ via.write = true ∧
      ∃ cell, s.cells via.loc = some cell ∧ via.loc ≤ ev.loc ∧ ev.loc < via.loc + cell.size ∧
        cell.layout (ev.loc - via.loc) = some (ev.ty, ev.width) ∧ cell.exec = false ∧
        ev.loc - via.loc + ev.width ≤ cell.size ∧
        ∀ vp ps sz, (vp, ps, sz) ∈ s.aliases → vp ≠ ps → ¬ (vp ≤ ev.loc ∧ ev.loc < vp + sz)
  | .devWrite c via ev =>
      ev.kind = .write ∧ Usable s c via ∧ ev.loc < 2 ^ 64 ∧ ∃ cell, s.cells via.loc = some cell ∧
        via.loc ≤ ev.loc ∧ ev.loc < via.loc + cell.size ∧ via.write = true ∧
        cell.layout (ev.loc - via.loc) = some (ev.ty, ev.width) ∧ cell.exec = false ∧
        ev.loc - via.loc + ev.width ≤ cell.size ∧
        ∀ vp ps sz, (vp, ps, sz) ∈ s.aliases → vp ≠ ps → ¬ (vp ≤ ev.loc ∧ ev.loc < vp + sz)
  /- Rows 24-26: accesses by a party holding no cell, and an undeclared read of a register
      (`undRegRead`), are never memory-safe. -/
  | .undRead _ | .copyOut _ | .physObs _ => False
  | .undWrite _ _ | .undReg .. => False
  | .undRegRead .. => False
  | .aliasPage .. => False
  | .physObsCF .. => False
  | .hwFlip .. => False
  | _ => True
/-- Memory safety of a run: every step satisfies `memorySafeAt` in the state before it, the steps of outside parties and
of the hardware included. -/
def MemorySafe (init : State) (steps : Run) : Prop := AllSteps init steps memorySafeAt
/-- The step is an access of memory. -/
def Step.isAccess : Step → Bool
  | .access .. => true
  | _ => false
/-- The step records an event in the state: an access, or a device write, or a drain (which
    records the drained device write, where one waits). -/
def Step.isEvent : Step → Bool
  | .access .. => true
  | .allocFresh .. => true
  | .resetDev .. => true
  | .devWrite .. => true
  | .drainDev .. => true
  | .drainDevTo .. => true
  | .clockJump .. => true
  | _ => false
/-- The extent `(base, size)` a step allocates, if it is an allocation. -/
def Step.allocExtent : Step → Option (Loc × Nat)
  | .alloc _ base size .. => some (base, size)
  | .allocFresh _ base size .. => some (base, size)
  | _ => none
/-- The step may change what a read of the word `l` sees: a write of `l`, a fault of `l`, an allocation covering `l`, an
erasure of a cell starting at or below `l` (its end is not consulted, so it may block reads past its extent), a drain of
`l` (it makes the pending device write of `l` the visible word), a partial device reset (it zeroes the words of the
device's cells), or a crash. -/
def Step.blocksRead (l : Loc) : Step → Bool
  | .access _ _ ev _ _ => ev.kind.writes && decide (ev.loc = l)
  | .alloc _ base size .. => decide (base ≤ l) && decide (l < base + size)
  | .allocFresh _ base size .. => decide (base ≤ l) && decide (l < base + size)
  | .erase _ via => decide (via.loc ≤ l)
  | .fault l' _ => decide (l' = l)
  | .drainDev l' => decide (l' = l)
  | .drainDevTo _ _ ev _ => decide (ev.loc = l)
  | .resetDev .. => true
  | .undWrite l' _ => decide (l' = l)
  | .restore _ => true
  | .crash => true
  | .crashWarm => true
  | _ => false
/-- The step is the hardware's: a crash, a fault of memory, noise or a write-back of the cache. `Step.ctx` files it
under context `0`, but it is in no context's program order. -/
def Step.ofHw : Step → Bool
  | .crash => true
  | .crashWarm => true
  | .fault .. => true
  | .noise .. => true
  | .writeBack .. => true
  | .drainDev .. => true
  | .drainDevTo .. => true
  | .clockJump .. => true
  | .undRead .. | .undWrite .. | .copyOut .. | .physObs .. | .restore .. => true
  | .undRegRead .. => true
  | .aliasPage .. => true
  | .physObsCF .. => true
  | .hwFlip .. => true
  | .fork .. => true
  | _ => false
/-- Event-list index of the event-recording step at `i`: recorded events before it. Every `drainDev` counts,
    even nothing-queued ones recording no event; so the count is the access/device-write (and its drain)
    index only in a memory-safe run (drain requires a queued entry, `memorySafeAt .drainDev`); outside such
    a run it can point past the event list. -/
def evIndex (run : Run) (i : Nat) : Nat := ((run.take i).filter Step.isEvent).length
/-- One step of the queue count for the device write `(via, e)` posted at step `w` at the word `l`: how many identical
    writes are queued before it, and whether it is still queued. An identical earlier posting counts, a landed drain of
    an identical write takes the oldest one, and a drain of the word, a crash and a partial reset empty the queue. -/
def pendingStep (run : Run) (l : Loc) (via : Cap) (e : Event) (w : Nat) (st : Nat × Bool) (k : Nat) : Nat × Bool :=
  match run[k]? with
  | some (.devWrite _ v' e') => if v' = via ∧ e'.same e = true then
      (if k < w then st.1 + 1 else st.1, st.2 || decide (k = w)) else st
  | some (.drainDevTo _ v' e' _) => if v' = via ∧ e'.same e = true then
      (if st.1 = 0 then (0, false) else (st.1 - 1, st.2)) else st
  | some (.drainDev l') => if l' = l then (0, false) else st
  | some .crash => (0, false)
  | some (.resetDev _) => (0, false)
  | _ => st
/-- Whether the device write `(via, e)` posted at step `w` is still queued after the steps below `u`. -/
def pendingAlive (run : Run) (l : Loc) (via : Cap) (e : Event) (w u : Nat) : Bool :=
  ((List.range u).foldl (pendingStep run l via e w) (0, false)).2
/-- Step `i` synchronises with later `j`: lock release→acquire; spawn→spawned steps; end→join; crash↔every step;
    ask→answer; free→later reallocation at the base; two waits for one lock; releasing write read by acquiring read;
    step→later forced exit; grant/share→later forced exit; outside access/device-write through a handle→later revoke of
    it (same loc/gen, no crash between, row 21); queued device write→its drain; grant/share→every later step of its
    receiver (no step of the hardware), as B's `canonicalHandoff` hands a handle over. These are B happens-before edges
    read on steps (no release sequences). -/
def stepSync (run : Run) (i j : Nat) : Prop :=
  i < j ∧
  ((∃ c c' l r, run[i]? = some (.lockRelease c l) ∧ run[j]? = some (.lockAcquire c' l r) ∧
      ∀ k, i < k → k < j → ∀ c'' r', run[k]? ≠ some (.lockRelease c'' l) ∧ run[k]? ≠ some (.lockAcquire c'' l r')) ∨
    (∃ c c' d s, run[i]? = some (.spawn c c' d) ∧ run[j]? = some s ∧ s.ctx = c') ∨
    (∃ c c' shp, run[i]? = some (.endCtx c' shp) ∧ run[j]? = some (.join c c') ∧
      ∀ k, i < k → k < j → run[k]? ≠ some .crash ∧ run[k]? ≠ some .crashWarm) ∨
    ((∃ s, run[i]? = some s) ∧ (run[j]? = some .crash ∨ run[j]? = some .crashWarm)) ∨
    ((run[i]? = some .crash ∨ run[i]? = some .crashWarm) ∧ ∃ s, run[j]? = some s) ∨
    (∃ c q m, run[i]? = some (.ask c q) ∧ run[j]? = some (.recv c m) ∧ m.qid = q) ∨
    (∃ c cap d shp b s a asz, run[i]? = some (.free c cap d shp) ∧
      (run[j]?).bind Step.allocExtent = some (b, s) ∧ a < i ∧
      (run[a]?).bind Step.allocExtent = some (cap.loc, asz) ∧
      (∀ k, a < k → k < i → ∀ sz, (run[k]?).bind Step.allocExtent ≠ some (cap.loc, sz)) ∧
      b < cap.loc + asz ∧ cap.loc < b + s) ∨
    (∃ c c' l, run[i]? = some (.lockWait c l) ∧ run[j]? = some (.lockWait c' l)) ∨
    (∃ c1 v1 e1 a1 d1 c2 v2 e2 a2 d2, run[i]? = some (.access c1 v1 e1 a1 d1) ∧
      run[j]? = some (.access c2 v2 e2 a2 d2) ∧ e1.kind.writes = true ∧ e1.order.releases = true ∧
      e2.order.acquires = true ∧ e2.rf = some (evIndex run i) ∧ e2.kind ≠ .write ∧ e1.loc = e2.loc ∧
      ∀ k, i < k → k < j → ∀ st, run[k]? = some st → st.blocksRead e2.loc = false) ∨
    (∃ c c' s shp, run[j]? = some (.preempt c c' shp) ∧ run[i]? = some s ∧
      ((s.ctx = c' ∧ s.ofHw = false) ∨ (∃ c₁ h a shp, s = .grant c₁ c' h a shp) ∨ ∃ c₁ h shp,
        s = .share c₁ c' h shp) ∧
      ∀ k, i < k → k < j → run[k]? ≠ some .crash ∧ run[k]? ≠ some .crashWarm) ∨
    (∃ c c' c'' shp, run[i]? = some (.preempt c c' shp) ∧ run[j]? = some (.join c'' c') ∧
      ∀ k, i < k → k < j → run[k]? ≠ some .crash ∧ run[k]? ≠ some .crashWarm) ∨
    (∃ c v e a d c' h shp, run[i]? = some (.access c v e a d) ∧ run[j]? = some (.revoke c' h shp) ∧
      v.loc = h.loc ∧ v.gen = h.gen ∧ c ≠ 0 ∧
      (∀ k, k < j → ∀ c₀ d, run[k]? ≠ some (.spawn c₀ c d)) ∧
      ∀ k, i < k → k < j → run[k]? ≠ some .crash ∧ run[k]? ≠ some .crashWarm) ∨
    (∃ c v e c' h shp, run[i]? = some (.devWrite c v e) ∧ run[j]? = some (.revoke c' h shp) ∧
      v.loc = h.loc ∧ v.gen = h.gen ∧ c ≠ 0 ∧
      (∀ k, k < j → ∀ c₀ d, run[k]? ≠ some (.spawn c₀ c d)) ∧
      ∀ k, i < k → k < j → run[k]? ≠ some .crash ∧ run[k]? ≠ some .crashWarm) ∨
    (∃ c v dd a shp c' h shp₂, run[i]? = some (.grant c dd v a shp) ∧ run[j]? = some (.revoke c' h shp₂) ∧
      v.loc = h.loc ∧ v.gen = h.gen ∧ c ≠ 0 ∧
      (∀ k, k < j → ∀ c₀ d, run[k]? ≠ some (.spawn c₀ c d)) ∧
      ∀ k, i < k → k < j → run[k]? ≠ some .crash ∧ run[k]? ≠ some .crashWarm) ∨
    (∃ c v dd shp c' h shp₂, run[i]? = some (.share c dd v shp) ∧ run[j]? = some (.revoke c' h shp₂) ∧
      v.loc = h.loc ∧ v.gen = h.gen ∧ c ≠ 0 ∧
      (∀ k, k < j → ∀ c₀ d, run[k]? ≠ some (.spawn c₀ c d)) ∧
      ∀ k, i < k → k < j → run[k]? ≠ some .crash ∧ run[k]? ≠ some .crashWarm) ∨
    (∃ c v e l, run[i]? = some (.devWrite c v e) ∧ run[j]? = some (.drainDev l) ∧ e.loc = l ∧
      (∀ k, i < k → k < j → ∀ c' v' e', run[k]? = some (.devWrite c' v' e') →
        e'.loc ≠ l ∨ ∃ k', k < k' ∧ k' < j ∧ (run[k']? = some (Step.drainDev l) ∨ run[k']? = some Step.crash ∨
          (∃ d, run[k']? = some (Step.resetDev d)) ∨
          (∃ v, run[k']? = some (Step.drainDevTo c' v' e' v) ∧
            pendingAlive run l v' e' k (k' + 1) = false))) ∧
      (∀ k, i < k → k < j → run[k]? ≠ some (.drainDev l)) ∧
      ∀ k, i < k → k < j → run[k]? ≠ some .crash ∧ run[k]? ≠ some .crashWarm ∧
        ∀ d, run[k]? ≠ some (.resetDev d) ∧
      (∀ k, i < k → k < j → ∀ c' v' e' val', run[k]? ≠ some (.drainDevTo c' v' e' val') ∨
        ¬(v' = v ∧ e' = e) ∨ pendingAlive run e.loc v e i (k + 1) = true)) ∨
    (∃ c v e val, run[i]? = some (.devWrite c v e) ∧ run[j]? = some (.drainDevTo c v e val) ∧
      ∀ k, i < k → k < j → run[k]? ≠ some (.drainDev e.loc) ∧ run[k]? ≠ some .crash ∧
        (∀ d, run[k]? ≠ some (.resetDev d)) ∧
        ∀ c' v' e' val', run[k]? ≠ some (.drainDevTo c' v' e' val') ∨ ¬(v' = v ∧ e' = e) ∨
          pendingAlive run e.loc v e i (k + 1) = true) ∨
    (∃ c c' h shp shp₂, run[i]? = some (.preempt (busSide c) c shp) ∧ run[j]? = some (.revoke c' h shp₂) ∧
      ∀ k, i < k → k < j → run[k]? ≠ some .crash ∧ run[k]? ≠ some .crashWarm) ∨
    (∃ c d h a shp e, run[i]? = some (.grant c d h a shp) ∧ run[j]? = some e ∧ e.ctx = d ∧ e.ofHw = false) ∨
    (∃ c d h shp e, run[i]? = some (.share c d h shp) ∧ run[j]? = some e ∧ e.ctx = d ∧ e.ofHw = false))
/-- Before step `j` of the same start the device `c` was compromised: its bus side took its handles. -/
def TakenOver (run : Run) (c : Ctx) (j : Nat) : Prop :=
  ∃ k shp, k < j ∧ run[k]? = some (.preempt (busSide c) c shp) ∧
    ∀ m, k < m → m < j → run[m]? ≠ some .crash ∧ run[m]? ≠ some .crashWarm
/-- Happens-before on the steps of a run: program order (steps of one context in order, the hardware's steps in none)
and synchronisation, closed under transitivity. -/
inductive StepHb (run : Run) : Nat → Nat → Prop
  | po {i j : Nat} {a b : Step} : i < j → run[i]? = some a → run[j]? = some b → a.ctx = b.ctx →
      a.ofHw = false → b.ofHw = false → StepHb run i j
  | sync {i j : Nat} : stepSync run i j → StepHb run i j
  | trans {i j k : Nat} : StepHb run i j → StepHb run j k → StepHb run i k
/-- The handle a step uses or passes on, if any. -/
def Step.capUsed : Step → Option Cap
  | .access _ via .. => some via
  | .free _ via _ _ => some via
  | .quarantine _ via shp => some via
  | .protect _ via _ => some via
  | .crypto _ key .. => some key
  | .wrap _ key _ => some key
  | .erase _ via => some via
  | .persist _ via => some via
  | .revoke _ via shp => some via
  | .grant _ _ cap _ _ => some cap
  | .share _ _ cap _ => some cap
  | .devWrite _ via _ => some via
  | _ => none
/-- The handle whose cell a step ends, if any. -/
def Step.capEnded : Step → Option Cap
  | .free _ via _ _ => some via
  | .quarantine _ via shp => some via
  | .revoke _ via shp => some via
  | _ => none
/-- A word a step reads from memory besides an access: a word a comparison compares, the nonce of a cryptographic
operation. A persist reads its whole cell, which has no single location here; its unordered durable outcomes are
`CrashImages`' claim, so it is not a `ReadsMem` word. -/
def Step.ReadsMem : Step → Loc → Prop
  | .ctEq _ a b _ _, l => l = a.loc ∨ l = b.loc
  | .crypto _ _ (some n) .., l => l = n
  | _, _ => False
/-- A word a step writes to memory besides an access: the destination of a wrap. -/
def Step.WritesMem : Step → Loc → Prop
  | .wrap _ _ dest, l => l = dest
  | _, _ => False
/-- The step uses or passes on a handle of the cell at `l`, or reads or writes the cell by its address (a comparison,
    a nonce, the destination of a wrap). -/
def Step.Touches (st : Step) (l : Loc) : Prop :=
  (∃ via, st.capUsed = some via ∧ via.loc = l) ∨ st.ReadsMem l ∨ st.WritesMem l
/-- The device write `(c, via, ev)` was posted before step `i` by a context of the program (started, a declared device
    included; an outside party never is). -/
def ProgramPost (init : State) (run : Run) (i : Nat) (c : Ctx) (via : Cap) (ev : Event) : Prop :=
  ∃ w, w < i ∧ run[w]? = some (.devWrite c via ev) ∧ (init.after (run.take w)).started c = true
/-- Race between `i` and `j`: different contexts' accesses to one address, one a write, one non-atomic, no
    happens-before either way; or a cell use and a later end of it not happening after the use; wrap into a cell and its
    later end unordered; access through a handle and erasure of its cell unordered; a word a comparison/nonce/wrap
    touches and a write of it unordered; comparison/nonce and later end of its cell unordered; such a step and erasure
    of the touched cell unordered; access and the drain making another context's device write visible at its word
    unordered (drain = queued write's visibility point; write synchronises with its drain, `stepSync`); device write and
    erasure of its cell unordered; drain and an erasure covering the drained word unordered. Against an erasure only the
    accesses, device writes and drains of contexts of the program count: what an outside party writes is no secret of
    the program and what it reads it was cleared for, and no program can order it before the revoke, which comes after
    the erasure; the same holds of a device compromised before the erasure (`TakenOver`). -/
def StepRace (init : State) (run : Run) (i j : Nat) : Prop :=
  (∃ c1 v1 e1 a1 d1 c2 v2 e2 a2 d2, run[i]? = some (.access c1 v1 e1 a1 d1) ∧
    run[j]? = some (.access c2 v2 e2 a2 d2) ∧ Conflict e1 e2 ∧
    (e1.order.atomic = false ∨ e2.order.atomic = false) ∧ ¬ StepHb run i j ∧ ¬ StepHb run j i) ∨
  (∃ u e, (run[i]?).bind Step.capUsed = some u ∧ (run[j]?).bind Step.capEnded = some e ∧ u.loc = e.loc ∧
    u.gen = e.gen ∧ i < j ∧ ¬ StepHb run i j) ∨
  (∃ c key dest e, run[i]? = some (.wrap c key dest) ∧ (run[j]?).bind Step.capEnded = some e ∧ e.loc = dest ∧
    i < j ∧ ¬ StepHb run i j) ∨
  (∃ c v ev a d c' e, run[i]? = some (.access c v ev a d) ∧ run[j]? = some (.erase c' e) ∧
    (init.after (run.take i)).started c = true ∧ ¬ TakenOver run c j ∧ e.loc = v.loc ∧ e.gen = v.gen ∧
    ¬ StepHb run i j ∧ ¬ StepHb run j i) ∨
  (∃ ri l c2 v2 e2 a2 d2, run[i]? = some ri ∧ (ri.ReadsMem l ∨ ri.WritesMem l) ∧
    run[j]? = some (.access c2 v2 e2 a2 d2) ∧ e2.loc = l ∧ (e2.kind.writes = true ∨ ri.WritesMem l) ∧
    ¬ StepHb run i j ∧ ¬ StepHb run j i) ∨
  (∃ ri rj l, run[i]? = some ri ∧ run[j]? = some rj ∧ ri.WritesMem l ∧ (rj.ReadsMem l ∨ rj.WritesMem l) ∧ i ≠ j ∧
    ¬ StepHb run i j ∧ ¬ StepHb run j i) ∨
  (∃ c a b d t e, run[i]? = some (.ctEq c a b d t) ∧ (run[j]?).bind Step.capEnded = some e ∧
    ((e.loc = a.loc ∧ e.gen = a.gen) ∨ (e.loc = b.loc ∧ e.gen = b.gen)) ∧ i < j ∧ ¬ StepHb run i j) ∨
  (∃ c key n p al d e, run[i]? = some (.crypto c key (some n) p al d) ∧ (run[j]?).bind Step.capEnded = some e ∧
    e.loc = n ∧ i < j ∧ ¬ StepHb run i j) ∨
  (∃ ri l c' e, run[i]? = some ri ∧ (ri.ReadsMem l ∨ ri.WritesMem l) ∧ run[j]? = some (.erase c' e) ∧
    e.loc ≤ l ∧ l < e.loc + ((init.after (run.take j)).cells e.loc).elim 1 Cell.size ∧
    ¬ StepHb run i j ∧ ¬ StepHb run j i) ∨
  (∃ c v ev a d l cw vw ew, run[i]? = some (.access c v ev a d) ∧ run[j]? = some (.drainDev l) ∧ ev.loc = l ∧
    cw ≠ c ∧ (init.after (run.take j)).devPending.find? (fun p => p.2.2.loc = l) = some (cw, vw, ew) ∧ ew.loc = l ∧
    ¬ StepHb run i j ∧ ¬ StepHb run j i) ∨
  (∃ l cw vw ew c v ev a d, run[i]? = some (.drainDev l) ∧ run[j]? = some (.access c v ev a d) ∧ ev.loc = l ∧
    cw ≠ c ∧ (init.after (run.take i)).devPending.find? (fun p => p.2.2.loc = l) = some (cw, vw, ew) ∧ ew.loc = l ∧
    ¬ StepHb run i j ∧ ¬ StepHb run j i) ∨
  (∃ c v ev c' e, run[i]? = some (.devWrite c v ev) ∧ run[j]? = some (.erase c' e) ∧
    (init.after (run.take i)).started c = true ∧ ¬ TakenOver run c j ∧ e.loc = v.loc ∧ e.gen = v.gen ∧
    ¬ StepHb run i j ∧ ¬ StepHb run j i) ∨
  (∃ l cw vw ew c' e, run[i]? = some (.drainDev l) ∧ run[j]? = some (.erase c' e) ∧ ProgramPost init run i cw vw ew ∧
    ¬ TakenOver run cw j ∧
    (init.after (run.take i)).devPending.find? (fun p => p.2.2.loc = l) = some (cw, vw, ew) ∧ ew.loc = l ∧
    e.loc ≤ l ∧ l < e.loc + ((init.after (run.take j)).cells e.loc).elim 1 Cell.size ∧
    ¬ StepHb run i j ∧ ¬ StepHb run j i) ∨
  (∃ c v ev a d cw vw ew val, run[i]? = some (.access c v ev a d) ∧
    run[j]? = some (.drainDevTo cw vw ew val) ∧ ev.loc = ew.loc ∧ cw ≠ c ∧
    (cw, vw, ew) ∈ (init.after (run.take j)).devPending ∧ ¬ StepHb run i j ∧ ¬ StepHb run j i) ∨
  (∃ cw vw ew val c v ev a d, run[i]? = some (.drainDevTo cw vw ew val) ∧
    run[j]? = some (.access c v ev a d) ∧ ev.loc = ew.loc ∧ cw ≠ c ∧
    (cw, vw, ew) ∈ (init.after (run.take i)).devPending ∧ ¬ StepHb run i j ∧ ¬ StepHb run j i) ∨
  (∃ cw vw ew val c' e, run[i]? = some (.drainDevTo cw vw ew val) ∧ run[j]? = some (.erase c' e) ∧
    ProgramPost init run i cw vw ew ∧ ¬ TakenOver run cw j ∧
    (cw, vw, ew) ∈ (init.after (run.take i)).devPending ∧ e.loc ≤ ew.loc ∧
    ew.loc < e.loc + ((init.after (run.take j)).cells e.loc).elim 1 Cell.size ∧
    ¬ StepHb run i j ∧ ¬ StepHb run j i)
/-- The context `c` owes the handle `cap` before step `k`: its program obtained it — it created the cell, a context
    of the program (started; an outside party never is) granted or shared it, or `c` forced out a context owing
    it — or it used the cell, a cell a context of the program created, while holding the handle; and `c` has held it
    since. A handle an outside party pushes on a context that never uses it is held but not owed: no program can
    refuse it or wait for the outside to take it back. A context that uses a returned cell takes it over, and can
    always end it (a revoke needs only the handle) or pass it on. -/
inductive Owes (init : State) (steps : Run) : Nat → Ctx → Cap → Prop
  | start {c cap} : cap ∈ init.held c → Owes init steps 0 c cap
  | keep {k c cap} : Owes init steps k c cap → cap ∈ (init.after (steps.take (k + 1))).held c →
      Owes init steps (k + 1) c cap
  | made {k st cap size} : steps[k]? = some st → st.allocExtent = some (cap.loc, size) → cap.write = true →
      cap.gen = ((init.after (steps.take k)).cells cap.loc).elim 0 (·.gen + 1) → Owes init steps (k + 1) st.ctx cap
  | give {k c d cap} : ((∃ a shp, steps[k]? = some (.grant d c cap a shp)) ∨
      ∃ shp, steps[k]? = some (.share d c cap shp)) →
      (init.after (steps.take k)).started d = true → Owes init steps (k + 1) c cap
  | protect {k c via cap shp} : steps[k]? = some (.protect c via shp) → Owes init steps k c cap → via.loc = cap.loc →
      via.gen = cap.gen → Owes init steps (k + 1) c { cap with write := false }
  | force {k c c' cap shp} : steps[k]? = some (.preempt c c' shp) → c' ≠ c → Owes init steps k c' cap →
      Owes init steps (k + 1) c cap
  | used {k st cap cell} : steps[k]? = some st → st.Touches cap.loc →
      (init.after (steps.take k)).cells cap.loc = some cell → cap.gen = cell.gen →
      cap ∈ (init.after (steps.take (k + 1))).held st.ctx →
      (init.after (steps.take k)).started ((init.after (steps.take k)).creator cap.loc cap.gen) = true →
      Owes init steps (k + 1) st.ctx cap
/-- Context `c` runs in domain `d`: started, not ended, and in the domain. -/
def State.RunsIn (s : State) (c : Ctx) (d : Domain) : Prop := s.started c = true ∧ s.ended c = false ∧ s.dom c = d
/-- Race freedom over the run with `stepSync` synchronisations only (no release sequences; stronger than C11
    race freedom): locks, spawns, joins, questions, crashes, freed-memory reuse, release-acquire accesses;
    every cell end after every earlier use of it; a context ends only after every end of a cell it still
    owes a handle of; domain-leaving only after every erasure of a secret its domain wrote, unless the eraser still runs
    in the domain (its own leaving carries the erasure, its end does not); every erasure after every
    earlier same-start write of a covered word by a context of the program; domain-leaving only after every end
    of a still-owed cell (as at end); a cell ends only after every erasure covering a secret record of it. -/
def RaceFree (init : State) (steps : Run) : Prop :=
  (∀ i j, ¬ StepRace init steps i j) ∧
  (∀ i f c cap e shp, steps[i]? = some (.endCtx c shp) → Owes init steps i c cap →
    (steps[f]?).bind Step.capEnded = some e → e.loc = cap.loc → e.gen = cap.gen → f < i → StepHb steps f i) ∧
  (∀ i c d' z cz e shp, steps[i]? = some (.switchDomain c d' shp) → steps[z]? = some (.erase cz e) → z < i →
    (∃ l b g, ((init.after (steps.take i)).dom c, l, b, g) ∈ (init.after (steps.take z)).secretWrites ∧ e.loc ≤ l ∧
      l < e.loc + ((init.after (steps.take z)).cells e.loc).elim 1 Cell.size) →
    StepHb steps z i ∨ (init.after (steps.take i)).RunsIn cz ((init.after (steps.take i)).dom c)) ∧
  (∀ w z c v ev a d cz e, steps[w]? = some (.access c v ev a d) → ev.kind.writes = true →
    (init.after (steps.take w)).started c = true → ¬ TakenOver steps c z →
    steps[z]? = some (.erase cz e) → w < z → e.loc ≤ ev.loc →
    ev.loc < e.loc + ((init.after (steps.take z)).cells e.loc).elim 1 Cell.size →
    (∀ k, w < k → k < z → steps[k]? ≠ some .crash ∧ steps[k]? ≠ some .crashWarm) → StepHb steps w z) ∧
  (∀ i f c d' cap e shp, steps[i]? = some (.switchDomain c d' shp) → Owes init steps i c cap →
    (steps[f]?).bind Step.capEnded = some e → e.loc = cap.loc → e.gen = cap.gen → f < i → StepHb steps f i) ∧
  ∀ i f via cz e, (steps[i]?).bind Step.capEnded = some via → steps[f]? = some (.erase cz e) → f < i →
    (∃ d l, (d, l, via.loc, via.gen) ∈ (init.after (steps.take f)).secretWrites ∧ e.loc ≤ l ∧
      l < e.loc + ((init.after (steps.take f)).cells e.loc).elim 1 Cell.size) →
    StepHb steps f i

/-- The label a read of the word `l` through handle `cap` carries: top while the word's contents are the free contents
    of a fresh allocation (`State.freshFree`, hardware without row 31), the cell's label otherwise. -/
def State.wordLabel (s : State) (cap : Cap) (l : Loc) : Label :=
  if l ∈ s.freshFree then 1 <<< 64 else cellLabel s cap

end Gabbro.Core.Ref
