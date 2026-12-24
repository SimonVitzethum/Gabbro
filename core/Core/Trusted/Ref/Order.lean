module

public import Core.Trusted.Machine

/- What the steps of a run make visible to one another: the write a read names, the steps that hide it, and the order
  through device memory. A write to a word of a device and its read order nothing by themselves, whatever their orders
  say: the context that writes the word orders what it did before by `beforeDevice`, the context that reads it what it
  does later by `afterDevice`. Without either, a buffer in normal memory is accessed by both unordered (`RaceFree`). -/

@[expose] public section

namespace Gabbro.Core.Ref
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
/-- The step may change what a read of the bytes `p` of the word `l` sees: a write of one of them, a fault of `l`, an
allocation covering `l`, an erasure of a cell starting at or below `l` (its end is not consulted, so it may block reads
past its extent), a drain of `l` (it makes the pending device write of `l` the visible word), a partial device reset (it
zeroes the words of the device's cells), or a crash. -/
def Step.blocksRead (l : Loc) (p : Bytes := {}) : Step → Bool
  | .access _ _ ev _ _ => ev.kind.writes && decide (ev.loc = l) && ev.part.meets p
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
/-- Event-list index of the event-recording step at `i`: recorded events before it. Every `drainDev` counts,
    even nothing-queued ones recording no event; so the count is the access/device-write (and its drain)
    index only in a memory-safe run (drain requires a queued entry, `memorySafeAt .drainDev`); outside such
    a run it can point past the event list. -/
def evIndex (run : Run) (i : Nat) : Nat := ((run.take i).filter Step.isEvent).length
/-- The cell a step creates: its base and its kind. -/
def Step.allocKind : Step → Option (Loc × Kind)
  | .alloc _ base _ _ kind .. => some (base, kind)
  | .allocFresh _ base _ _ kind .. => some (base, kind)
  | _ => none
/-- The cell at base `b` that step `i` finds is device memory: so its last creation before `i` says. -/
def DeviceCell (run : Run) (i : Nat) (b : Loc) : Prop :=
  ∃ a, a < i ∧ (run[a]?).bind Step.allocKind = some (b, .device) ∧
    ∀ k, a < k → k < i → ∀ kd, (run[k]?).bind Step.allocKind ≠ some (b, kd)
/-- Order through device memory, from step `i` to step `j`: a context writes a word of a device at `w`, another reads
    this write at `r`, `i` is the fence `beforeDevice` of the first (or the write that carries it) and `j` the fence
    `afterDevice` of the second (or the read that carries it). -/
def deviceSync (run : Run) (i j : Nat) : Prop :=
  ∃ w r c1 v1 e1 a1 d1 c2 v2 e2 a2 d2, run[w]? = some (.access c1 v1 e1 a1 d1) ∧
    run[r]? = some (.access c2 v2 e2 a2 d2) ∧ w < r ∧ DeviceCell run w v1.loc ∧
    e1.kind.writes = true ∧ e2.kind ≠ .write ∧ e2.rf = some (evIndex run w) ∧ e1.loc = e2.loc ∧ e1.part = e2.part ∧
    (∀ k, w < k → k < r → ∀ st, run[k]? = some st → st.blocksRead e2.loc e2.part = false) ∧
    ((i = w ∧ e1.order = .beforeDevice) ∨ (i < w ∧ run[i]? = some (.fence c1 .beforeDevice))) ∧
    ((j = r ∧ e2.order = .afterDevice) ∨ (r < j ∧ run[j]? = some (.fence c2 .afterDevice)))

end Gabbro.Core.Ref
