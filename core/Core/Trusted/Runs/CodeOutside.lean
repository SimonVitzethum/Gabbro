module

public import Core.Trusted.Instr
public import Core.Trusted.RunGuarantees
public import Core.Trusted.Platform.Hardware

/- The outside steps of machine A, split out of `Code` for size: what the environment (answers,
   outside accesses and device writes, drains and flushes, crashes and faults) and a providing
   outside party may do between the program's steps. -/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The words of the cell at each place that is not freed yet. -/
def State.sizes (s : State) (b : Loc) : Option Nat :=
  (s.cells b).bind fun c => if c.state = .freed then none else some c.size
/-- The label of the room an `alloc` finds: what the program's own creations and frees left (`poolLab`) where its image
    has a pool of its own, and the label of the whole memory shape where the provider places every cell. -/
def State.room (s : State) (hw : Hw) : Label := if hw.pool.isSome then s.poolLab else s.shapeLab
/-- Whether the device cache may still answer for the handle `cap` of the outside context `c`. Without row 21 an entry
    stays until a flush of `c` or a crash. With row 21 the translation is flushed at a revocation of the cell and at
    `c`'s own loss of its handles (grant, end, domain change); an entry then remains only where another party freed or
    quarantined the cell while `c` still holds a handle of it, so no live cell is reached through a stale entry. -/
def StaleAllowed (hw : Hw) (s : State) (c : Ctx) (cap : Cap) : Prop :=
  hw.iommuFlushOnRevoke = false ∨ ((cap.loc, cap.gen) ∉ s.revoked ∧
    (∃ x ∈ s.held c, x.loc = cap.loc ∧ x.gen = cap.gen) ∧
    ∀ cell, s.cells cap.loc = some cell → cell.gen = cap.gen → cell.state ≠ .live)

/-- The outside context `c` accesses `ev` through a stale cached translation of `cap`, on the extent it cached; a word
    of a cell that is live now is met at a slot of its layout or at none. -/
abbrev StaleReach (hw : Hw) (s : State) (c : Ctx) (cap : Cap) (ev : Event) : Prop :=
  StaleAllowed hw s c cap ∧ ∃ sz, (c, cap.loc, cap.gen, sz) ∈ s.devCache ∧ OnPages hw cap.loc sz ev.loc ∧
    ∀ cell, s.cells cap.loc = some cell → cell.state = .live → cap.gen = cell.gen →
      cap.loc ≤ ev.loc → ev.loc < cap.loc + cell.size →
        cell.layout (ev.loc - cap.loc) = none ∨ cell.layout (ev.loc - cap.loc) = some (ev.ty, ev.width)
/-- What confinement leaves the outside context `c`: the pages of the cell of a held, unrevoked handle, or a stale
    translation; `w` is the write right the access needs. -/
abbrev ConfinedReach (hw : Hw) (s : State) (c : Ctx) (cap : Cap) (ev : Event) (w : Prop) : Prop :=
  (cap ∈ s.held c ∧ w ∧ (((cap.loc, cap.gen) ∉ s.revoked ∧
    ∃ cell, s.cells cap.loc = some cell ∧ cap.gen = cell.gen ∧ cell.kind ≠ .key ∧ OnPages hw cap.loc cell.size ev.loc ∧
      (cap.loc ≤ ev.loc → ev.loc < cap.loc + cell.size →
        cell.layout (ev.loc - cap.loc) = none ∨ cell.layout (ev.loc - cap.loc) = some (ev.ty, ev.width))) ∨
    StaleReach hw s c cap ev)) ∨ (w ∧ StaleReach hw s c cap ev)

/-- Outside steps in `s`: messages to started contexts (answers to ended ones too), questions and word payloads at
    `Decl.qlabel` (a random answer at most once per ask under row 17), a relaxed outside write, crash/fault as
    hardware allows. A confined party writes only through writable held handles on its cell's pages, or through a
    stale `devCache` translation it kept (`StaleAllowed`) on the cached extent — the write right is read from the
    step's `cap`, as in B (`Holds ∨ StaleBefore`). An outside read returns the word coherent hardware holds;
    incoherent hardware (no row 13) reads DRAM (`s.durable`) or a pending device write, not the processors' dirty
    cache. Recorded `ty`/`width` are the slot pair at a slot start in a live cell, else free, as in B. Rows 24-26
    steps occur only without the row; a restore is a `CStep` step. An outside grant/share never names a declared
    device (its picks are positional; an outside-held handle would shift them). A declared device may be compromised at
    any time: its bus side (`2 ^ 64` and above) forces it out, takes its handles and reads and writes as an outside
    party; no key cell is on the bus, and it creates and passes on no cell (it extends no window the IOMMU gives). -/
def OutsideStep (decl : Decl) (hw : Hw) (conf : Ctx → Bool) (faults crashes : Bool) (s : State) : Step → Prop
  | .recv c m => s.started c = true ∧ m.label = decl.qlabel m.qid ∧ m.payload < 2 ^ 64 ∧
      (decl.random m.qid ≠ [] → hw.freshRandom = true →
        (s.received.filter fun p => p.1 == c && p.2.qid == m.qid).length <
        (s.askedBy.filter fun p => p.1 == c && p.2 == m.qid).length)
  | .access c cap ev a dur => decl.outside c = true ∧ (ev.kind = .write → hw.dmaCoherent = true) ∧
      (conf c = true → ConfinedReach hw s c cap ev (ev.kind = .write → cap.write = true)) ∧
      ev.ctx = c ∧ (ev.kind = .write ∨ ev.kind = .read) ∧ ev.order = .rlx ∧ ev.rf = none ∧ ev.label = 0 ∧
        ev.part = {} ∧ (ev.base = none ∧ ev.exch = none) ∧ a = none ∧ dur = 0 ∧
      ev.value < 2 ^ 64 ∧ (ev.kind = .read → (hw.dmaCoherent = true → ev.value = s.word ev.loc) ∧
        (hw.dmaCoherent = false → ev.value = s.word ev.loc ∨ ev.value = s.durable ev.loc ∨
          ∃ c' via' ev', (c', via', ev') ∈ s.devPending ∧ ev'.loc = ev.loc ∧ ev'.value = ev.value))
  | .devWrite c cap ev => decl.outside c = true ∧ hw.dmaCoherent = false ∧ ev.kind = .write ∧
      (conf c = true → ConfinedReach hw s c cap ev (cap.write = true)) ∧
      ev.ctx = c ∧ ev.order = .rlx ∧ ev.rf = none ∧ ev.label = 0 ∧ ev.value < 2 ^ 64 ∧ ev.part = {} ∧
      ev.base = none ∧ ev.exch = none
  | .drainDev l => hw.dmaCoherent = false ∧ ∃ c via ev, (c, via, ev) ∈ s.devPending ∧ ev.loc = l
  | .drainDevTo c via ev v => hw.dmaCoherent = false ∧ (c, via, ev) ∈ s.devPending ∧
      ev.kind = .write ∧ ev.value < 2 ^ 64 ∧ v < 2 ^ 64 ∧
      (hw.persistAtomic8 = true → v = ev.value) ∧
      (hw.persistAtomic8 = false → TornOf (fun a => a = s.word ev.loc ∨ a = ev.value) v)
  | .flushDev c _ _ => decl.outside c = true
  | .preempt c c' shp => decl.outside c = true ∧ decl.outside c' = false ∧ s.started c' = true ∧
      ((s.ended c' = false ∧ hw.noSignals = false ∧
        shp = joinLabel ((s.held c').foldl (fun a h => joinLabel a (cellLabel s h)) 0) (decl.clearance c)) ∨
        (decl.device c' = true ∧ c = busSide c' ∧ shp = 0))
  | .crash => crashes = true ∨ hw.stableHw = false
  | .crashWarm => (crashes = true ∨ hw.stableHw = false) ∧ hw.noPartialReset = false
  | .fault _ v => (faults = true ∨ hw.stableHw = false) ∧ v < 2 ^ 64
  | .writeBack _ => crashes = true ∨ hw.stableHw = false
  | .resetDev d => hw.noPartialReset = false ∧ s.started d = true
  | .alloc c base size label kind _ dur layout exec shape => decl.outside c = true ∧ dur = 0 ∧ shape = label ∧
      (kind = .data ∨ kind = .device) ∧ 0 < size ∧
      exec = false ∧ label = decl.clearance c ∧
      (∀ b n, s.durRegion = some (b, n) → base + size ≤ b ∨ b + n ≤ base) ∧
      (∀ b cell, s.cells b = some cell → cell.state ≠ .freed → b + cell.size ≤ base ∨ base + size ≤ b) ∧
      (∀ cell, s.cells base = some cell → cell.state = .freed) ∧
      layout = rawLayout size ∧ base % hw.pageWords = 0 ∧ size % hw.pageWords = 0 ∧ base + size ≤ 2 ^ 64 ∧ c < 2 ^ 64 ∧
      hw.OffPool base size
  | .allocFresh c base size label kind _ dur layout exec shape _content => decl.outside c = true ∧
    dur = 0 ∧ shape = label ∧
      hw.zeroesFresh = false ∧ s.keeps c base size label kind exec = false ∧
      (kind = .data ∨ kind = .device) ∧ 0 < size ∧
      exec = false ∧ label = decl.clearance c ∧
      (∀ b n, s.durRegion = some (b, n) → base + size ≤ b ∨ b + n ≤ base) ∧
      (∀ b cell, s.cells b = some cell → cell.state ≠ .freed → b + cell.size ≤ base ∨ base + size ≤ b) ∧
      (∀ cell, s.cells base = some cell → cell.state = .freed) ∧
      layout = rawLayout size ∧ base % hw.pageWords = 0 ∧ size % hw.pageWords = 0 ∧ base + size ≤ 2 ^ 64 ∧
        (∀ l, _content l < 2 ^ 64) ∧ c < 2 ^ 64 ∧ hw.OffPool base size
  | .grant c d cap a shp => decl.outside c = true ∧ decl.device d = false ∧ Usable s c cap ∧
      a = none ∧ shp = decl.clearance c ∧ c < 2 ^ 64
  | .share c d cap shp => decl.outside c = true ∧ decl.device d = false ∧ Usable s c cap ∧
      shp = decl.clearance c ∧ c < 2 ^ 64
    /- Row 24 (`noUndeclaredAccess`): without the row an undeclared party — privileged software
      below the program, a tracer, a debugger — reads any word and writes any word with any value.
      The reading is seen at the top observer level; the write breaks `MemorySafe`. Setting a
      register of a started, unended context from outside is the `CStep.undSet` step (which also
      sets the handle and the instruction pointer), not an outside step here. With the row (every
      accepted text selects it) no such step occurs. -/
  | .undRead l => hw.noUndeclaredAccess = false ∧ l < 2 ^ 64
    /- Row 56 (`deviceReadsQuiet`): without it any word of device memory changes at any step, as a register does that a
      wrongly predicted load hits, and the write breaks `MemorySafe` too. -/
  | .undWrite l v => (hw.noUndeclaredAccess = false ∨ hw.deviceReadsQuiet = false ∧ ∃ b cell, s.cells b = some cell ∧
      cell.kind = .device ∧ b ≤ l ∧ l < b + cell.size) ∧ l < 2 ^ 64 ∧ v < 2 ^ 64
    /- Row 25 (`residentPrivate`): without the row the host copies any word out of memory to a
      place an observer can read (swap, hibernation or snapshot image, core dump). -/
  | .copyOut l => hw.residentPrivate = false ∧ l < 2 ^ 64
    /- Row 25 (`residentPrivate`): without the row the host also aliases a physical range at a
      second virtual address (remapping, merging; no copy out). The triple is recorded in
      `State.aliases` and accesses through it are refused by the legs. -/
  | .aliasPage virt phys size => hw.residentPrivate = false ∧ virt ≠ phys ∧ 0 < size ∧
      virt + size ≤ 2 ^ 64 ∧ phys + size ≤ 2 ^ 64
    /- Row 24: without the row an undeclared party reads a register of any context (the
      `CStep.undRegRead` step binds the value to the register; as an outside step on the
      reference state alone any value is allowed, which the legs refuse either way). -/
  | .undRegRead _c _r v => hw.noUndeclaredAccess = false ∧ v < 2 ^ 64
    /- Row 26: without the row a physical trace observes a context's control flow (address
      and next address, no word); as an outside step any address is allowed. -/
  | .physObsCF _c _pc nxt => hw.noPhysicalObservation = false ∧ nxt < 2 ^ 64
    /- Row 26 (`noPhysicalObservation`): without the row a party observes any word physically
      (power, electromagnetic or bus measurement, remanence after a power loss). -/
  | .physObs l => hw.noPhysicalObservation = false ∧ l < 2 ^ 64
    /- Row 27 (`noRestore`): a restore is the `CStep.restore` step, which also rewinds the
      control of every context and the microarchitectural state from the snapshot; it is no
      outside step on the reference state alone. -/
    /- Row 29 (`stableHw`): without the row firmware flips any other row field mid-run; without row 18
      (`imageIntact`) the image or the bookkeeping changes (field `18`). The flip is visible as a step and
      `TypedRun`/`memorySafeAt` refuse it. Every accepted text selects both rows, so no accepted run takes it. -/
  | .hwFlip k _ => hw.stableHw = false ∨ (k = 18 ∧ hw.imageIntact = false)
    /- Row 27 (`noRestore`): without the row the host forks (clones) a snapshot; both branches
      run on with the same key and nonce bookkeeping. Unlike a restore the current branch runs
      on (the reference state does not change here); the hygiene legs forbid the step. -/
  | .fork _ => hw.noRestore = false
  | _ => False

end Gabbro.Core.Ref
