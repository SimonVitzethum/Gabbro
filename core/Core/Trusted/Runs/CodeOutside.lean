module

public import Core.Trusted.Instr
public import Core.Trusted.RunGuarantees
public import Core.Trusted.Platform.Hardware

/- The outside steps of machine A, split out of `Code` for size: what the environment (answers,
   outside accesses and device writes, drains and flushes, crashes and faults) and a providing
   outside party may do between the program's steps. -/

@[expose] public section

namespace Gabbro.Core.Ref

/-- Outside steps in `s`: a message to any started context (`started` stays true after the context ended,
    so answers to ended contexts are steps too, PERFECT §3.5), any question, any word payload (asked or
    not), label `Decl.qlabel`; a relaxed outside write; crash when hardware/host may stop the machine;
    memory fault when the hardware has one. A confined party (`conf`: hardware row confines it by IOMMU or
    host protection) writes only through writable held handles, on the pages the handle-generation cell
    touches (protection maps whole pages: a write beside the cell on such a page breaks memory safety, so
    give outside parties only page-filling cells) — every word of those pages, executable memory too where
    given a writable handle to it, which breaks memory safety. Written value/address are free; event `ty`/
    `width` are no device capability but access recording, conditionally: inside the handle-generation cell
    at a slot start, the recorded pair is that slot (`cell.layout (ev.loc - cap.loc) = some (ev.ty, ev.width)`,
    as in B); at a layout hole (multi-word slot interior, padding, untyped field: `layout .. = none`) the
    recording stays free and `memorySafeAt` marks the access, as beside the cell; on the rest of the page it
    stays free. Through a cached translation (`devCache`, already an error) it is that slot while the
    handle-generation cell is live and the access lands in it, free once the cell ended or was reallocated, as
    in B (whose layout clause is guarded by no ending event before the access); the one difference is
    crash-mediated: A marks a crashed cell freed, so after a crash and a reallocation in a new generation the
    old handle's recording is free, while B, knowing no ending from a crash, still binds it to its creation
    unless an ending event intervenes. A partial access is
    recorded as a whole-word access with a free value: an over-approximation (every byte-merged outcome is
    a free whole-word value), never a claim untouched bytes survive. The party keeps its handle when the
    program frees/quarantines the cell (a device keeps its mapping), so its write may follow the cell's end,
    breaking memory safety: end no cell an outside party may still write (as in B) unless revoking it
    (unmapping, `State.revoked`). Its cached translation is state (`State.devCache`): free/quarantine/
    revocation each leave that context's stale entry (one per holding context), writable through (an error
    `memorySafeAt` marks, coherent path as queued drain, whose drain likewise requires the entry's cell
    still live in its generation); after revocation only without row 21 (`iommuFlush`); a party's flush
    (`Step.flushDev c ..`) empties only its own entries. A confined party also reads through any held handle
    (write or not) on those pages (`Step.access` reading event, state unchanged, as S `.outsideRead`). An
    unconfined party (bus master without IOMMU) writes/reads any word of any cell with any/no handle,
    breaking memory safety (`MemorySafe`): only programs whose rows confine every outside party can be
    accepted. Preempt: an outside party may stop a single program context between instructions
    (`Step.preempt`, handles passing as at program `preempt`) only without row 22 (`hw.noSignals = false`);
    stop-without-row-22-but-without-handing-handles-outside is open work (`Goal.Legs`). Providing memory:
    an outside party may allocate a fresh whole-page data cell (host maps/device window covers whole pages;
    no key, never executable, label = the party's clearance in its `shape` field, so landing is labelled by
    the party as a program allocation's by its size; laid out `rawLayout`: host maps words, chooses no
    types) outside the text's durable region (durable contents are the program's alone), granting/sharing
    it to a program context (host-mapped region, device-register window), never to a declared-device context
    (no outside party adds a cell to what a device unit holds; a DMA device cannot add an IOMMU mapping).
    Provided memory stays: taking it back (unmap/unplug) stops the machine — host crash (`Hw.crashes`),
    never a program-visible step. -/
def OutsideStep (decl : Decl) (hw : Hw) (conf : Ctx → Bool) (faults crashes : Bool) (s : State) : Step → Prop
  | .recv c m => s.started c = true ∧ m.label = decl.qlabel m.qid ∧ m.payload < 2 ^ 64
  | .access c cap ev a dur => decl.outside c = true ∧ (ev.kind = .write → hw.dmaCoherent = true) ∧
      (conf c = true → cap ∈ s.held c ∧ (ev.kind = .write → cap.write = true) ∧
        (((cap.loc, cap.gen) ∉ s.revoked ∧
          ∃ cell, s.cells cap.loc = some cell ∧ cap.gen = cell.gen ∧ OnPages hw cap.loc cell.size ev.loc ∧
            (cap.loc ≤ ev.loc → ev.loc < cap.loc + cell.size →
              cell.layout (ev.loc - cap.loc) = none ∨
                cell.layout (ev.loc - cap.loc) = some (ev.ty, ev.width))) ∨
        ((hw.iommuFlushOnRevoke = false ∨ (cap.loc, cap.gen) ∉ s.revoked) ∧
          ∃ sz, (c, cap.loc, cap.gen, sz) ∈ s.devCache ∧
          OnPages hw cap.loc sz ev.loc ∧
          ∀ cell, s.cells cap.loc = some cell → cell.state = .live → cap.gen = cell.gen →
            cap.loc ≤ ev.loc → ev.loc < cap.loc + cell.size →
              cell.layout (ev.loc - cap.loc) = none ∨
                cell.layout (ev.loc - cap.loc) = some (ev.ty, ev.width)))) ∧
      ev.ctx = c ∧ (ev.kind = .write ∨ ev.kind = .read) ∧ ev.order = .rlx ∧ ev.rf = none ∧ ev.label = 0 ∧
        a = none ∧ dur = 0 ∧
      ev.value < 2 ^ 64 ∧ (ev.kind = .read → ev.value = s.word ev.loc)
  | .devWrite c cap ev => decl.outside c = true ∧ hw.dmaCoherent = false ∧ ev.kind = .write ∧
      (conf c = true → cap ∈ s.held c ∧ cap.write = true ∧
        (((cap.loc, cap.gen) ∉ s.revoked ∧
          ∃ cell, s.cells cap.loc = some cell ∧ cap.gen = cell.gen ∧ OnPages hw cap.loc cell.size ev.loc ∧
            (cap.loc ≤ ev.loc → ev.loc < cap.loc + cell.size →
              cell.layout (ev.loc - cap.loc) = none ∨
                cell.layout (ev.loc - cap.loc) = some (ev.ty, ev.width))) ∨
        ((hw.iommuFlushOnRevoke = false ∨ (cap.loc, cap.gen) ∉ s.revoked) ∧
          ∃ sz, (c, cap.loc, cap.gen, sz) ∈ s.devCache ∧
          OnPages hw cap.loc sz ev.loc ∧
          ∀ cell, s.cells cap.loc = some cell → cell.state = .live → cap.gen = cell.gen →
            cap.loc ≤ ev.loc → ev.loc < cap.loc + cell.size →
              cell.layout (ev.loc - cap.loc) = none ∨
                cell.layout (ev.loc - cap.loc) = some (ev.ty, ev.width)))) ∧
      ev.ctx = c ∧ ev.order = .rlx ∧ ev.rf = none ∧ ev.label = 0 ∧ ev.value < 2 ^ 64
  | .drainDev l => hw.dmaCoherent = false ∧ ∃ c via ev, (c, via, ev) ∈ s.devPending ∧ ev.loc = l
  | .flushDev c _ _ => decl.outside c = true
  | .preempt c c' => decl.outside c = true ∧ decl.outside c' = false ∧ s.started c' = true ∧
      s.ended c' = false ∧ hw.noSignals = false
  | .crash => crashes = true
  | .fault _ v => faults = true ∧ v < 2 ^ 64
  | .writeBack _ => crashes = true
  | .alloc c base size label kind _ dur layout exec shape => decl.outside c = true ∧ dur = 0 ∧ shape = label ∧
      kind = .data ∧ 0 < size ∧
      exec = false ∧ label = decl.clearance c ∧
      (∀ b n, s.durRegion = some (b, n) → base + size ≤ b ∨ b + n ≤ base) ∧
      (∀ b cell, s.cells b = some cell → cell.state ≠ .freed → b + cell.size ≤ base ∨ base + size ≤ b) ∧
      (∀ cell, s.cells base = some cell → cell.state = .freed) ∧
      layout = rawLayout size ∧ base % hw.pageWords = 0 ∧ size % hw.pageWords = 0 ∧ base + size ≤ 2 ^ 64
  | .grant c d cap a shp => decl.outside c = true ∧ decl.outside d = false ∧ Usable s c cap ∧ a = none ∧
      shp = decl.clearance c ∧ decl.device d = false
  | .share c d cap shp => decl.outside c = true ∧ decl.outside d = false ∧ Usable s c cap ∧
      shp = decl.clearance c ∧ decl.device d = false
    /- Row 24 (`noUndeclaredAccess`): without the row an undeclared party — privileged software
      below the program, a tracer, a debugger — reads any word and writes any word with any value.
      The reading is seen at the top observer level; the write breaks `MemorySafe`. Setting a
      register of a started, unended context from outside is the `CStep.undSet` step (which also
      sets the handle and the instruction pointer), not an outside step here. With the row (every
      accepted text selects it) no such step occurs. -/
  | .undRead l => hw.noUndeclaredAccess = false ∧ l < 2 ^ 64
  | .undWrite l v => hw.noUndeclaredAccess = false ∧ l < 2 ^ 64 ∧ v < 2 ^ 64
    /- Row 25 (`residentPrivate`): without the row the host copies any word out of memory to a
      place an observer can read (swap, hibernation or snapshot image, core dump). -/
  | .copyOut l => hw.residentPrivate = false ∧ l < 2 ^ 64
    /- Row 26 (`noPhysicalObservation`): without the row a party observes any word physically
      (power, electromagnetic or bus measurement, remanence after a power loss). -/
  | .physObs l => hw.noPhysicalObservation = false ∧ l < 2 ^ 64
    /- Row 27 (`noRestore`): a restore is the `CStep.restore` step, which also rewinds the
      control of every context and the microarchitectural state from the snapshot; it is no
      outside step on the reference state alone. -/
  | _ => False

end Gabbro.Core.Ref
