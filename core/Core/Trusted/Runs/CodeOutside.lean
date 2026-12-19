module

public import Core.Trusted.Instr
public import Core.Trusted.RunGuarantees
public import Core.Trusted.Platform.Hardware

/- The outside steps of machine A, split out of `Code` for size: what the environment (answers,
   outside accesses and device writes, drains and flushes, crashes and faults) and a providing
   outside party may do between the program's steps. -/

@[expose] public section

namespace Gabbro.Core.Ref

/-- The outside steps in state `s`: a message to any started context (`started` stays true after the
context ended, so answers to ended contexts are steps too, as PERFECT-MODEL §3.5 states), with any
question and any payload that is a word
(asked or not) and the label the text declares
    for answers to its question (`Decl.qlabel`), a relaxed write of an outside party, a crash when the hardware or the
    host may stop the machine, and a fault of the
    memory when the hardware has one. A confined party (`conf`: its hardware row confines it, by an IOMMU or by the
    host's memory protection) writes only through
    writable handles it holds, on the pages the cell of the handle's generation touches (the protection maps whole
    pages: a write beside the cell on such a page
     breaks memory safety, so a program gives an outside party only cells that fill their pages) — every word of
     those pages, into executable memory too where it was given a writable handle to it, which breaks memory safety.
     The value written and the address reached are free; the event's `ty` and `width` are no capability of the
     device but the recording of the access: where the access, through a live cell, lands inside that cell, the
     recorded pair is the layout slot it hits (`cell.layout (ev.loc - cap.loc) = some (ev.ty, ev.width)`), as in B;
     on the rest of the page, and through a cached translation (`devCache`, where the access is an error anyway),
     the recording stays free. It keeps its handle when the program frees
    or quarantines the cell (a device keeps its
    mapping), so its write may come after the end of the cell, which breaks memory safety: a program ends no cell an
    outside party may still write (as in B), unless
    it revokes the cell, which takes the mapping away (an unmapping, `State.revoked`) — the mapping a
    device cached in its own translation cache is state (`State.devCache`): without row 21
    (`iommuFlush`) the device may still write through that cached translation after the revocation,
    until a flush step (`Step.flushDev`) empties the cache; a confined party also reads, through a
    handle it holds (write or not), on the pages above (`Step.access` with a reading
    event: the outside read, state unchanged, as on S `.outsideRead`); an unconfined party (a bus master
    without an IOMMU) writes and reads any word of any
    cell, with any handle or none of the above limits, which breaks memory safety (`MemorySafe`), so only
    programs whose rows confine every outside party can be accepted.
    An outside party may also stop a single context of the program between two of its
     instructions (`Step.preempt`, its handles passing to the outside party as at a program `preempt`)
     only when row 22 does not hold (`hw.noSignals = false`): under row 22 (`noSignals`) the host
     stops no single context of the program and lets no handler run in one (the language has no
     handler-entry form). The case of a host that stops a single thread without row 22, without
     handing its handles to the outside party, is open work of the model, not an assumption here.
     An outside party (the host, a device)
    may also provide memory: it allocates a fresh data cell of whole pages (a host maps and a device window covers whole
    pages; no key, never executable, of the
    label the party may receive (its `shape` field carries that label, the party's clearance, so where the cell
    lands is labelled by the party, as a program allocation's landing is labelled by its size), laid out as plain
    words, `rawLayout`: the host maps words and chooses no types) outside
    the durable region the text declares (the
    durable contents belong to the program alone) and grants it to a context of the program or shares it with one (a
    region the host maps, a window of device
    registers), never to a context that runs a declared device: no party outside can add a cell to what a device unit
    holds (a DMA device cannot add an IOMMU
    mapping). Memory once provided stays: a host or device that takes it back (unmapping it, unplugging it) stops the
    machine, which is a crash of the host
    (`Hw.crashes`), never a step the program sees. -/
def OutsideStep (decl : Decl) (hw : Hw) (conf : Ctx → Bool) (faults crashes : Bool) (s : State) : Step → Prop
  | .recv c m => s.started c = true ∧ m.label = decl.qlabel m.qid ∧ m.payload < 2 ^ 64
  | .access c cap ev a dur => decl.outside c = true ∧ (ev.kind = .write → hw.dmaCoherent = true) ∧
      (conf c = true → cap ∈ s.held c ∧ (ev.kind = .write → cap.write = true) ∧
        (((cap.loc, cap.gen) ∉ s.revoked ∧
          ∃ cell, s.cells cap.loc = some cell ∧ cap.gen = cell.gen ∧ OnPages hw cap.loc cell.size ev.loc ∧
            (cap.loc ≤ ev.loc → ev.loc < cap.loc + cell.size →
              cell.layout (ev.loc - cap.loc) = some (ev.ty, ev.width))) ∨
        (hw.iommuFlushOnRevoke = false ∧ ∃ sz, (cap.loc, cap.gen, sz) ∈ s.devCache ∧
          OnPages hw cap.loc sz ev.loc))) ∧
      ev.ctx = c ∧ (ev.kind = .write ∨ ev.kind = .read) ∧ ev.order = .rlx ∧ ev.rf = none ∧ ev.label = 0 ∧
        a = none ∧ dur = 0 ∧
      ev.value < 2 ^ 64 ∧ (ev.kind = .read → ev.value = s.word ev.loc)
  | .devWrite c cap ev => decl.outside c = true ∧ hw.dmaCoherent = false ∧ ev.kind = .write ∧
      (conf c = true → cap ∈ s.held c ∧ cap.write = true ∧
        (((cap.loc, cap.gen) ∉ s.revoked ∧
          ∃ cell, s.cells cap.loc = some cell ∧ cap.gen = cell.gen ∧ OnPages hw cap.loc cell.size ev.loc ∧
            (cap.loc ≤ ev.loc → ev.loc < cap.loc + cell.size →
              cell.layout (ev.loc - cap.loc) = some (ev.ty, ev.width))) ∨
        (hw.iommuFlushOnRevoke = false ∧ ∃ sz, (cap.loc, cap.gen, sz) ∈ s.devCache ∧
          OnPages hw cap.loc sz ev.loc))) ∧
      ev.ctx = c ∧ ev.order = .rlx ∧ ev.rf = none ∧ ev.label = 0 ∧ ev.value < 2 ^ 64
  | .drainDev l => hw.dmaCoherent = false ∧ ∃ c ev, (c, ev) ∈ s.devPending ∧ ev.loc = l
  | .flushDev c _ _ => decl.outside c = true
  | .preempt c c' => decl.outside c = true ∧ decl.outside c' = false ∧ s.started c' = true ∧
      s.ended c' = false ∧ hw.noSignals = false
  | .crash => crashes = true ∨ hw.stableHw = false
  | .fault _ v => (faults = true ∨ hw.stableHw = false) ∧ v < 2 ^ 64
  | .writeBack _ => crashes = true ∨ hw.stableHw = false
  | .resetDev d => decl.device d = true ∧ hw.noPartialReset = false ∧ s.started d = true ∧ s.ended d = false
  | .alloc c base size label kind _ dur layout exec shape => decl.outside c = true ∧ dur = 0 ∧ shape = label ∧
      kind = .data ∧ 0 < size ∧
      exec = false ∧ label = decl.clearance c ∧
      (∀ b n, s.durRegion = some (b, n) → base + size ≤ b ∨ b + n ≤ base) ∧
      (∀ b cell, s.cells b = some cell → cell.state ≠ .freed → b + cell.size ≤ base ∨ base + size ≤ b) ∧
      (∀ cell, s.cells base = some cell → cell.state = .freed) ∧
      layout = rawLayout size ∧ base % hw.pageWords = 0 ∧ size % hw.pageWords = 0 ∧ base + size ≤ 2 ^ 64
  | .allocFresh c base size label kind _ dur layout exec shape _content => decl.outside c = true ∧ dur = 0 ∧ shape = label ∧
      hw.zeroesFresh = false ∧ s.keeps c base size label kind exec = false ∧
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
  | _ => False

end Gabbro.Core.Ref
