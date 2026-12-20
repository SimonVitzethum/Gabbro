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
     device but the recording of the access, conditionally: where the access lands inside the cell of its
     handle's generation at an offset whose layout defines a slot there (a slot start), the recorded pair is
     that slot (`cell.layout (ev.loc - cap.loc) = some (ev.ty, ev.width)`), as in B; at a hole of the layout
     (an interior word of a multi-word slot, padding, an untyped field: `layout .. = none`) the recording
     stays free and `memorySafeAt` marks the access, as beside the cell; on the rest of the page the recording
     stays free; and through a cached translation (`devCache`, where the access is an error anyway) the
     recording is that slot wherever the cell of the handle's generation is still live and the access lands
     inside it, and stays free once that cell has ended or been reallocated — as in B for an ending and for
     a reallocation after an ending (B's layout clause for an outside access is guarded by no ending event
     before the access); the remaining difference is crash-mediated: A marks a crashed cell freed, so after
     a crash and a reallocation at the same base in a new generation A leaves the old handle free
     (generation mismatch), while B knows no ending from a crash itself, so its no-ending guard still binds
     the old handle to its creation unless an ending event intervenes (the converse, A live in the same
     generation where B has an ending, is excluded by generation freshness on the readings). A
     partial (sub-word) access is recorded as a whole-word access with a free value reaching the word: an
     over-approximation (every byte-merged outcome is a free whole-word value), never a claim that the
     untouched bytes survive. It keeps its handle when the program frees
    or quarantines the cell (a device keeps its
    mapping), so its write may come after the end of the cell, which breaks memory safety: a program ends no cell an
    outside party may still write (as in B), unless
    it revokes the cell, which takes the mapping away (an unmapping, `State.revoked`) — the mapping a
    device cached in its own translation cache is state (`State.devCache`): a free, a quarantine and a
    revocation each leave that context's stale entry behind (one per holding context), and the party may
    write through it (an error `memorySafeAt` marks, on the coherent path as on the queued one, whose
    drain likewise requires the entry's cell to still live in its generation); after a revocation only
    without row 21
    (`iommuFlush`) — a flush step of that party (`Step.flushDev c ..`) empties only its own entries;
    a confined party also reads, through a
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
  | _ => False

end Gabbro.Core.Ref
