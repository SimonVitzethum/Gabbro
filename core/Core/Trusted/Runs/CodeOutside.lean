module

public import Core.Trusted.Instr
public import Core.Trusted.RunGuarantees
public import Core.Trusted.Platform.Hardware

/- The outside steps of machine A, split out of `Code` for size: what the environment (answers,
   outside accesses and device writes, drains and flushes, crashes and faults) and a providing
   outside party may do between the program's steps. -/

@[expose] public section

namespace Gabbro.Core.Ref

/-- Outside steps in `s`: a message to any started context (answers to ended contexts are steps too,
    PERFECT §3.5), any question, any word payload (asked or not), label `Decl.qlabel`; a relaxed outside
    write; crash/fault where hardware allows. A confined party writes only through writable held handles
    on the pages the handle-generation cell touches (whole pages: give only page-filling cells); written
    value/address free; `ty`/`width` are access recording: at a slot start inside the live cell the slot's
    pair, at a layout hole or on the rest of the page free (as in B; after a crash's reallocation free on A,
    still bound on B unless an ending intervenes). A partial access is recorded whole-word with free value
    (over-approximation, never a claim untouched bytes survive). The party keeps its handle when the program
    frees/quarantines the cell (device mapping), so a write may follow the end: end no such cell unless
    revoking it. Its cached translation (`State.devCache`) keeps a stale entry per holding context through
    free/quarantine/revocation (writable through, an error; after revocation only without row 21); its own
    `flushDev` empties only its entries. A confined party also reads through any held handle on those pages.
    An unconfined party writes/reads any word, breaking `MemorySafe`: only confining rows can be accepted.
    Preempt: an outside party stops one program context between instructions only without row 22
    (`hw.noSignals = false`); stop-without-handles-outside is open work (`Goal.Legs`). Providing memory: an
    outside party allocates a fresh whole-page data cell (no key, never executable, label = its clearance
    in `shape`, laid out `rawLayout`) outside the durable region, granting/sharing it to a program context,
    never to a declared-device context. Taking it back is a host crash (`Hw.crashes`), never a step. -/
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
  | .preempt c c' shp => decl.outside c = true ∧ decl.outside c' = false ∧ s.started c' = true ∧
      s.ended c' = false ∧ hw.noSignals = false ∧
      shp = joinLabel ((s.held c').foldl (fun a h => joinLabel a (cellLabel s h)) 0) (decl.clearance c)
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
