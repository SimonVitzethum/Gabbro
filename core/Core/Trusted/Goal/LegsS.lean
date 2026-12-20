module

public import Core.Trusted.Goal.Legs
public import Core.Trusted.Goal.Legs2

/-! The legs of the goal over machine S: the image of a program on S, the hardware and host its rows admit,
    the agreement of S with A, and the legs of S one by one. The named assumptions are in the header of
    `Goal.Legs`. On S devices act only through the host contract: its outside writes are immediate coherent
    byte writes behind the contract, there is no queued device write and no drain or flush step, and rows 13
    (`dmaCoherent`) and 21 (`iommuFlushOnRevoke`) have no S step — in `hwOkS` they bind only the existential
    hardware choice `h`, whose coherence and flush fields no step of S reads. -/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- The declarations of program `p` in machine S's terms, as the trusted base reads them from its text: by
    context, the context of each start address read from the entries the text declares (`declare entry C L`,
    the code the rules produce for line `L`); the recovery invariant reads durable memory in words of eight
    bytes. -/
def CodeModel.sdeclOf (M : CodeModel) (p : String) : S.SDecl :=
  let d := Decl.ofText p
  { ctxOf := M.srules.ctxOf p (entriesOfText p), outside := d.outside, domain0 := domainsOfText p, level := d.level,
    clearance := d.clearance, memLimit := d.memLimit, budget := d.budget, share := d.share,
    holdLimit := d.holdLimit, reach := d.reach, release := d.release, protocol := d.protocol,
    session := d.session, ctDuration := d.constDuration, recover := fun b => d.recover (fun l => S.read64 b (8 * l)),
    deterministic := d.deterministic, faults := d.faults, random := d.random, ends := d.ends,
    terminates := d.terminates, expected := d.expected, privacy := d.privacy, guess := d.guess,
    qlabel := labelOfText p, durable := durableOfText p, switches := d.switches,
    device := fun c => (devicesOfText p).any fun dv => dv.2.1 == c }

/-- The host contract program `p` selects, with the durable region the text declares as the memory the host
    backs persistently (every other byte is lost at a crash); a text that names no contract selects index `0`
    (`osOfText` folds from `0`), which is the generic contract, so the default does apply to such a text. -/
def CodeModel.scontract (_ : CodeModel) (p : String) : S.OsContract :=
  { (S.osCatalogue (osOfText p)).getD S.genericContract with
    persistent := fun x => match durableOfText p with
      | some (b, n) => decide (8 * b ≤ x ∧ x < 8 * b + 8 * n)
      | none => false,
    freshRandom := (rowsOfText p).contains 17,
    fairSched := (rowsOfText p).contains 19 }

/-- The image of program `p` on machine S: the code its rules produce, with its declarations and the
    classification of system calls of its host contract. -/
def CodeModel.simage (M : CodeModel) (p : String) : S.SImage := M.srules.image p (M.sdeclOf p) (M.scontract p).io

/-- The rows selected for program `p` on machine S: exactly its rows of A. Nothing is added for S: row 7
    (`reliableCompute`) holds on S only where the text selects it (every accepted text does,
    `GabbroGoal`), and `hwOkS` then excludes a processor fault. The image on S, which the model's rules
    choose, selects no row: a keyed hash the image computes where the code of A computes none must keep
    the legs of S on hardware without the rows a keyed hash needs. -/
noncomputable def CodeModel.rowsOfS (M : CodeModel) (p : String) : List Nat :=
  M.rowsOf p

/-- The durable region of text `p` is mappable on S as the catalogue contracts map it (in words: positive size, a
    4 KiB-aligned byte base `8 * b` at or above `2 ^ 32`, and a byte end at or below `2 ^ 47`): a condition of the
    target S, so it stands with the goal over S and not among the language's declarations. -/
def durableMappableS (p : String) : Prop :=
  ∀ b n, some (DeclLine.durable b n) ∈ declsOf p → 0 < n ∧ 512 ∣ b ∧ 2 ^ 29 ≤ b ∧ b + n ≤ 2 ^ 44

/-- A hardware of S that the selected rows of program `p` admit: it computes the release function of a hardware choice
the rows of S (`rowsOfS`)
    admit, maps pages of 4096 bytes as both catalogue contracts do (4096 = 8·512, so `h.pageWords = 512`),
    loads the image below `2 ^ 32` with strictly increasing instruction addresses
    (every x86-64 instruction takes a byte at least; the generic contract maps above), crashes, faults in memory or
    faults in the processor only where
    that choice does, runs its arithmetic in time independent of the data where the row `dataIndependent` is selected,
    and then also at a fixed
    frequency and with no value-following prefetch (data-independent cycles alone exclude neither channel), stops
    transient execution at `lfence`
    where the row `speculationBarrier` is, samples no buffer where the row `bufferSamplingOff` is and speculates along
    the code where the row
    `speculationFollowsCode` is (hardware may do each also where its row is not selected: an MDS-immune processor, DOIT
    or eIBRS on), confines exactly
    the parties the row `confined` names to the windows the program opens to them, holds at least one store in its
    buffer, keeps the image intact where row 18 (`imageIntact`) is selected, carries authentic links
    where row 20 (`authenticLink`) is selected, and does not fault in the processor
    where row 7 (`reliableCompute`) is selected, admits no undeclared access where row 24
    (`noUndeclaredAccess`) is selected, keeps the program's memory resident and private where
    row 25 (`residentPrivate`) is selected, admits no physical observation where row 26
    (`noPhysicalObservation`) is selected and no restore where row 27 (`noRestore`) is selected
    — every accepted text selects all four rows, so on S an undeclared party, a copy out, a
    physical observation and a restore cannot occur, and `S.OutsideKeeps` filters no run the
    goal speaks of. The host exposes no
    counter of the execution and refuses supervisor access to the program's pages: duties of the platform in
    `Goal.Legs`, not fields of `SHw`. Eight
    aligned bytes persist atomically only under row 11 (`Hw.persistAtomic8`), as the flush completion of S
    writes one word in a step, never
    a whole line. -/
def CodeModel.hwOkS (M : CodeModel) (p : String) (hw : S.SHw) : Prop :=
  ∃ h, (∀ i ∈ M.rowsOfS p, (catalogue i).holds h) ∧ h.PlatformOk ∧ hw.hash = h.hash ∧ hw.mac = h.mac ∧
    hw.keyOf = h.keyOf ∧ hw.pageBytes = 8 * h.pageWords ∧ hw.pageBytes = 4096 ∧
    (hw.crashes = true → h.crashes = true) ∧
    (hw.faults = true → h.faults = true) ∧ (hw.cpuFaults = true → h.cpuFaults = true) ∧
    (∀ i, hw.retAddr i < 2 ^ 32) ∧
    (∀ i j, ((M.simage p).code i).isSome → ((M.simage p).code j).isSome → i < j → hw.retAddr i < hw.retAddr j) ∧
    ((∃ i ∈ M.rowsOfS p, i % 32 = 5) → hw.doit = true ∧ hw.fixedFreq = true ∧ hw.valPrefetch = false) ∧
    ((∃ i ∈ M.rowsOfS p, i % 32 = 10) → hw.specBarrier = true) ∧ ((∃ i ∈ M.rowsOfS p, i % 32 = 15) → hw.sampling =
      false) ∧
    ((∃ i ∈ M.rowsOfS p, i % 32 = 12) → hw.specFollowsCode = true) ∧
    ((∃ i ∈ M.rowsOfS p, i % 32 = 7) → hw.cpuFaults = false) ∧
    ((∃ i ∈ M.rowsOfS p, i % 32 = 18) → hw.imageIntact = true) ∧
    ((∃ i ∈ M.rowsOfS p, i % 32 = 20) → hw.authenticLink = true) ∧
    ((∃ i ∈ M.rowsOfS p, i % 32 = 24) → hw.noUndeclaredAccess = true) ∧
    ((∃ i ∈ M.rowsOfS p, i % 32 = 25) → hw.residentPrivate = true) ∧
    ((∃ i ∈ M.rowsOfS p, i % 32 = 26) → hw.noPhysicalObservation = true) ∧
    ((∃ i ∈ M.rowsOfS p, i % 32 = 27) → hw.noRestore = true) ∧
    (∃ n, hw.bufLimit = some n) ∧
    (∀ c, hw.confined c = true ↔ ∃ i ∈ M.rowsOfS p, i % 32 = 0 ∧ i / 32 = c) ∧
    hw.rflags = S.Flags.rflagsWord

/-- A waiting group over a ranked wiring on A: the premise bundle of the group-extension conjunct of
    `SystemKept` (`Compose.lean`), witnessed by accepted linked programs in a system run that reaches a
    state in which every member of a non-empty group waits on a message from another member, after the
    last loss or crash. The two waiting contexts of one link wait on each other over the bidirectional
    wire (`Wiring.out` feeds both directions), so the ranking of the link does not exclude the group. -/
def CodeModel.WaitsGroupWitnessA (M : CodeModel) : Prop :=
  ∃ (ps : List String) (hs : Nat → Hw) (w : Wiring) (state : Nat → (Nat → CSys) × Buffer)
    (label : Nat → Nat → Option CEv) (m t0 : Nat) (g : List (Nat × Ctx)),
    w ≠ [] ∧ w.Ranked ∧ (∀ p ∈ ps, M.accepts p) ∧
    (∀ k, k < ps.length → M.rowsHold (ps.getD k "") (hs k)) ∧
    DualSessions (fun k => M.decl (ps.getD k "")) ps.length w ∧
    state 0 = ((fun k => M.init (ps.getD k "")), []) ∧
    (∀ t, SysStep (fun k => M.code (ps.getD k "")) (fun k => M.decl (ps.getD k "")) hs
      ps.length w (state t) (label t) (state (t + 1))) ∧
    (∀ s, t0 ≤ s → s < m → ¬ Broken w ps.length state label s) ∧
    (∀ s, s < m → Broken w ps.length state label s → s < t0) ∧
    (t0 = 0 ∨ Broken w ps.length state label (t0 - 1)) ∧ t0 ≤ m ∧ g ≠ [] ∧
    ∀ p ∈ g, p.1 < ps.length ∧ ∃ p' ∈ g,
      WaitsOn w (M.code (ps.getD p.1 "")) p.1 p'.1 ((state m).1 p.1) p.2

/-- A waiting group over a ranked wiring in B: the premise bundle of the group-extension conjunct of
    `SystemKeptB` (`ComposeB.lean`), witnessed by accepted linked programs whose executions form a
    system execution without a crash in which every member of a non-empty group waits on a message
    from another member (`WaitsOnB`). -/
def CodeModel.WaitsGroupWitnessB (M : CodeModel) : Prop :=
  ∃ (ps : List String) (hs : Nat → Hw) (w : Wiring) (xs : Nat → Execution)
    (dlv : DlvB) (g : List (Nat × Ctx)),
    w ≠ [] ∧ w.Ranked ∧ (∀ p ∈ ps, M.accepts p) ∧
    (∀ k, k < ps.length → M.rowsHold (ps.getD k "") (hs k)) ∧
    DualSessions (fun k => M.decl (ps.getD k "")) ps.length w ∧
    SysExecB (fun k => M.execsB (ps.getD k "") (hs k))
      (fun k => (M.decl (ps.getD k "")).qlabel) (fun k => (hs k).authenticLink) ps.length w xs dlv ∧
    (∀ k i, k < ps.length → (xs k).event i ≠ some .crash) ∧ g ≠ [] ∧
    ∀ p ∈ g, p.1 < ps.length ∧ ∃ p' ∈ g,
      WaitsOnB w (M.code (ps.getD p.1 "")) (hs p.1) p.1 p'.1 (xs p.1) p.2

/-- A waiting group over links that go up on S: the premise bundle of the group-extension conjunct
    of `S.SystemKept` (`System.lean`), witnessed by accepted linked programs in a crash-free system
    run in which every member of a non-empty group waits on a link from another member (`WaitsOnS`,
    every send of the peer on that link already delivered) and no member is under a pending stop
    at the end of its trace (a signalled thread is already ended, as on A, and witnesses no
    waiting group). -/
def CodeModel.WaitsGroupWitnessS (M : CodeModel) : Prop :=
  ∃ (ps : List String) (oss : Nat → S.Os) (hws : Nat → S.SHw) (w : List S.SLink)
    (trs : Nat → S.STrace) (dlv : Nat → Nat → Option Nat) (g : List (Nat × Nat)),
    w ≠ [] ∧ (∀ p ∈ ps, M.accepts p) ∧
    (∀ k, k < ps.length → M.hwOkS (ps.getD k "") (hws k) ∧
      S.OsOk (M.scontract (ps.getD k "")) (oss k)) ∧
    (∀ l ∈ w, S.DualLink (fun k => M.simage (ps.getD k "")) l) ∧
    S.SysRun (fun k => M.simage (ps.getD k "")) oss hws ps.length w trs dlv ∧
    (∀ k (i : Nat) (s : S.SState), (trs k)[i]? ≠ some (s, S.SEv.crash)) ∧
    S.CallersBelow (fun k => M.simage (ps.getD k "")) w ∧ g ≠ [] ∧
    ∀ p ∈ g, p.1 < ps.length ∧
      ¬ S.PendingAtEndS (fun k => M.simage (ps.getD k "")) oss hws trs p.1 p.2 ∧ ∃ p' ∈ g,
      S.WaitsOnS (fun k => M.simage (ps.getD k "")) oss hws w trs dlv p.1 p'.1 p.2

/-- The ends of an S run and the A run that explains it agree on which contexts started, which ended and in which domain
each running thread stands:
    every S thread attributed to a context of the program matches that context's started and ended state and domain at
    the end, and every started
    context besides context `0` (whose S thread the start attributes only when no entry line says otherwise) has its
    thread. Registers, program
    counters and memory are not tied by this relation (the crash counter already shows in the exchanges); the two
    machines' layouts have no trusted
    correspondence yet. A context spawned twice in one start would have two S threads against one A `ended` flag; the
    once-per-start legs exclude that
    for accepted programs. A thread under a pending stop at the end state counts as ended, as a
    context forced out is `ended` on A from its `.preempt` on: on S the exchange happens at the
    stop call while the thread stands still (and is `done`) only at its later `stopNow`, so a
    finite run ending in the pending window matches an `ended` A context by the pending stop,
    not by `done`. -/
def CodeModel.EndRel (M : CodeModel) (p : String) (tr : S.STrace) (s : S.SState) (u : CSys) : Prop :=
  ∀ c, (M.decl p).outside c = false → (M.sdeclOf p).device c = false →
    (∀ k t, s.threads k = some t → (M.simage p).decl.ctxOf t.entry = some c →
       u.ref.started c = true ∧ (t.done || (s.stopping.map Prod.fst).contains k) = u.ref.ended c ∧
       S.DomainAtEnd tr (M.simage p) k t (u.ref.dom c)) ∧
    (c ≠ 0 → u.ref.started c = true → ∃ k t, s.threads k = some t ∧
       (M.simage p).decl.ctxOf t.entry = some c ∧
       (t.done || (s.stopping.map Prod.fst).contains k) = u.ref.ended c ∧
       S.DomainAtEnd tr (M.simage p) k t (u.ref.dom c))

/-- Program `p` runs on S as it is meant to: every run of its code on S, under an operating system that keeps
    its host contract and on hardware its rows admit, exchanges with the outside, in one order and context by
    context, what some run of A of the program does, and each context of the program realises the same
    marked operations of the language, in order, with the ends and domains tied by `EndRel` (so the marked
    operations of the code are those of the program, none left out and none made up; spawns, ends, erasures,
    persists, questions and fences carry no mark: the exchanges cover what leaves the program, S's own legs
    cover the ends and spawns, and an ordinary end is a step of its own on A (`endCtx`) and a done flag on S,
    never an exchange). Plain memory behaviour between the marks is not tied by this relation: registers, PCs
    and memory have no trusted layout correspondence yet, so a wrong private store that no exchange or mark
    observes is not excluded here. Threads whose entry neither matches a declared entry nor is address
    `0` are attributed to no context and their steps (trap steps excepted: those are coded unconditionally)
    drop out of the exchange and mark lists; that no such thread carries program behaviour is closed by
    `CtxKnown` and `OncePerStart` (a spawn at address `0` has context `ctxOf 0` by construction and is
    barred by clause 3 of `OncePerStart`; unattributed threads are excluded by `CtxKnown`), with
    `EntryBound` and the entry uniqueness of well-formed declarations securing the entry lines on the A
    side — not by this relation. A declared entry line is a form-start line of the rules' partition
    (`EntryBound`), so `ctxOf` attributes the form beginning there to its context; two declared entries at
    one S address are refused by `EntryBound` (its pairwise clauses over `addrOfText` in `Goal/Legs2` and
    over the form-start addresses of the rules), not by `ImageKept` or by this relation. In the forward
    direction the values of outside steps are not tied to the explaining A run (only the backward direction
    demands byte equality of outside steps); the stores of host calls are tied: an input's exchange carries
    them as the per-context exchange does. A trap on S has no A image, so the exchange equality forbids
    traps in forward runs.
    The catalogue has no clock call, and join and give targets are immediates in the marks: a program that
    reads the clock or joins or gives to a dynamic target has no image on S, so the concrete checker must
    refuse it (no conjunct of the goal states the refusal; it is the elaborator's duty, as with the rowsHold
    combinations, and the A/B clock legs then do not arise for accepted programs).
    A declared device is part of the host on S: no thread of the image runs it, and the program's
    exchanges with it are compared, never its own; every run of A whose outside answers only questions asked and
    passes the program no memory at all (the host of S maps memory only on a call, which A's outside does not
    model) is done so by a run on S under such
    an operating system in which the outside parties and devices write through windows exactly what they write
    and erase in the run of A outside the cells they created and kept, byte by byte and in order (so the code on S never
    waits for a write the program's outside
    does not make) (a run of A that explains a run of S crashes only where the run of S does, crashes included
    in the exchanges, takes no more faults of memory than it, and a fault of a register of the same context for
    each fault of a register of S, in order), on every hardware of S with
    the same hash, keyed hash, key store and kinds of crash and fault; and when the code of A
    has only sequentially consistent atomics, no run on S executes a plain store marked atomic. -/
def CodeModel.SRealises (M : CodeModel) (p : String) : Prop :=
  (∀ os hw tr s, S.OsOk (M.scontract p) os → M.hwOkS p hw → S.SRun (M.simage p) os hw (S.SState.start os) tr s →
    S.OutsideKeeps tr (M.simage p) hw hw.confined →
    (∀ (i : Nat) st k rip t c, tr[i]? = some (st, S.SEv.exec k rip) → st.threads k = some t →
      (M.simage p).decl.ctxOf t.entry = some c → (M.sdeclOf p).device c = false) ∧
    ∃ h es u, M.rowsHold p h ∧ h.hash = hw.hash ∧ h.mac = hw.mac ∧ h.keyOf = hw.keyOf ∧ h.crashes = hw.crashes ∧
      h.faults = hw.faults ∧
      h.cpuFaults = hw.cpuFaults ∧ hw.pageBytes = 8 * h.pageWords ∧ ReachesBy (M.step p h) (M.init p) es u ∧
      ((emitted CEv.emit es).filter (fun r => match r with | .fault .. => true | _ => false)).length ≤
        (tr.filter fun q => match q.2 with | .fault .. => true | _ => false).length ∧
      (es.filterMap fun e => match e with | some (.glitch c ..) => some c | _ => none) =
        (tr.filterMap fun q => match q.2 with
          | .glitch k _ _ => (q.1.threads k).bind fun t => (M.simage p).decl.ctxOf t.entry
          | _ => none) ∧
      S.exchangesAll (M.simage p) tr =
        (aExchangesAll (emitted CEv.emit es)).filter (fun e => !(M.sdeclOf p).device e.1) ∧
      (∀ c, (M.decl p).outside c = false → (M.sdeclOf p).device c = false →
        sMarksOf (M.simage p) tr c = aMarksOf (emitted CEv.emit es) c) ∧ M.EndRel p tr s u) ∧
  (∀ h es u, M.rowsHold p h → ReachesBy (M.step p h) (M.init p) es u → AnswersAsked (emitted CEv.emit es) →
    (∀ c d cap a shp, (M.decl p).outside c = true → Step.grant c d cap a shp ∉ emitted CEv.emit es) →
    (∀ c d cap shp, (M.decl p).outside c = true → Step.share c d cap shp ∉ emitted CEv.emit es) →
    h.cpuFaults = false →
    ∀ hw : S.SHw, M.hwOkS p hw → hw.keyOf = h.keyOf →
    hw.hash = h.hash → hw.mac = h.mac → hw.crashes = h.crashes → hw.faults = h.faults → hw.cpuFaults = h.cpuFaults →
    hw.pageBytes = 8 * h.pageWords →
    ∃ os tr s, S.OsOk (M.scontract p) os ∧ S.SRun (M.simage p) os hw (S.SState.start os) tr s ∧
      S.OutsideKeeps tr (M.simage p) hw hw.confined ∧
      S.exchangesAll (M.simage p) tr =
        (aExchangesAll (emitted CEv.emit es)).filter (fun e => !(M.sdeclOf p).device e.1) ∧
      (∀ party, (M.decl p).outside party = true ∨ (M.sdeclOf p).device party = true →
        sOutsideBytes tr party = (aOutsideWrites (emitted CEv.emit es) party).flatMap wordBytes) ∧
      (∀ c, (M.decl p).outside c = false → (M.sdeclOf p).device c = false →
        sMarksOf (M.simage p) tr c = aMarksOf (emitted CEv.emit es) c) ∧ M.EndRel p tr s u) ∧
  (Code.ScOnly (M.code p) → ∀ os hw tr s, S.OsOk (M.scontract p) os → M.hwOkS p hw →
    S.SRun (M.simage p) os hw (S.SState.start os) tr s → ∀ (i : Nat) (st : S.SState) k rip o r,
      tr[i]? = some (st, S.SEv.exec k rip) →
      (M.simage p).code rip = some (.store o r) → (M.simage p).ann rip ≠ some .atomic)

/-- The legs of a run of an image on S ending in `s`, one by one. -/
def sRunList (tr : S.STrace) (img : S.SImage) (hw : S.SHw) (s : S.SState) : List Prop :=
  [S.MemSafe tr img, S.Disjoint tr img, S.RaceFree tr img, S.LockDiscipline tr img, S.LockExclusive tr img,
   S.Confined tr img hw, S.NoLeak tr img s, S.Erasure tr img s, S.MemoryWithin tr img, S.NoDownFlow tr img,
   S.ClausesKept tr img, S.Required tr img, S.AskProvenance tr img, S.Current tr img, S.CryptoHygiene tr img,
   S.ConstTime tr img, S.BudgetsMet tr img, S.HoldWithin tr img, S.CrashConsistent tr img,
   S.ProtocolsKept tr img, S.ReachKept tr img, S.ReleasesDeclared tr img, S.OncePerStart tr img,
   S.CtxKnown tr img, S.SwitchesDeclared tr img, S.StoresWithinLabel tr img, S.AnswersCurrent tr img, S.Typed tr img,
   S.SharedMarked tr img hw]

/-- The legs of the code of an image on S that compare runs or follow runs without end, one by one. -/
def sImageList (img : S.SImage) (os : S.Os) (hw : S.SHw) : List Prop :=
  [∀ ℓ, S.Secure img os hw ℓ false, ∀ ℓ, S.Secure img os hw ℓ true, ∀ ℓ, S.ProbSecure img os hw ℓ,
   S.ProbGuaranteesS img os hw, S.Deterministic img os hw, S.SeqConsistent img os hw, S.Portable img os hw,
   S.Progresses img os hw, S.SharesKept img os hw, S.Continues img os hw, S.RefinesIdealS img os hw, S.EffectsFaithful
     img os hw,
   S.FaultsMasked img os hw]

end Gabbro.Core.Goal
