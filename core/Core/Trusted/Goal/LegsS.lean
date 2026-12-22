module

public import Core.Trusted.Goal.Legs
public import Core.Trusted.Goal.Legs2

/-! The legs of the goal over machine S: the image of a program on S, the hardware and host its rows admit,
    the agreement of S with A, and the legs of S one by one. The named assumptions are in the header of
    `Goal.Legs`. On S devices act only through the host contract (immediate coherent byte writes; no
    queued device write, drain or flush step), and rows 13/21 have no S step: in `hwOkS` they bind
    only the existential hardware choice `h`, whose fields no step of S reads. Rows 4, 9 and 14 have
    no S counterpart in `hwOkS` either: row 9 (`multiCopyAtomic`) always holds on x86 TSO, which S
    models (a store visible to one thread is visible to all, in buffer order), so no clause binds
    it; rows 4 (`bounded`) and 14 (`timingFlush`) hold only on A/B, because S has no duration or
    flush step for them to bind (as rows 13/21). -/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
/-- The declarations of program `p` in machine S's terms, as the trusted base reads them from its text
    (context of each start address from the declared entries; recovery reads durable memory in
    eight-byte words). -/
def CodeModel.sdeclOf (M : CodeModel) (p : String) : S.SDecl :=
  let d := Decl.ofText p
  { ctxOf := M.srules.ctxOf p (entriesOfText p), outside := fun c => d.outside c && decide (c < 2 ^ 64),
    domain0 := domainsOfText p, level := d.level,
    clearance := d.clearance, memLimit := d.memLimit, budget := d.budget, share := d.share,
    holdLimit := d.holdLimit, reach := d.reach, release := d.release, protocol := d.protocol,
    session := d.session, ctDuration := d.constDuration, recover := fun b => d.recover (fun l => S.read64 b (8 * l)),
    deterministic := d.deterministic, faults := d.faults, random := d.random, ends := d.ends,
    terminates := d.terminates, expected := d.expected, privacy := d.privacy, guess := d.guess,
    qlabel := labelOfText p, durable := durableOfText p, switches := d.switches,
    device := fun c => (devicesOfText p).any fun dv => dv.2.1 == c }
/-- `p`'s selected host contract, the text's durable region being the persistently backed memory (every
    other byte is lost at a crash); no contract named selects index `0` (`osOfText` folds from `0`), the
    generic contract — so the default does apply to such a text. -/
def CodeModel.scontract (_ : CodeModel) (p : String) : S.OsContract :=
  { (S.osCatalogue (osOfText p)).getD S.genericContract with
    persistent := fun x => match durableOfText p with
      | some (b, n) => decide (8 * b ≤ x ∧ x < 8 * b + 8 * n)
      | none => false,
    freshRandom := (rowsOfText p).contains 17,
    fairSched := (rowsOfText p).contains 19,
    zeroesMaps := (rowsOfText p).contains 31,
    signals := !(rowsOfText p).contains 22 }
/-- The image of program `p` on machine S: the code its rules produce, with its declarations and the
    classification of system calls of its host contract. -/
def CodeModel.simage (M : CodeModel) (p : String) : S.SImage := M.srules.image p (M.sdeclOf p) (M.scontract p).io
/-- Program `p`'s rows on S: exactly its A rows, nothing added. Row 7 (`reliableCompute`) holds on S only
    where selected (every accepted text does, `GabbroGoal`); `hwOkS` then excludes a processor fault. The
    model's S image selects no row: a keyed hash it computes where A's code computes none must keep S's
    legs on hardware without the rows a keyed hash needs. -/
noncomputable def CodeModel.rowsOfS (M : CodeModel) (p : String) : List Nat :=
  M.rowsOf p
/-- The durable region of text `p` is mappable on S as the catalogue contracts map it (in words: positive size, a
    4 KiB-aligned byte base `8 * b` at or above `2 ^ 32`, and a byte end at or below `2 ^ 47`): a condition of the
    target S, so it stands with the goal over S and not among the language's declarations. -/
def durableMappableS (p : String) : Prop :=
  ∀ b n, some (DeclLine.durable b n) ∈ declsOf p → 0 < n ∧ 512 ∣ b ∧ 2 ^ 29 ≤ b ∧ b + n ≤ 2 ^ 44

/-- S hardware admitted by `p`'s selected rows (`rowsOfS`): a choice those rows admit, clause by clause below (4096-byte
    pages, image below `2 ^ 32`, faults/crashes, timing and speculation fields, confinement, buffered stores, rows
    7/18/20 bound to their fields, rows 24–27 bound to their fields where selected — every accepted text selects all
    four, so on S none of those steps occurs; `S.OutsideKeeps` removes the runs in which an undeclared party accesses
    memory or a confined one does through no open window, which rows 24 and 0 justify); row 22 binds the contract
    (`scontract`: no signal ends a blocking call where it is selected); rows 28–30 bound to their fields where selected
    (a monotonic clock, stable hardware, no partial reset), and a partitioned shared memory system where rows 1 or 2 are
    selected). Row 28 is carried by A and B: S has no wall clock of its own, so its `clockJump` step is occurrence-only
    (no S leg rests on the monotonic-clock clause). No counter exposed, no supervisor access: duties in PERFECT-MODEL
    §7. -/
def CodeModel.hwOkS (M : CodeModel) (p : String) (hw : S.SHw) : Prop :=
  ∃ h, (∀ i ∈ M.rowsOfS p, (catalogue i).holds h) ∧ h.PlatformOk ∧ hw.hash = h.hash ∧ hw.mac = h.mac ∧
    hw.keyOf = h.keyOf ∧ hw.pageBytes = 8 * h.pageWords ∧ hw.pageBytes = 4096 ∧
    (hw.crashes = true → h.crashes = true) ∧
    (hw.faults = true → h.faults = true) ∧ (hw.cpuFaults = true → h.cpuFaults = true) ∧
    (∀ i, hw.retAddr i < 2 ^ 32) ∧
    (∀ i j, ((M.simage p).code i).isSome → ((M.simage p).code j).isSome → i < j → hw.retAddr i < hw.retAddr j) ∧
    ((∃ i ∈ M.rowsOfS p, i % 32 = 5) → hw.doit = true ∧ hw.fixedFreq = true ∧ hw.valPrefetch = false ∧
      hw.storeBypass = false) ∧
    ((∃ i ∈ M.rowsOfS p, i % 32 = 10) → hw.specBarrier = true) ∧ ((∃ i ∈ M.rowsOfS p, i % 32 = 15) → hw.sampling =
      false ∧ hw.divStaleSafe = true) ∧
    ((∃ i ∈ M.rowsOfS p, i % 32 = 12) → hw.specFollowsCode = true ∧ hw.rsbSafe = true ∧ hw.bhiSafe = true) ∧
    ((∃ i ∈ M.rowsOfS p, i % 32 = 7) → hw.cpuFaults = false) ∧
    ((∃ i ∈ M.rowsOfS p, i % 32 = 18) → hw.imageIntact = true) ∧
    ((∃ i ∈ M.rowsOfS p, i % 32 = 28) → hw.monotonicClock = true) ∧
    ((∃ i ∈ M.rowsOfS p, i % 32 = 29) → hw.stableHw = true) ∧
    ((∃ i ∈ M.rowsOfS p, i % 32 = 30) → hw.noPartialReset = true) ∧
    (∀ d, (∃ i ∈ M.rowsOfS p, (i % 32 = 1 ∨ i % 32 = 2) ∧ i / 32 = d) → hw.memPartitioned d = true) ∧
    ((∃ i ∈ M.rowsOfS p, i % 32 = 20) → hw.authenticLink = true) ∧
    ((∃ i ∈ M.rowsOfS p, i % 32 = 24) → hw.noUndeclaredAccess = true) ∧
    ((∃ i ∈ M.rowsOfS p, i % 32 = 25) → hw.residentPrivate = true) ∧
    ((∃ i ∈ M.rowsOfS p, i % 32 = 26) → hw.noPhysicalObservation = true) ∧
    ((∃ i ∈ M.rowsOfS p, i % 32 = 27) → hw.noRestore = true) ∧
    ((∃ i ∈ M.rowsOfS p, i % 32 = 11) → hw.persistAtomic8 = true) ∧
    (∃ n, hw.bufLimit = some n) ∧
    (∀ c, hw.confined c = true ↔ ∃ i ∈ M.rowsOfS p, i % 32 = 0 ∧ i / 32 = c) ∧
    hw.rflags = S.Flags.rflagsWord ∧
    (∀ d, (∃ i ∈ M.rowsOfS p, (i % 32 = 1 ∨ i % 32 = 2) ∧ i / 32 = d) → hw.corePartitioned d = true)
/-- Waiting group over a ranked wiring on A: premise bundle of `SystemKept`'s group-extension conjunct (`Compose.lean`)
    — accepted linked programs in a run reaching a state where every member of a non-empty group waits on another member
    and no crash touched the session of a link. The two waiting contexts of one link wait on each other over the
    bidirectional wire (`Wiring.out` feeds both directions), so link ranking does not exclude the group. The bundle
    carries the composition legs' fault gate per program. -/
def CodeModel.WaitsGroupWitnessA (M : CodeModel) : Prop :=
  ∃ (ps : List String) (hs : Nat → Hw) (w : Wiring) (state : Nat → (Nat → CSys) × Buffer)
    (label : Nat → Nat → Option CEv) (m : Nat) (g : List (Nat × Ctx)),
    w ≠ [] ∧ w.Ranked ∧ (∀ p ∈ ps, M.accepts p) ∧
    (∀ k, k < ps.length → M.rowsHold (ps.getD k "") (hs k)) ∧
    (∀ k, k < ps.length → (hs k).faults = false ∧ (hs k).cpuFaults = false) ∧
    DualSessions (fun k => M.decl (ps.getD k "")) ps.length w ∧
    state 0 = ((fun k => M.init (ps.getD k "")), []) ∧
    (∀ t, SysStep (fun k => M.code (ps.getD k "")) (fun k => M.decl (ps.getD k "")) hs
      ps.length w (state t) (label t) (state (t + 1))) ∧
    (∀ l ∈ w, SessionWhole (fun k => M.decl (ps.getD k "")) l state label m) ∧ g ≠ [] ∧
    ∀ p ∈ g, p.1 < ps.length ∧ ∃ p' ∈ g,
      WaitsOn w (M.code (ps.getD p.1 "")) p.1 p'.1 ((state m).1 p.1) p.2
/-- Waiting group over a ranked wiring in B: premise bundle of `SystemKeptB`'s group-extension conjunct
    (`ComposeB.lean`) — accepted linked programs whose executions form a crash-free system execution where every member
    of a non-empty group waits on another member (`WaitsOnB`); the bundle carries the composition legs' fault gate per
    program. -/
def CodeModel.WaitsGroupWitnessB (M : CodeModel) : Prop :=
  ∃ (ps : List String) (hs : Nat → Hw) (w : Wiring) (xs : Nat → Execution)
    (dlv : DlvB) (g : List (Nat × Ctx)),
    w ≠ [] ∧ w.Ranked ∧ (∀ p ∈ ps, M.accepts p) ∧
    (∀ k, k < ps.length → M.rowsHold (ps.getD k "") (hs k)) ∧
    (∀ k, k < ps.length → (hs k).faults = false ∧ (hs k).cpuFaults = false) ∧
    DualSessions (fun k => M.decl (ps.getD k "")) ps.length w ∧
    SysExecB (fun k => M.execsB (ps.getD k "") (hs k))
      (fun k => (M.decl (ps.getD k "")).qlabel) (fun k => (hs k).authenticLink) ps.length w xs dlv ∧
    (∀ k i, k < ps.length → (xs k).event i ≠ some .crash ∧ (xs k).event i ≠ some .crashWarm) ∧ g ≠ [] ∧
    ∀ p ∈ g, p.1 < ps.length ∧ ∃ p' ∈ g,
      WaitsOnB w (M.code (ps.getD p.1 "")) (hs p.1) p.1 p'.1 (xs p.1) p.2
/-- Waiting group over up-going links on S: premise bundle of `S.SystemKept`'s group-extension conjunct (`System.lean`)
    — accepted linked programs in a crash-free run where every member of a non-empty group waits on another member's
    link (`WaitsOnS`, peer sends on it already delivered) and no member is under a pending stop at its trace end (a
    signalled thread is already ended, as on A; it witnesses no group); the bundle carries the composition legs' fault
    gate per program. -/
def CodeModel.WaitsGroupWitnessS (M : CodeModel) : Prop :=
  ∃ (ps : List String) (oss : Nat → S.Os) (hws : Nat → S.SHw) (w : List S.SLink)
    (trs : Nat → S.STrace) (dlv : Nat → Nat → Option Nat) (g : List (Nat × Nat)),
    w ≠ [] ∧ (∀ p ∈ ps, M.accepts p) ∧
    (∀ k, k < ps.length → M.hwOkS (ps.getD k "") (hws k) ∧
      S.OsOk (M.scontract (ps.getD k "")) (oss k)) ∧
    (∀ k, k < ps.length → (hws k).faults = false ∧ (hws k).cpuFaults = false) ∧
    (∀ l ∈ w, S.DualLink (fun k => M.simage (ps.getD k "")) l) ∧
    S.SysRun (fun k => M.simage (ps.getD k "")) oss hws ps.length w trs dlv ∧
    (∀ k (i : Nat) (s : S.SState), (trs k)[i]? ≠ some (s, S.SEv.crash) ∧ (trs k)[i]? ≠ some (s, S.SEv.crashWarm)) ∧
    S.CallersBelow (fun k => M.simage (ps.getD k "")) w ∧ g ≠ [] ∧
    ∀ p ∈ g, p.1 < ps.length ∧
      ¬ S.PendingAtEndS (fun k => M.simage (ps.getD k "")) oss hws trs p.1 p.2 ∧ ∃ p' ∈ g,
      S.WaitsOnS (fun k => M.simage (ps.getD k "")) oss hws w trs dlv p.1 p'.1 p.2
/-- S-run ends and the explaining A run agree on started/ended contexts and each running thread's domain: every S thread
    attributed to a program context matches started/ended/domain at the end, and every started context besides `0`
    (attributed by start only absent an entry line) has its thread. Registers/PCs/memory untied (the crash counter
    already shows in exchanges); layouts have no trusted correspondence. A twice-spawned context would have two S
    threads against one A `ended` flag; once-per-start legs exclude it. A thread under pending stop counts as ended, as
    forced-out is `ended` on A from `.preempt` on: on S the exchange is at the stop call, `done` only at the later
    `stopNow`, so a finite pending-window run matches via the pending stop, not `done`. -/
def CodeModel.EndRel (M : CodeModel) (p : String) (tr : S.STrace) (s : S.SState) (u : CSys) : Prop :=
  ∀ c, (M.decl p).outside c = false → (M.sdeclOf p).device c = false →
    (∀ k t, s.threads k = some t → (M.simage p).decl.ctxOf t.entry = some c →
       u.ref.started c = true ∧ (t.done || (s.stopping.map Prod.fst).contains k) = u.ref.ended c ∧
       S.DomainAtEnd tr (M.simage p) k t (u.ref.dom c)) ∧
    (c ≠ 0 → u.ref.started c = true → ∃ k t, s.threads k = some t ∧
       (M.simage p).decl.ctxOf t.entry = some c ∧
       (t.done || (s.stopping.map Prod.fst).contains k) = u.ref.ended c ∧
       S.DomainAtEnd tr (M.simage p) k t (u.ref.dom c))
/-- `p` runs on S as meant: every S run (contract-keeping OS, row-admitted hardware) exchanges with the outside, in one
    order context by context, what some A run does, and each program context realises the same marked operations in
    order (ends/domains tied by `EndRel`). Plain memory behaviour between marks is not tied (no register/PC/memory
    correspondence yet). Forward: outside-step values untied (backward demands byte equality); host-call stores tied. An
    S trap has no A image, so forward runs have none. (Full discussion in PERFECT-MODEL §7.) -/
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
      (es.filterMap fun e => match e with
        | some (.glitch c ..) => some c | some (.glitchPc c ..) => some c | _ => none) =
        (tr.filterMap fun q => match q.2 with
          | .glitch k _ _ => (q.1.threads k).bind fun t => (M.simage p).decl.ctxOf t.entry
          | .glitchPc k _ _ _ _ => (q.1.threads k).bind fun t => (M.simage p).decl.ctxOf t.entry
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
