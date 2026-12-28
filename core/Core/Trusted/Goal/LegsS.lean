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
/-- The declarations of program `p` in machine S's terms, as the trusted base reads them from its text (context of each
    start address from the declared entries; recovery reads durable memory in eight-byte words). -/
def CodeModel.sdeclOf (M : CodeModel) (p : String) : S.SDecl :=
  let d := Decl.ofText p
  { ctxOf := M.srules.ctxOf p (familiesOfText p), outside := fun c => d.outside c && decide (c < 2 ^ 64),
    domain0 := domainsOfText p, level := d.level,
    clearance := d.clearance, memLimit := d.memLimit, budget := d.budget, share := d.share,
    holdLimit := d.holdLimit, reach := d.reach, release := d.release, reveal := d.reveal, protocol := d.protocol,
    session := d.session, ctDuration := d.constDuration, recover := fun b => d.recover (fun l => S.read64 b (8 * l)),
    deterministic := d.deterministic, faults := d.faults, random := d.random, items := d.items, ends := d.ends,
    terminates := d.terminates, endless := d.endless, expected := d.expected, privacy := d.privacy, guess := d.guess,
    qlabel := labelOfText p, durable := durableOfText p, switches := d.switches,
    device := fun c => (devicesOfText p).any fun dv => dv.2.1 == c, channel := d.channel,
    openFrequency := opensFrequency p, openTiming := opensTiming p,
    locks := M.lockMemory p }
/-- The host contract `p` names in the catalogue; a text that names none has the generic one. -/
def contractOf (p : String) : S.OsContract := (S.osCatalogue (osOfText p)).getD S.genericContract
/-- The memory `p` is loaded with: what its image asks for, in whole pages of the user range; a file that asks for
    anything else is loaded without. -/
def CodeModel.loaded (M : CodeModel) (p : String) : List (Nat × Nat) :=
  let page := (contractOf p).io.pageBytes
  ((M.ownMemory p).filter fun r => 2 ^ 32 ≤ r.1 ∧ r.1 % page = 0 ∧ r.2 % page = 0 ∧ r.1 + r.2 ≤ 2 ^ 47).toList
/-- `p`'s selected host contract, the text's durable region being the persistently backed memory (every
    other byte is lost at a crash); no contract named selects index `0` (`osOfText` folds from `0`), the
    generic contract — so the default does apply to such a text. -/
def CodeModel.scontract (M : CodeModel) (p : String) : S.OsContract :=
  { contractOf p with
    persistent := fun x => match durableOfText p with
      | some (b, n) => decide (8 * b ≤ x ∧ x < 8 * b + 8 * n)
      | none => false,
    freshRandom := (rowsOfText p).contains 17,
    fairSched := (rowsOfText p).contains 19,
    zeroesMaps := (rowsOfText p).contains 31,
    signals := !(rowsOfText p).contains 22,
    clock := (rowsOfText p).contains 28,
    loaded := M.loaded p }
/-- The image of program `p` on machine S: the code its rules produce, with its declarations and the
    classification of system calls of its host contract. -/
def CodeModel.simage (M : CodeModel) (p : String) : S.SImage :=
  M.srules.image p (M.sdeclOf p) (M.scontract p)
/-- Program `p`'s rows on S: exactly its A rows, nothing added. Row 7 (`reliableCompute`) holds on S only
    where selected (every accepted text does, `GabbroGoal`); `hwOkS` then excludes a processor fault. The
    model's S image selects no row: a keyed hash it computes where A's code computes none must keep S's
    legs on hardware without the rows a keyed hash needs. -/
noncomputable def CodeModel.rowsOfS (M : CodeModel) (p : String) : List Nat :=
  M.rowsOf p
/-- The durable region of text `p` is mappable on S as the catalogue contracts map it (in words: positive size, a
    byte base `8 * b` at the start of a page and at or above `2 ^ 32`, and a byte end at or below `2 ^ 47`): a condition
    of the target S, so it stands with the goal over S and not among the language's declarations. -/
def durableMappableS (p : String) : Prop :=
  ∀ b n, some (DeclLine.durable b n) ∈ declsOf p → 0 < n ∧
    (contractOf p).io.pageBytes ∣ 8 * b ∧ 2 ^ 29 ≤ b ∧ b + n ≤ 2 ^ 44

/-- S hardware admitted by `p`'s selected rows (`rowsOfS`): a choice those rows admit, clause by clause below (the
    pages of its host contract, image below `2 ^ 32`, faults/crashes, timing and speculation fields, confinement,
    buffered stores, rows 7/18/20 bound to their fields, rows 24–27 bound to their fields where selected — every
    accepted text selects all four, so on S none of those steps occurs; `S.OutsideKeeps` removes the runs in which an
    undeclared party accesses memory or a confined one does through no open window, which rows 24 and 0 justify); row
    22 binds the contract (`scontract`: no signal ends a blocking call where it is selected); rows 28–30 bound to
    their fields where selected (a monotonic clock, stable hardware, no partial reset), and a partitioned shared
    memory system where rows 1 or 2 are selected). Row 28 binds the contract too (`S.OsOk.timeForward`); a `clockJump`
    step of S is occurrence-only. No counter exposed, no supervisor access: duties in PERFECT-MODEL §7. -/
def CodeModel.hwOkS (M : CodeModel) (p : String) (hw : S.SHw) : Prop :=
  ∃ h, (∀ i ∈ M.rowsOfS p, (catalogue i).holds h) ∧ h.PlatformOk ∧ (hw.freeTold = fun _ _ => false) ∧ hw.hash = h.hash
    ∧ hw.mac = h.mac ∧
    hw.keyOf = h.keyOf ∧ hw.pageBytes = 8 * h.pageWords ∧ hw.pageBytes = (contractOf p).io.pageBytes ∧
    (hw.crashes = true → h.crashes = true) ∧
    (hw.faults = true → h.faults = true) ∧ (hw.cpuFaults = true → h.cpuFaults = true) ∧
    (∀ i, hw.retAddr i < 2 ^ 32) ∧
    (∀ i j, ((M.simage p).code i).isSome → ((M.simage p).code j).isSome → i < j → hw.retAddr i < hw.retAddr j) ∧
    (5 ∈ M.rowsOfS p → hw.doit = true ∧ hw.valPrefetch = false) ∧
    (h.fixedFreq = true → hw.fixedFreq = true) ∧
    ((∃ i ∈ M.rowsOfS p, i % 32 = 10) → hw.specBarrier = true) ∧ ((∃ i ∈ M.rowsOfS p, i % 32 = 15) → hw.sampling =
      false ∧ hw.divStaleSafe = true) ∧
    ((∃ i ∈ M.rowsOfS p, i % 32 = 12) → hw.specFollowsCode = true ∧ hw.rsbSafe = true ∧
      hw.bhiSafe = true ∧ hw.storeBypass = false) ∧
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
/-- What context `c` shows in a run of A and in a trace of S: its marked operations, and what it exchanged with the
    outside, in order. -/
def aShown (es : List (Option CEv)) (c : Ctx) : List (Nat × Nat) × List (Nat × Bool × Nat × Nat × Nat × List Nat) :=
  (aMarksOf (emitted CEv.emit es) c, (aExchangesAll (emitted CEv.emit es)).filter (·.1 == c))
def sShown (img : S.SImage) (tr : S.STrace) (c : Nat) :
    List (Nat × Nat) × List (Nat × Bool × Nat × Nat × Nat × List Nat) :=
  (sMarksOf img tr c, (S.exchangesAll img tr).filter (·.1 == c))
/-- The start of A with the words `w` found in the durable region of `p`, everything else as in `CodeModel.init`. -/
def CodeModel.initFrom (M : CodeModel) (p : String) (w : Loc → Nat) : CSys :=
  { M.init p with ref := State.at (M.initDom p) (durableOfText p) w }
/-- The start of A that matches the start `s₀` of S: its durable words are the bytes the host left there
    (`Os.startDurable`, free as on a disk used before), eight to a word. -/
def CodeModel.initOn (M : CodeModel) (p : String) (s₀ : S.SState) : CSys :=
  M.initFrom p fun l => S.read64 s₀.durable (8 * l)
/-- In the run of A along `es` to `u`, the outside answers only questions asked, as an input call of S does: every
    answer comes after its context asked its question, with no crash and no other answer to that question for that
    context between, and it comes where the context, not yet ended, reads it: at a `take` of the question, or at an
    effect that cites the answer (`Instr.answerRead`). An answer that comes earlier is seen by nothing before that
    place, and one to an ended context by nothing at all, so a run with it differs only in where an answer nobody has
    looked at arrives; every leg over A binds it too. An image needs one system call for a question, at the `take`.
    One that looks once and ignores a later answer realises none of a program that looks again. A question may stay
    without an answer: its context goes on as A's `take` lets it, and so must a thread of S (`S.SStep.miss`). -/
def CodeModel.AnswersAsked (M : CodeModel) (p : String) (h : Hw) (u₀ : CSys) (es : List (Option CEv)) (u : CSys) :
    Prop :=
  ∀ es₁ c m es₂, es = es₁ ++ some (.env (.recv c m)) :: es₂ → ∃ j : Nat,
    (emitted CEv.emit es₁)[j]? = some (Step.ask c m.qid) ∧
    (∀ (k : Nat) st, j < k → (emitted CEv.emit es₁)[k]? = some st →
      st ≠ .crash ∧ st ≠ .crashWarm ∧ ∀ m', st = .recv c m' → m'.qid ≠ m.qid) ∧
    ∃ v i q, ReachesBy (M.step p h) u₀ es₁ v ∧
      ReachesBy (M.step p h) v (some (.env (.recv c m)) :: es₂) u ∧
      (M.code p).instr (v.ctl c).pc = some i ∧ i.answerRead = some q ∧ (v.ctl c).reg q = m.qid ∧ v.ref.ended c = false

/-- The questions `q` context `c` asked in a run of A since its last crash. -/
def asksOpen (run : Run) (c q : Nat) : Nat :=
  run.foldl (fun n st => match st with
    | .crash | .crashWarm => 0
    | .ask c' q' => if c' = c ∧ q' = q then n + 1 else n
    | _ => n) 0
/-- The answers to `q` context `c` got in a list of exchanges since its last crash. -/
def answersIn (l : List (Nat × Bool × Nat × Nat × Nat × List Nat)) (c q : Nat) : Nat :=
  l.foldl (fun n e => if e = crashExchange then 0
    else if (e.1, e.2.1, e.2.2.1, e.2.2.2.1) = (c, false, 0, q) then n + 1 else n) 0
/-- A thread of context `c` asks the outside the question `q` at step `i`: a call that is answered, a look that finds
    nothing, a wait at the call, or a signal that ends it. -/
def sAsks (img : S.SImage) (tr : S.STrace) (i c q : Nat) : Prop :=
  ∃ s e k t, tr[i]? = some (s, e) ∧ s.threads k = some t ∧ img.decl.ctxOf t.entry = some c ∧
    ((∃ n args r ps, e = .call k n args r ps ∧ img.io.input n args = some q) ∨
      (e = .miss k ∨ e = .wait k ∨ e = .intr k) ∧ img.io.input (t.reg .rax) t.args = some q)
/-- A thread of S asks only what its context asked in the run of A: at every ask of S the run of A has come to a point,
    in the same start and with no exchange S has not made yet, at which the context has asked the question more often
    than it was answered. So a look that finds nothing hides no question from the comparison, and no image looks where
    nothing is asked. -/
def CodeModel.AsksAsA (M : CodeModel) (p : String) (tr : S.STrace) (es : List (Option CEv)) : Prop :=
  ∀ i c q, sAsks (M.simage p) tr i c q → ∃ m,
    let seen := S.exchangesAll (M.simage p) (tr.take i)
    let done := (aExchangesAll (emitted CEv.emit (es.take m))).filter (fun e => !(M.sdeclOf p).device e.1)
    done <+: seen ∧ done.count crashExchange = seen.count crashExchange ∧
      answersIn seen c q < asksOpen (emitted CEv.emit (es.take m)) c q
/-- The run of A along `es` to `u` explains the trace `tr` of S that ends in `s`: no more words hit by faults of memory,
    the same faults of registers, the same exchanges with the outside in the same order, the same marked operations of
    each context, the same contexts started and ended, every question S asks (`AsksAsA`), and every byte a party reads
    or writes in memory it shares with the program, at the same place, in the order of that party. -/
def CodeModel.Matches (M : CodeModel) (p : String) (tr : S.STrace) (s : S.SState) (u₀ : CSys)
    (es : List (Option CEv)) (u : CSys) : Prop :=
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
    sMarksOf (M.simage p) tr c = aMarksOf (emitted CEv.emit es) c) ∧
  M.EndRel p tr s u ∧ M.AsksAsA p tr es ∧
  ∀ party, (M.decl p).outside party = true ∨ (M.sdeclOf p).device party = true →
    List.Forall₂ ExplainsByte (sPartySees (M.simage p) tr party) (aPartySees u₀.ref (emitted CEv.emit es) party)
/-- On the fair infinite run `st`, `lb` of S the thread `k` of context `c` neither ends nor shows anything from step `n`
    on: it waits at an input call the host never answers, looks for an answer again and again, or computes. -/
def CodeModel.StandsStillS (M : CodeModel) (p : String) (os : S.Os) (hw : S.SHw) (st : Nat → S.SState)
    (lb : Nat → S.SEv) (k c n : Nat) : Prop :=
  S.OsOk (M.scontract p) os ∧ M.hwOkS p hw ∧ S.InfRun (M.simage p) os hw st lb ∧
  (∀ m, S.InEnvelope (M.simage p) (S.prefixOf st lb m)) ∧ S.Fair (M.simage p) os hw st lb ∧
  ∀ m, n ≤ m → (∃ t, (st m).threads k = some t ∧ t.done = false ∧ k ∉ (st m).stopping.map Prod.fst ∧
      (M.simage p).decl.ctxOf t.entry = some c) ∧
    sShown (M.simage p) (S.prefixOf st lb m) c = sShown (M.simage p) (S.prefixOf st lb n) c
/-- A has an infinite run, fair to every context but the devices (which on S are part of the host and may do nothing),
    that explains the whole run of S and nothing beyond it (`Matches`, again and again in both runs: the same answers to
    every context, no more faults, the same contexts ended), in which `c` runs on for ever after showing what its
    thread showed before step `n` and shows nothing more. -/
def CodeModel.MayStandStill (M : CodeModel) (p : String) (hw : S.SHw) (st : Nat → S.SState) (lb : Nat → S.SEv)
    (c n : Nat) : Prop :=
  ∃ h state label n', M.rowsHold p h ∧ h.hash = hw.hash ∧ h.mac = hw.mac ∧ h.keyOf = hw.keyOf ∧
    h.crashes = hw.crashes ∧ h.faults = hw.faults ∧ h.cpuFaults = hw.cpuFaults ∧
    IsInfRun (M.code p) (M.decl p) h (M.initOn p (st 0)) state label ∧
    (∀ d, (M.sdeclOf p).device d = false → (∀ i, ∃ j, i ≤ j ∧ Enabled (M.code p) (M.decl p) h (state j) d) →
      ∀ i, ∃ j, i ≤ j ∧ ActsAt label j d) ∧
    (∀ j, ∃ m i, j ≤ m ∧ j ≤ i ∧
      M.Matches p (S.prefixOf st lb m) (st m) (M.initOn p (st 0)) ((List.range i).map label) (state i)) ∧
    ∀ i, n' ≤ i → (state i).ref.started c = true ∧ (state i).ref.ended c = false ∧
      aShown ((List.range i).map label) c = sShown (M.simage p) (S.prefixOf st lb n) c
/-- A thread of S stands still for ever only where the context of A may. An image that waits where the program asks a
    bounded number of times and goes on is none: there A's context goes on in every such run. -/
def CodeModel.StallsAsA (M : CodeModel) (p : String) : Prop :=
  ∀ os hw st lb k c n, M.StandsStillS p os hw st lb k c n → M.MayStandStill p hw st lb c n
/-- `p` runs on S as meant, from every content of its durable region, the same in both runs (`initOn`): every S run
    (contract-keeping OS, row-admitted hardware) exchanges with the outside, in one order context by context, what some
    A run does, each program context realises the same marked operations in order (ends/domains tied by `EndRel`), and
    no thread asks what its context did not (`Matches`). Memory is tied where a party reads or writes it (`ExplainsByte`
    forward, byte equality backward), not elsewhere between marks (no
    register/PC/memory correspondence yet), and a thread stands still for ever only where A's context may (`StallsAsA`).
    Host-call stores are tied. An S trap has no A
    image, so forward runs have none. (Full discussion in PERFECT-MODEL §7.) -/
def CodeModel.SRealises (M : CodeModel) (p : String) : Prop :=
  (∀ os hw tr s, S.OsOk (M.scontract p) os → M.hwOkS p hw → S.SRun (M.simage p) os hw (S.SState.start os) tr s →
    S.OutsideKeeps tr (M.simage p) hw hw.confined → S.InEnvelope (M.simage p) tr →
    (∀ (i : Nat) st k rip t c, tr[i]? = some (st, S.SEv.exec k rip) → st.threads k = some t →
      (M.simage p).decl.ctxOf t.entry = some c → (M.sdeclOf p).device c = false) ∧
    ∃ h es u, M.rowsHold p h ∧ h.hash = hw.hash ∧ h.mac = hw.mac ∧ h.keyOf = hw.keyOf ∧ h.crashes = hw.crashes ∧
      h.faults = hw.faults ∧
      h.cpuFaults = hw.cpuFaults ∧ hw.pageBytes = 8 * h.pageWords ∧
      ReachesBy (M.step p h) (M.initOn p (S.SState.start os)) es u ∧
      M.Matches p tr s (M.initOn p (S.SState.start os)) es u) ∧
  (∀ w h es u, (∀ l, w l < 2 ^ 64) → M.rowsHold p h → ReachesBy (M.step p h) (M.initFrom p w) es u →
    WithinEnvelope (M.decl p) es →
    M.AnswersAsked p h (M.initFrom p w) es u →
    (∀ c d cap a shp, (M.decl p).outside c = true → Step.grant c d cap a shp ∉ emitted CEv.emit es) →
    (∀ c d cap shp, (M.decl p).outside c = true → Step.share c d cap shp ∉ emitted CEv.emit es) →
    h.cpuFaults = false →
    ∀ hw : S.SHw, M.hwOkS p hw → hw.keyOf = h.keyOf →
    hw.hash = h.hash → hw.mac = h.mac → hw.crashes = h.crashes → hw.faults = h.faults → hw.cpuFaults = h.cpuFaults →
    hw.pageBytes = 8 * h.pageWords →
    ∃ os tr s, S.OsOk (M.scontract p) os ∧ M.initOn p (S.SState.start os) = M.initFrom p w ∧
      S.SRun (M.simage p) os hw (S.SState.start os) tr s ∧
      S.OutsideKeeps tr (M.simage p) hw hw.confined ∧
      S.exchangesAll (M.simage p) tr =
        (aExchangesAll (emitted CEv.emit es)).filter (fun e => !(M.sdeclOf p).device e.1) ∧
      (∀ party, (M.decl p).outside party = true ∨ (M.sdeclOf p).device party = true →
        sPartySees (M.simage p) tr party =
          (aPartySees (M.initFrom p w).ref (emitted CEv.emit es) party).flatMap PartyAccess.bytes) ∧
      (∀ c, (M.decl p).outside c = false → (M.sdeclOf p).device c = false →
        sMarksOf (M.simage p) tr c = aMarksOf (emitted CEv.emit es) c) ∧ M.EndRel p tr s u) ∧
  (Code.ScOnly (M.code p) → ∀ os hw tr s, S.OsOk (M.scontract p) os → M.hwOkS p hw →
    S.SRun (M.simage p) os hw (S.SState.start os) tr s → ∀ (i : Nat) (st : S.SState) k rip o r,
      tr[i]? = some (st, S.SEv.exec k rip) →
      (M.simage p).code rip = some (.store o r) → (M.simage p).ann rip ≠ some .atomic) ∧
  M.StallsAsA p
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
  [∀ ℓ, S.Secure img os hw ℓ false, ∀ ℓ, S.Secure img os hw ℓ true,
   ∀ ℓ, S.ProbSecure img os { hw with freeTold := img.reveals } ℓ,
   S.ProbGuaranteesS img os hw, S.Deterministic img os os hw hw, S.SeqConsistent img os hw, S.Portable img os hw,
   S.Progresses img os hw, S.SharesKept img os hw, S.Continues img os hw, S.RefinesIdealS img os hw, S.EffectsFaithful
     img os hw,
   S.FaultsMasked img os hw, S.Finishes img os hw]

end Gabbro.Core.Goal
