module

public import Core.Trusted.Goal.LegsS
public import Core.Trusted.Decl.Elaborate
public import Core.Trusted.Goal.StatementNonVacuous

/-
  The goal statement: the model is not degenerate (`CodeModel.NonVacuous`), and every accepted program keeps
  every leg over A, B and S (`GabbroLegs`); `GabbroGoal` is the two together. The model and the legs are in
  `Goal.Legs` and `Goal.LegsS`.
-/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
/-- Every leg of the goal over the trusted base for the model `M`, under the one catalogue of rows (and the program's
    own code ends below its declared device base, so no device program replaces any of it). Named apart from
    `NonVacuous`, so that a stage of the language too small for it still has a statement that says something. -/
def GabbroLegs (M : CodeModel) : Prop :=
  (∀ p, M.accepts p → DeclsWellFormed p) ∧
  (∀ p, M.accepts p → WellFormedText p) ∧
  (∀ p, M.accepts p → (stripText? 0 p.toList).isSome) ∧
  (∀ p, M.accepts p → AdmissibleStart (M.start p)) ∧
  -- The loader is judged separately: `LoaderOkFreeCtl M.loadFree` says it hands over every declared start,
  -- durable contents and entry controls (top labels) unchanged, so a loader that rewrites contents, drops a
  -- region or labels below top fails here. A program caught reading an entry register or free contents is
  -- caught by the free-start legs below, not here (no leg reads `M.loadFree`).
  (LoaderOkFreeCtl M.loadFree) ∧
  -- The unconditional site-map pinning below, with the range property of `siteOfAddr`, bounds every named site.
  (∀ p, M.elaborate p = Gabbro.Core.Ref.elaborateText p) ∧
  -- No row is added for a program: its selection syntax is part of the text (`declare consttime n` selects
  -- row `32 * n + 6`; no `declare os` selects generic contract `0`). `alwaysRows` always; row 3 without a
  -- fault envelope; a `bounded` row (`32 * m + 4`) with a declared budget or hold limit; row 17 with a
  -- random question or guessing bound; rows 10, 12, 15, 23 with a keyed
  -- operation/allocation; rows 12, 15 with a secret (below); row `32 * c` per outside party; rows 13, 21,
  -- 22 with a device/outside party; row 20 with a session. Then `cpuFaults = false` follows through
  -- `rowsHold`, and `faults = false` only without an envelope: an enveloped text carries it in its legs.
  -- Row 29 (`stableHw`): every row field holds over the whole run (no microcode or firmware change of
  -- the speculation or fault fields), so no selected row is silently switched off mid-run; the frequency may
  -- move (`noise`), except where rows 1, 2 or 37 fix it.
  -- Row 30 (`noPartialReset`): no started context, program or device, is reset
  -- mid-run while the rest runs on (a watchdog reset of one program context is a partial reset
  -- as much as a device FLR), and no restart leaves device state alive.
  -- Rows 24 to 27: no undeclared access (`noUndeclaredAccess`), resident private memory
  -- (`residentPrivate`), no physical observation (`noPhysicalObservation`) and no restore
  -- (`noRestore`). Without a row one step per machine under the same guard occurs on A, B and S
  -- (the effects differ per machine; see `Goal.Legs`) and breaks
  -- a leg (`MemorySafe`, `Typed`, `CryptoHygienic` resp. `MemSafe`, `CryptoHygiene` on S), so
  -- every accepted text selects all four rows, whatever it holds. Row 31 (`zeroesFresh`):
  -- without it a fresh allocation's contents are the free memory contents, and a text may
  -- read unwritten contents it must not see.
  (∀ p, M.accepts p → ∀ i ∈ alwaysRows, i ∈ M.rowsOf p) ∧
  -- Row 28 (`monotonicClock`) with a clock read:
  -- a reading then stays below `2 ^ 64` and goes forward within a start, as the clock legs state it; without it
  -- a `clockJump` step may move the clock backwards.
  (∀ p, M.accepts p → (∃ pc r, (M.code p).instr pc = some (.clock r)) → 28 ∈ M.rowsOf p) ∧
  -- A text with a durable region never assumes `noCrash` (row 8): its legs then bind on runs with crashes, which are
  -- its real histories of starts, so the contents a start finds carry the label, kind and nonces of the earlier one.
  -- It selects row 11 (`persistAtomic`): A and B restart with whole words, so where a crash may leave a torn one an
  -- S run that shows it has no run there (`SRealises`), nor on a processor that tears no word (`S.Portable`).
  (∀ p, M.accepts p → durableOfText p ≠ none → 8 ∉ M.rowsOf p ∧ 11 ∈ M.rowsOf p) ∧
  (∀ p, M.accepts p → (∃ ch q side ts, (M.decl p).session ch = some (q, side, ts)) →
    20 ∈ M.rowsOf p) ∧
  (∀ p, M.accepts p → (M.decl p).faults = none → 3 ∈ M.rowsOf p) ∧
  (∀ p, M.accepts p →
    ((∃ c n, (M.decl p).budget c = some n) ∨ (∃ l n, (M.decl p).holdLimit l = some n)) →
    ∃ m, 32 * m + 4 ∈ M.rowsOf p) ∧
  (∀ p, M.accepts p → (∃ q, (M.decl p).random q ≠ []) → 17 ∈ M.rowsOf p) ∧
  (∀ p, M.accepts p → (∃ q a b k, (M.decl p).guess q = some (a, b, k)) → 17 ∈ M.rowsOf p) ∧
  (∀ p, M.accepts p →
    ((∃ pc r k d pu, (M.code p).instr pc = some (.mac r k d pu)) ∨
      (∃ pc k n pu al, (M.code p).instr pc = some (.crypto k n pu al)) ∨
      (∃ pc k d, (M.code p).instr pc = some (.wrap k d)) ∨
      (∃ pc k sz lb pu ly ex, (M.code p).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
      ∃ pc k st sz lb pu ly ex, (M.code p).instr pc =
        some (.allocS k st sz lb 1 pu ly ex)) →
    TimingStated p ∧ 10 ∈ M.rowsOf p ∧ 12 ∈ M.rowsOf p ∧ 15 ∈ M.rowsOf p ∧ 23 ∈ M.rowsOf p ∧ FrequencyStated p) ∧
  -- A text holding a secret (any label above zero: of a question, a party, a domain, a channel, an allocation (durable
  -- contents keep that of theirs) or a send; a random answer, a bound or a constant-time comparison) selects rows
  -- 12, 15 and the blind S contract `os 1`. The trigger overapproximates deliberately. It and a keyed operation also
  -- select rows 5 and 37, or the text names that channel open, through the time of operands or through the frequency
  -- alone (`TimingStated`, `FrequencyStated`): then S's timed legs leave out exactly the operands (`S.observe`), and,
  -- with the timing open, the two-run legs over A and B ask that no operand moves a duration (`timeKept`).
  (∀ p, M.accepts p →
    ((∃ q, labelOfText p q ≠ 0) ∨
      (∃ c, (M.decl p).clearance c ≠ 0) ∨
      (∃ d, (M.decl p).level d ≠ 0) ∨
      (∃ n, (M.decl p).channelLevel n ≠ 0) ∨
      (∃ q, (M.decl p).random q ≠ []) ∨
      (∃ q a b, (M.decl p).privacy q = some (a, b)) ∨
      (∃ q a b k, (M.decl p).guess q = some (a, b, k)) ∨
      (∃ pc k sz lb kd pu ly ex, (M.code p).instr pc = some (.alloc k sz lb kd pu ly ex) ∧ lb ≠ 0) ∨
      (∃ pc k st sz lb kd pu ly ex, (M.code p).instr pc = some (.allocS k st sz lb kd pu ly ex) ∧
        lb ≠ 0) ∨
      (∃ pc k st pg lb pu, (M.code p).instr pc = some (.allocP k st pg lb pu) ∧ lb ≠ 0) ∨
      (∃ pc q pl lb ch rel au, (M.code p).instr pc = some (.send q pl lb ch rel au) ∧ lb ≠ 0) ∨
      ∃ pc r a b, (M.code p).instr pc = some (.ctEq r a b)) →
    TimingStated p ∧ 12 ∈ M.rowsOf p ∧ 15 ∈ M.rowsOf p ∧ osOfText p = 1 ∧ FrequencyStated p) ∧
  -- Every declared outside party and device (its bus side) is confined (row `32 * c`): it touches only cells it holds.
  (∀ p c, M.accepts p → (M.decl p).outside c = true → 32 * (c % 2 ^ 64) ∈ M.rowsOf p) ∧
  -- A text with a device/outside party (writes through handles/cached translations) selects rows 9, 13, 21, 22
  -- and 30: multi-copy atomicity (so the B-to-A sequential-consistency coupling below is
  -- unconditional), coherence, a translation-cache flush at revocation, no host stop/preemption of a single
  -- context, and no partial reset (`noPartialReset`, always above): no reset, offline or suspend
  -- resets one started context mid-run while the rest runs on, and no restart leaves device state alive.
  (∀ p, M.accepts p → (devicesOfText p ≠ [] ∨ (∃ c, (M.decl p).outside c = true)) →
    9 ∈ M.rowsOf p ∧ 13 ∈ M.rowsOf p ∧ 21 ∈ M.rowsOf p ∧ 22 ∈ M.rowsOf p ∧ 30 ∈ M.rowsOf p) ∧
  -- The per-run legs hold under the declared fault envelope, on faulting hardware included (`WithinEnvelope`).
  (∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false → ∀ {es u}, ReachesBy (M.step p h) (M.init p) es u →
    WithinEnvelope (M.decl p) es → M.AGuarantees p h es) ∧
  -- The A legs hold from every catalogue-conformant start at the text's declared domains and
  -- durable region, durable contents, entry registers and timing-cell state free, not only from
  -- the model's own empty start: a program may not read its first durable contents or its entry
  -- registers as if they were fresh. The same freedom holds at every crash restart inside a run
  -- (`CStep.env` restarts from a `RestartCtlOk` control with free timing-cell state).
  (∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl) (ua : Nat → Nat), AdmissibleStart s → s.dom = M.initDom p →
      s.durRegion = durableOfText p → AdmissibleCtl (M.code p) ctl → ∀ {es u},
        ReachesBy (M.step p h) ⟨s, ctl, ua, []⟩ es u → WithinEnvelope (M.decl p) es →
        M.AGuaranteesFrom p h s es) ∧
  (∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false → ∀ x, M.execsB p h x →
    WithinEnvelopeB (M.decl p) x → M.BGuarantees p h x) ∧
  -- The B legs hold from every admissible free entry control and start image, as A's do from free entry states (the
  -- recovery invariant on both from the contents that satisfy it, `Decl.recoverFrom`).
  (∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false →
    ∀ t0 (img ua0 : Nat → Nat), AdmissibleTCtl (M.code p) t0 → ∀ x, M.execsBFrom p h t0 img ua0 x →
      WithinEnvelopeB (M.decl p) x → M.BGuaranteesOf p ((M.decl p).recoverFrom img) h x) ∧
  -- The A-to-B reading coupling, canonical and from every free start at its start image: the same
  -- execution, read from the corresponding start (`s.durable`, `ua`, a `t0` agreeing with `ctl`, `CtlAgrees`).
  ((∀ p h, M.accepts p → M.rowsHold p h → ∀ x, M.execsA p h x → M.execsB p h x) ∧
    (∀ p h, M.accepts p → M.rowsHold p h → ∀ (s : State) (ctl : Ctx → Ctl) (ua : Nat → Nat),
      AdmissibleStart s → s.dom = M.initDom p → s.durRegion = durableOfText p →
      AdmissibleCtl (M.code p) ctl → ∀ x, M.execsAFrom p h s ctl ua x →
      ∃ t0, CtlAgrees ctl t0 ∧ AdmissibleTCtl (M.code p) t0 ∧ M.execsBFrom p h t0 s.durable ua x)) ∧
  (∀ p h, M.accepts p → M.rowsHold p h → h.faults = false → h.cpuFaults = false → timeKept p h → ∀ ℓ,
    M.SecureA p h ℓ ∧ M.Secure p h ℓ (M.execsB p) ∧
    ProbNoninterferent (M.code p) (M.decl p) h.simulated (M.init p) ℓ (M.lowObs p h.simulated ℓ) ∧
    ProbNoninterferentB (M.execsB p h.simulated) (M.decl p) (M.initDom p) ℓ (M.lowObsB p h.simulated ℓ) h.freshRandom) ∧
  -- The relational and probabilistic legs hold from every free start on both machines, under the
  -- same fault gates as the canonical legs: secrecy under `faults = false`, the probabilistic
  -- guarantees under `cpuFaults = false`, for adversaries within the fault envelope.
  (∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false → ∀ ℓ
    (s : State) (ctl : Ctx → Ctl) (ua : Nat → Nat) (t0 : Ctx → TCtl) (img ua0 : Nat → Nat),
    AdmissibleStart s →
    s.dom = M.initDom p → s.durRegion = durableOfText p → AdmissibleCtl (M.code p) ctl →
    AdmissibleTCtl (M.code p) t0 →
    (h.faults = false → timeKept p h → M.SecureAFrom p h ℓ ⟨s, ctl, ua, []⟩ s ∧
      M.Secure p h ℓ (fun h => M.execsBFrom p h t0 img ua0) ∧
      ProbNoninterferent (M.code p) (M.decl p) h.simulated ⟨s, ctl, ua, []⟩ ℓ (M.lowObsFrom p h.simulated ℓ ⟨s, ctl,
        ua, []⟩ s) ∧
      ProbNoninterferentB (M.execsBFrom p h.simulated t0 img ua0) (M.decl p) (M.initDom p) ℓ
        (M.lowObsBFrom p h.simulated ℓ (M.execsBFrom p h.simulated t0 img ua0)) h.freshRandom) ∧
    ProbGuarantees (M.code p) (M.decl p) h ⟨s, ctl, ua, []⟩ ℓ (WithinEnvelope (M.decl p)) (timeKept p h) ∧
    ProbGuaranteesB (InEnvelopeB (M.decl p) (M.execsBFrom p h t0 img ua0)) (M.decl p) h.outsideTouches h.wall h.isolated
      h.freshRandom ℓ (M.initDom p) (timeKept p h)) ∧
  -- From here on every leg on what runs do binds within the fault envelope, as the per-run legs do: past it the copies
  -- that mask a fault are wrong together, and an address, a lock or a loop count read from memory is anything. The
  -- coupling of A to B and the portability of A and B hold without it: they compare machines, whatever the program
  -- does. Portability of S holds within it only (`S.Portable`): past it a fault may turn the private words of two
  -- threads into shared ones, their loads then pass their buffered stores where the buffer is deep, and hardware that
  -- holds one store has no run with that outcome.
  (∀ p h, M.accepts p → M.rowsHold p h → M.RefinesA p h (M.init p) ∧
    IdealRun.RefinesIdeal (implB (InEnvelopeB (M.decl p) (M.execsB p h)) (M.decl p).outside (durableOfText p)) [] ∧
    (∀ (s : State) (ctl : Ctx → Ctl) (ua : Nat → Nat), AdmissibleStart s → s.dom = M.initDom p →
      s.durRegion = durableOfText p → AdmissibleCtl (M.code p) ctl →
      M.RefinesA p h ⟨s, ctl, ua, []⟩)) ∧
  -- Fairness is row 19: every accepted text selects it, and the fields are the named assumption that
  -- real runs are fair -- no step reads them, and no `h.fair` gate stands before a leg. The legs
  -- quantify over fair runs themselves (`FairRun`/`Fair` for progress, `BoundedFairRun`/`BoundedFair`
  -- with every positive bound for shares; no leg takes `fairBound`/`os.fairBound` as its bound, the
  -- legs are stronger); row 19 names the platform's duty that the runs it produces are such runs
  -- (`Hw.fair`/`Hw.fairBound`, `Os.fairSched`/`Os.fairBound` on S).
  (∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false → ∀ state label,
    IsInfRun (M.code p) (M.decl p) h (M.init p) state label → FairRun (M.code p) (M.decl p) h state label →
    M.Progresses p state label) ∧
  (∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false → M.Continues p h) ∧
  (∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false →
    ProgressesB (InEnvelopeB (M.decl p) (M.execsB p h)) (M.code p) h
    (fun c => (M.decl p).outside c || deviceCtx p c)
    (deviceCtx p) (M.decl p).delivers h.lineDelivered) ∧
  -- Every context that is not declared endless ends in each fair run, on A and on B; on S it is a leg of `sImageList`.
  (∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false → ∀ state label,
    IsInfRun (M.code p) (M.decl p) h (M.init p) state label → FairRun (M.code p) (M.decl p) h state label →
    M.Finishes p state label) ∧
  (∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false →
    FinishesB (InEnvelopeB (M.decl p) (M.execsB p h)) (M.code p) h (fun c => (M.decl p).outside c || deviceCtx p c)
    (deviceCtx p) (M.decl p).endless (M.decl p).delivers h.lineDelivered) ∧
  -- Progress, ends and continuation hold from every free start on both machines.
  (∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl) (ua : Nat → Nat) (t0 : Ctx → TCtl) (img ua0 : Nat → Nat),
    AdmissibleStart s →
    s.dom = M.initDom p → s.durRegion = durableOfText p → AdmissibleCtl (M.code p) ctl →
    AdmissibleTCtl (M.code p) t0 →
    (∀ state label, IsInfRun (M.code p) (M.decl p) h ⟨s, ctl, ua, []⟩ state label →
      FairRun (M.code p) (M.decl p) h state label → M.Progresses p state label ∧ M.Finishes p state label) ∧
    M.ContinuesFrom p h ⟨s, ctl, ua, []⟩ ∧
    ProgressesB (InEnvelopeB (M.decl p) (M.execsBFrom p h t0 img ua0)) (M.code p) h
      (fun c => (M.decl p).outside c || deviceCtx p c)
      (deviceCtx p) (M.decl p).delivers h.lineDelivered ∧
    FinishesB (InEnvelopeB (M.decl p) (M.execsBFrom p h t0 img ua0)) (M.code p) h
      (fun c => (M.decl p).outside c || deviceCtx p c)
      (deviceCtx p) (M.decl p).endless (M.decl p).delivers h.lineDelivered) ∧
  -- Sequential consistency, unconditional for accepted texts: a text with outside or device
  -- writers selects row 9 (`multiCopyAtomic`, above), so `rowsHold` gives `h.mca = true`
  -- whenever an outside write can occur (and without one the coupling needs no premise). It couples
  -- every context that is no outside party; outside parties buffer their own stores as they like.
  (∀ p h, M.accepts p → M.rowsHold p h → Code.ScOnly (M.code p) → Code.ClockFree (M.code p) →
    ∀ x, M.execsB p h x → WithinEnvelopeB (M.decl p) x → ∃ y, M.execsA p h y ∧
      SameThreadsComm (M.decl p).outside x y) ∧
  (∀ p h h', M.accepts p → M.rowsHold p h → M.rowsHold p h' → h.confined = h'.confined → h.hash = h'.hash → h.mac =
    h'.mac → h.keyOf = h'.keyOf →
    h.faults = h'.faults → h.cpuFaults = h'.cpuFaults → h.crashes = h'.crashes → h.pageWords = h'.pageWords →
      Code.ClockFree (M.code p) →
    (∀ x, M.execsA p h x → ∃ y, M.execsA p h' y ∧ SameThreads Ev.untimed x y) ∧
    ((h'.mca = true → h.mca = true) → ∀ x, M.execsB p h x → ∃ y, M.execsB p h' y ∧ SameThreads Ev.untimed x y)) ∧
  (∀ p h h', M.accepts p → M.rowsHold p h → M.rowsHold p h' → (M.decl p).deterministic = true → h.cpuFaults = false →
    h'.cpuFaults = false → DeterministicRuns (fun h => InEnvelopeB (M.decl p) (M.execsA p h)) (M.decl p).outside h h' ∧
      DeterministicRuns (fun h => InEnvelopeB (M.decl p) (M.execsB p h)) (M.decl p).outside h h') ∧
  -- The source policy is row 17 (`h.freshRandom`,
  -- passed to B): the legs bind once-per-ask only there (on S the structural `OnceS` (always,
  -- and implied by `ValidSF`)),
  -- and draw a random answer's payload afresh at the declared weights only there; without it the
  -- payload is the adversary's (on S, the host's answer under the selected contract).
  (∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false → ∀ ℓ,
    ProbGuarantees (M.code p) (M.decl p) h (M.init p) ℓ (WithinEnvelope (M.decl p)) (timeKept p h) ∧
      ProbGuaranteesB (InEnvelopeB (M.decl p) (M.execsB p h)) (M.decl p) h.outsideTouches h.wall h.isolated
        h.freshRandom ℓ (M.initDom p) (timeKept p h)) ∧
  (∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false →
    SharesKept (M.code p) (M.decl p) h (M.init p) (deviceCtx p) (WithinEnvelope (M.decl p)) ∧
      SharesKeptB (InEnvelopeB (M.decl p) (M.execsB p h)) (M.code p) h (fun c => (M.decl p).outside c || deviceCtx p c)
      (deviceCtx p) (M.decl p).share (M.decl p).delivers h.lineDelivered) ∧
  -- Shares and determinism hold from every free start on both machines.
  (∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl) (ua : Nat → Nat) (t0 : Ctx → TCtl) (img ua0 : Nat → Nat),
    AdmissibleStart s →
    s.dom = M.initDom p → s.durRegion = durableOfText p → AdmissibleCtl (M.code p) ctl →
    AdmissibleTCtl (M.code p) t0 →
    SharesKept (M.code p) (M.decl p) h ⟨s, ctl, ua, []⟩ (deviceCtx p) (WithinEnvelope (M.decl p)) ∧
    SharesKeptB (InEnvelopeB (M.decl p) (M.execsBFrom p h t0 img ua0)) (M.code p) h
      (fun c => (M.decl p).outside c || deviceCtx p c)
      (deviceCtx p) (M.decl p).share (M.decl p).delivers h.lineDelivered ∧
    ((M.decl p).deterministic = true → ∀ h', M.rowsHold p h' → h'.cpuFaults = false →
      DeterministicRuns (fun h => InEnvelopeB (M.decl p) (M.execsAFrom p h s ctl ua)) (M.decl p).outside h h' ∧
      DeterministicRuns (fun h => InEnvelopeB (M.decl p) (M.execsBFrom p h t0 img ua0)) (M.decl p).outside h h')) ∧
  -- Composition holds under the same fault gate as the single-program legs: a fault step may flip
  -- the word that selects which message a program sends, so linked traces need not walk the session
  -- protocol on faulting hardware. A ranked wiring (`Wiring.Ranked`) is part of composite
  -- acceptance, next to `DualSessions`: the checker refuses an unranked wiring (a cycle of waits
  -- `a → b → a` deadlocks), and the deadlock clauses of `SystemKept`/`SystemKeptB` carry no
  -- `Ranked` premise of their own.
  (∀ (ps : List String) (hs : Nat → Hw) w, (∀ p ∈ ps, M.accepts p) →
    (∀ k, k < ps.length → M.rowsHold (ps.getD k "") (hs k)) →
    (∀ k, k < ps.length → (hs k).faults = false ∧ (hs k).cpuFaults = false) →
    DualSessions (fun k => M.decl (ps.getD k "")) ps.length w → w.Ranked →
    SystemKept (fun k => M.code (ps.getD k "")) (fun k => M.decl (ps.getD k "")) hs ps.length w
      (fun k => M.init (ps.getD k "")) ∧
    SystemKeptB (fun k => M.execsB (ps.getD k "") (hs k)) (fun k => M.code (ps.getD k ""))
      (fun k => M.decl (ps.getD k "")) hs ps.length w) ∧
  -- Composition holds from free starts on both machines, under the same fault gate.
  (∀ (ps : List String) (hs : Nat → Hw) w, (∀ p ∈ ps, M.accepts p) →
    (∀ k, k < ps.length → M.rowsHold (ps.getD k "") (hs k)) →
    (∀ k, k < ps.length → (hs k).faults = false ∧ (hs k).cpuFaults = false) →
    DualSessions (fun k => M.decl (ps.getD k "")) ps.length w → w.Ranked →
    ∀ (ss : Nat → State) (ctls : Nat → Ctx → Ctl) (uas : Nat → Nat → Nat) (t0s : Nat → Ctx → TCtl)
      (imgs ua0s : Nat → Nat → Nat),
    (∀ k, k < ps.length → AdmissibleStart (ss k) ∧ (ss k).dom = M.initDom (ps.getD k "") ∧
      (ss k).durRegion = durableOfText (ps.getD k "") ∧
      AdmissibleCtl (M.code (ps.getD k "")) (ctls k) ∧ AdmissibleTCtl (M.code (ps.getD k "")) (t0s k)) →
    SystemKept (fun k => M.code (ps.getD k "")) (fun k => M.decl (ps.getD k "")) hs ps.length w
      (fun k => ⟨ss k, ctls k, uas k, []⟩ : Nat → CSys) ∧
    SystemKeptB (fun k => M.execsBFrom (ps.getD k "") (hs k) (t0s k) (imgs k) (ua0s k)) (fun k => M.code (ps.getD k ""))
      (fun k => M.decl (ps.getD k "")) hs ps.length w) ∧
  (∀ p h, M.accepts p → M.rowsHold p h → h.faults = false → h.cpuFaults = false →
    EffectsFaithful (M.step p h) (M.init p) (sitesOf p) (M.siteOf p)
      (deviceCtx p) ∧
    EffectsFaithfulB (M.execsB p h) (M.code p) h (M.decl p).outside (sitesOf p)
      (M.siteOf p) (deviceCtx p) ∧
    FlowsKept (M.step p h) (M.code p) h (M.decl p).level (M.decl p).channelLevel (M.init p) ∧
    FlowsKeptB (M.execsB p h) (M.code p) h (M.decl p).outside (M.decl p).level (M.decl p).channelLevel ∧
    AnswersCurrent (M.step p h) (M.code p) (M.init p) (M.decl p) ∧
      AnswersCurrentB (M.execsB p h) (M.code p) h (M.decl p))
      ∧
  -- Effects, flows and answer currency hold from every free start on both machines.
  (∀ p h, M.accepts p → M.rowsHold p h → h.faults = false → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl) (ua : Nat → Nat) (t0 : Ctx → TCtl) (img ua0 : Nat → Nat),
    AdmissibleStart s →
    s.dom = M.initDom p → s.durRegion = durableOfText p → AdmissibleCtl (M.code p) ctl →
    AdmissibleTCtl (M.code p) t0 →
    EffectsFaithful (M.step p h) ⟨s, ctl, ua, []⟩ (sitesOf p) (M.siteOf p) (deviceCtx p) ∧
    EffectsFaithfulB (M.execsBFrom p h t0 img ua0) (M.code p) h (M.decl p).outside (sitesOf p)
      (M.siteOf p) (deviceCtx p) ∧
    FlowsKept (M.step p h) (M.code p) h (M.decl p).level (M.decl p).channelLevel ⟨s, ctl, ua, []⟩ ∧
    FlowsKeptB (M.execsBFrom p h t0 img ua0) (M.code p) h (M.decl p).outside (M.decl p).level
      (M.decl p).channelLevel ∧
    AnswersCurrent (M.step p h) (M.code p) ⟨s, ctl, ua, []⟩ (M.decl p) ∧
    AnswersCurrentB (M.execsBFrom p h t0 img ua0) (M.code p) h (M.decl p)) ∧
  (∀ p h k pt, M.accepts p → M.rowsHold p h → (M.decl p).faults = some (k, pt) →
    FaultsMasked (M.execsA p h) (M.decl p).outside k pt ∧ FaultsMasked (M.execsB p h) (M.decl p).outside k pt) ∧
  -- Fault masking holds from every free start on both machines.
  (∀ p h k pt, M.accepts p → M.rowsHold p h → (M.decl p).faults = some (k, pt) →
    ∀ (s : State) (ctl : Ctx → Ctl) (ua : Nat → Nat) (t0 : Ctx → TCtl) (img ua0 : Nat → Nat),
    AdmissibleStart s →
    s.dom = M.initDom p → s.durRegion = durableOfText p → AdmissibleCtl (M.code p) ctl →
    AdmissibleTCtl (M.code p) t0 →
    FaultsMasked (M.execsAFrom p h s ctl ua) (M.decl p).outside k pt ∧
    FaultsMasked (M.execsBFrom p h t0 img ua0) (M.decl p).outside k pt) ∧
  (∀ p, M.srules.Splits p) ∧
  S.SGoal M.srules M.sdeclOf M.scontract (fun p => M.accepts p = true) M.hwOkS ∧
  (∀ p, M.accepts p → (S.osCatalogue (osOfText p)).isSome ∧ durableMappableS p ∧ (M.srules.code p).length ≤ 2 ^ 32 ∧
    M.SRealises p ∧ M.EntryBound p ∧ Code.Bounded (M.code p) ∧
    Code.Closed (M.elaborate p) ∧ S.codeClosed (M.simage p).code ∧
    (∀ pc k size label kind purpose layout exec, (M.code p).instr pc ≠
      some (.alloc k size label kind purpose layout exec)) ∧
    (∀ a, deviceBaseOfText p ≤ a → (M.elaborate p).instr a = none) ∧
    (∀ pc t, pc < deviceBaseOfText p → (M.code p).instr pc = some (.jump t) → t < deviceBaseOfText p) ∧
    (∀ pc r t, pc < deviceBaseOfText p → (M.code p).instr pc = some (.branch r t) → t < deviceBaseOfText p) ∧
    (∀ pc i, pc + 1 = deviceBaseOfText p → (M.code p).instr pc = some i →
      (∃ t, i = .jump t) ∨ i = .stop)) ∧
  (∀ p pc, M.siteOf p pc = siteOfAddr p pc) ∧
  -- An `isolated n` declaration selects the partition row `32 * n + 2` (domain `n` has a timing
  -- cell no other domain or outside party uses, with partitioned memory) and row 14
  -- (`timingFlush`) always with it: a spawn or a domain switch can place a context in another
  -- domain at run time, sharing the machine's pieces with the isolated domain, so the flush is
  -- owed whether or not the text declares another domain. Without the partition row a shared
  -- timing cell lets another domain's touches change domain `n`'s clock readings.
  (∀ p n, M.accepts p → DeclLine.isolated n ∈ declLines p →
    32 * n + 2 ∈ M.rowsOf p ∧ 14 ∈ M.rowsOf p) ∧
  -- The B refinement holds from every admissible free start too (every free entry control,
  -- start image and timing-cell state), as A's does from every free start above.
  (∀ p h, M.accepts p → M.rowsHold p h → ∀ (t0 : Ctx → TCtl) (img ua0 : Nat → Nat),
    AdmissibleTCtl (M.code p) t0 →
    IdealRun.RefinesIdeal (implB (InEnvelopeB (M.decl p) (M.execsBFrom p h t0 img ua0)) (M.decl p).outside
      (durableOfText p)) []) ∧
  -- Time isolation, clock prefix form, over A: for a domain the text declares `isolated`
  -- (rowsOfText selects `32d + 1` for the declaration; `32d + 2` and `14` are forced above, so
  -- its timing cell is its own and flushed), every clock reading of its contexts is what the
  -- hardware's clock reads of the domain's own steps since the start, strictly before the read.
  (∀ p h, M.accepts p → M.rowsHold p h → h.faults = false → h.cpuFaults = false →
    Gabbro.Core.Ref.ClockPrefix (fun d => DeclLine.isolated d ∈ declLines p) h.clock
      (fun sr => ∃ (ctl : Ctx → Ctl) (ua : Nat → Nat) (es : List (Option CEv)) (u : CSys),
        ReachesBy (M.step p h) ⟨sr.1, ctl, ua, []⟩ es u ∧ sr.2 = emitted CEv.emit es)) ∧
  -- Time isolation, clock prefix form, over B: the same reading over the executions of B, by the
  -- deterministic domain (`domainAtDet`) and its events since the last crash before the read.
  (∀ p h, M.accepts p → M.rowsHold p h → h.faults = false → h.cpuFaults = false →
    Gabbro.Core.Axiomatic.ClockPrefix (fun d => DeclLine.isolated d ∈ declLines p) h.clock (M.execsB p h)) ∧
  -- Clock readings go forward within a start, over A and over B: in the common time of the domains without one of their
  -- own, and in the own time of each other domain.
  (∀ p h, M.accepts p → M.rowsHold p h → Gabbro.Core.Ref.ClockForward h.isolated
    (fun sr => ∃ (ctl : Ctx → Ctl) (ua : Nat → Nat) (es : List (Option CEv)) (u : CSys),
      ReachesBy (M.step p h) ⟨sr.1, ctl, ua, []⟩ es u ∧ sr.2 = emitted CEv.emit es)) ∧
  (∀ p h, M.accepts p → M.rowsHold p h → Gabbro.Core.Axiomatic.ClockForward h.isolated (M.execsB p h)) ∧
  -- Both over B from every start, as over A.
  (∀ p h, M.accepts p → M.rowsHold p h → ∀ (t0 : Ctx → TCtl) (img ua0 : Nat → Nat), AdmissibleTCtl (M.code p) t0 →
    (h.faults = false → h.cpuFaults = false → Gabbro.Core.Axiomatic.ClockPrefix
      (fun d => DeclLine.isolated d ∈ declLines p) h.clock (M.execsBFrom p h t0 img ua0)) ∧
    Gabbro.Core.Axiomatic.ClockForward h.isolated (M.execsBFrom p h t0 img ua0))

/-- The goal over the trusted base for the model `M`: the model is not degenerate, and every leg holds. -/
def GabbroGoal (M : CodeModel) : Prop :=
  M.NonVacuous ∧ GabbroLegs M

end Gabbro.Core.Goal
