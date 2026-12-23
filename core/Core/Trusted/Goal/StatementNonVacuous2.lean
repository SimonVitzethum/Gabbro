module

public import Core.Trusted.Goal.LegsS
public import Core.Trusted.Decl.Elaborate
public import Core.Trusted.Goal.StatementBase
public import Core.Trusted.Goal.StatementNonVacuous3

/-
  The second part of `CodeModel.NonVacuous` (see `Goal.StatementNonVacuous` for the first part).
-/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
/-- The rest of `CodeModel.NonVacuous`: every premise witness and refuter after the image-list refuter,
    verbatim as in `Goal.StatementNonVacuous` before the split. -/
def CodeModel.NonVacuousMid (M : CodeModel) : Prop :=
  -- The free-start A leg is not vacuous: some refused well-formed text keeps `AGuarantees` from the
  -- empty start and breaks the free-start leg from a catalogue-conformant start (reading an entry
  -- register it never wrote, at the top label), so replacing that leg by `True` falsifies this
  -- conjunct; it isolates the free-start leg against the canonical A single-run family only. The
  -- witness hardware selects row 8, so no canonical run reaches a crash restart at all.
  (∃ p h s ctl, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
    h.cpuFaults = false ∧ h.crashes = false ∧
    AdmissibleStart s ∧ s.dom = M.initDom p ∧ s.durRegion = durableOfText p ∧
    AdmissibleCtl (M.code p) ctl ∧
    (∀ {es u}, ReachesBy (M.step p h) (M.init p) es u → M.AGuarantees p h es) ∧
    ∃ es u, ReachesBy (M.step p h) ⟨s, ctl, fun _ => 0, []⟩ es u ∧
      ¬ M.AGuaranteesFrom p h s es) ∧
  -- The free-start B leg is not vacuous: some refused well-formed text keeps `BGuarantees` on
  -- every execution from the empty start and breaks them from an admissible free entry control
  -- (reading an entry register it never wrote, at the top label), so replacing that leg by
  -- `True` falsifies this conjunct; it isolates the free-start leg against the canonical B
  -- single-run family only. As on A, the witness hardware selects row 8.
  (∃ p h t0 img ua0, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧
    h.cpuFaults = false ∧ h.crashes = false ∧ AdmissibleTCtl (M.code p) t0 ∧
    (∀ x, M.execsB p h x → M.BGuarantees p h x) ∧
    ∃ x, M.execsBFrom p h t0 img ua0 x ∧ ¬ M.BGuaranteesOf p ((M.decl p).recoverFrom img) h x) ∧
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ ¬ M.SRealises p) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧ h.cpuFaults = false ∧
    timeKept p h ∧ ∃ ℓ, ¬ M.SecureA p h ℓ) ∧
  (∃ p h ℓ, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧ h.cpuFaults = false ∧
    timeKept p h ∧ ¬ ProbNoninterferent (M.code p) (M.decl p) h.simulated (M.init p)
    ℓ (M.lowObs p h.simulated ℓ)) ∧
  (∃ p h ℓ, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧ h.cpuFaults = false ∧
    timeKept p h ∧ ¬ ProbNoninterferentB (M.execsB p h.simulated) (M.decl p)
    (M.initDom p) ℓ (M.lowObsB p h.simulated ℓ) h.freshRandom) ∧
  (∃ p h ℓ, ∃ A A' : Adversary, M.accepts p ∧ M.rowsHold p h ∧
    (∃ hs, ReachedF h.freshRandom (M.decl p) (M.init p) A hs ∧ ReachedF h.freshRandom (M.decl p) (M.init p) A' hs ∧
      A hs ≠ A' hs) ∧
    A.ValidF h.freshRandom (M.code p) (M.decl p) h.simulated (M.init p) ∧ A'.ValidF h.freshRandom (M.code p) (M.decl p)
      h.simulated (M.init p) ∧
    A.BlindAtF h.freshRandom (M.decl p) (M.init p) ℓ (M.lowObs p h.simulated ℓ) ∧ A'.BlindAtF h.freshRandom (M.decl p)
      (M.init p)
      ℓ (M.lowObs p h.simulated ℓ) ∧
    A.SameLowF h.freshRandom (M.decl p) (M.init p) ℓ (M.lowObs p h.simulated ℓ) A' ∧
    (h.freshRandom = true → A.OncePerAskF h.freshRandom (M.decl p) (M.init p)) ∧
    (h.freshRandom = true → A'.OncePerAskF h.freshRandom (M.decl p) (M.init p))) ∧
  (∃ p h ℓ, ∃ A A' : AdversaryB, M.accepts p ∧ M.rowsHold p h ∧
    (∃ hs, ReachedBF h.freshRandom (M.decl p) (M.initDom p) A hs ∧ ReachedBF h.freshRandom (M.decl p) (M.initDom p)
      A' hs ∧ A hs ≠ A' hs) ∧
    A.ValidF h.freshRandom (M.execsB p h.simulated) (M.decl p) (M.initDom p) ∧ A'.ValidF h.freshRandom (M.execsB p
      h.simulated) (M.decl p)
      (M.initDom p) ∧
    A.BlindAtF h.freshRandom (M.decl p) (M.initDom p) ℓ (M.lowObsB p h.simulated ℓ) ∧ A'.BlindAtF h.freshRandom (M.decl
      p)
      (M.initDom p) ℓ (M.lowObsB p h.simulated ℓ) ∧
    A.SameLowF h.freshRandom (M.decl p) (M.initDom p) ℓ (M.lowObsB p h.simulated ℓ) A' ∧
    (h.freshRandom = true → A.OncePerAskF h.freshRandom (M.decl p) (M.initDom p)) ∧
    (h.freshRandom = true → A'.OncePerAskF h.freshRandom (M.decl p) (M.initDom p))) ∧
  (∃ p, ¬ M.accepts p ∧ ¬ DeclsWellFormed p) ∧
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ (S.osCatalogue (osOfText p)).isNone) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧ h.cpuFaults = false ∧
    timeKept p h ∧ ∃ ℓ, ¬ M.Secure p h ℓ (M.execsB p)) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = true ∧ h.cpuFaults = false ∧
    ¬ M.RefinesA p h (M.init p)) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = true ∧
    ¬ IdealRun.RefinesIdeal (implB (InEnvelopeB (M.decl p) (M.execsB p h)) (M.decl p).outside (durableOfText p)) []) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧ h.cpuFaults = false ∧
    ¬ M.RefinesA p h (M.init p)) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧ h.cpuFaults = false ∧
    ¬ IdealRun.RefinesIdeal (implB (InEnvelopeB (M.decl p) (M.execsB p h)) (M.decl p).outside (durableOfText p)) []) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.cpuFaults = false ∧ ∃ state label,
    IsInfRun (M.code p) (M.decl p) h (M.init p) state label ∧ FairRun (M.code p) (M.decl p) h state label ∧
    ¬ M.Progresses p state label) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.cpuFaults = false ∧ ¬ M.Continues p h) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.cpuFaults = false ∧
    ¬ ProgressesB (InEnvelopeB (M.decl p) (M.execsB p h)) (M.code p) h (fun c =>
    (M.decl p).outside c || deviceCtx p c)
    (deviceCtx p)) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ Code.ScOnly (M.code p) ∧ Code.ClockFree (M.code p) ∧
    ∃ x, M.execsB p h x ∧ WithinEnvelopeB (M.decl p) x ∧ x.NoOutsideWrites (M.decl p).outside ∧
      ∀ y, M.execsA p h y → ¬ SameThreadsComm (M.decl p).outside x y) ∧
  -- With outside writes present the SC leg has its own refuter, on hardware that is not multi-copy
  -- atomic (`mca = false`): a refused text whose own contexts, none of them an outside party, do what
  -- no sequentially consistent A run lets them do (two of them store and each misses the other's
  -- store), whatever the outside writes. What an outside party does refutes nothing.
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ Code.ScOnly (M.code p) ∧
    Code.ClockFree (M.code p) ∧ h.mca = false ∧
    ∃ x, M.execsB p h x ∧ WithinEnvelopeB (M.decl p) x ∧ ¬ x.NoOutsideWrites (M.decl p).outside ∧
      ∀ y, M.execsA p h y → ¬ SameThreadsComm (M.decl p).outside x y) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ (M.decl p).deterministic = true ∧ h.cpuFaults = false ∧
    ¬ DeterministicRuns (InEnvelopeB (M.decl p) (M.execsA p h)) (M.decl p).outside) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ (M.decl p).deterministic = true ∧ h.cpuFaults = false ∧
    ¬ DeterministicRuns (InEnvelopeB (M.decl p) (M.execsB p h)) (M.decl p).outside) ∧
  (∀ k, k < 5 → ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ ProbOnly (M.decl p) k ∧ h.cpuFaults = false ∧
    ¬ ProbGuarantees (M.code p) (M.decl p) h (M.init p) 0 (WithinEnvelope (M.decl p)) (timeKept p h)) ∧
  (∀ k, k < 5 → ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ ProbOnly (M.decl p) k ∧ h.cpuFaults = false ∧
    ¬ ProbGuaranteesB (InEnvelopeB (M.decl p) (M.execsB p h)) (M.decl p) h.outsideTouches h.wall h.isolated
      h.freshRandom 0 (M.initDom p) (timeKept p h)) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.cpuFaults = false ∧
    ¬ SharesKept (M.code p) (M.decl p) h (M.init p) (deviceCtx p)
      (WithinEnvelope (M.decl p))) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.cpuFaults = false ∧
    ¬ SharesKeptB (InEnvelopeB (M.decl p) (M.execsB p h)) (M.code p) h (fun c =>
    (M.decl p).outside c || deviceCtx p c)
      (deviceCtx p) (M.decl p).share) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧ h.cpuFaults = false ∧
    ¬ EffectsFaithful (M.step p h) (M.init p) (sitesOf p)
    (M.siteOf p)
      (deviceCtx p)) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧ h.cpuFaults = false ∧
    ¬ EffectsFaithfulB (M.execsB p h) (M.code p) h (M.decl
    p).outside
      (sitesOf p) (M.siteOf p) (deviceCtx p)) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧ h.cpuFaults = false ∧
    (M.code p).WritesFirst ∧ ¬ FlowsKept (M.step p h) (M.code p) (M.decl p).level
    (M.decl p).channelLevel (M.init p)) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧ h.cpuFaults = false ∧
    (M.code p).WritesFirst ∧ ¬ FlowsKeptB (M.execsB p h) (M.code p) h (M.decl
    p).outside (M.decl p).level (M.decl p).channelLevel) ∧
  -- The rule on leftovers has refuters of its own: a refused text all of whose effects flow well on A and B and which
  -- only reads a register before it writes it, and one whose image shows nothing on any run and only does not clear
  -- first. So neither `Code.WritesFirst` nor `S.ClearedFirst` can be dropped from its leg.
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧ h.cpuFaults = false ∧
    ¬ (M.code p).WritesFirst ∧
    FlowsWithin (M.step p h) (M.code p) (M.decl p).level (M.decl p).channelLevel (M.init p) ∧
    FlowsWithinB (M.execsB p h) (M.code p) h (M.decl p).outside (M.decl p).level (M.decl p).channelLevel) ∧
  (∃ p os hw, ¬ M.accepts p ∧ WellFormedText p ∧ M.hwOkS p hw ∧ S.OsOk (M.scontract p) os ∧
    (∃ tr, S.Runs (M.simage p) os hw tr ∧ ¬ S.ClearedFirst tr (M.simage p)) ∧
    ∀ tr, S.Runs (M.simage p) os hw tr → S.FlowsWithin tr (M.simage p)) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧ h.cpuFaults = false ∧
    ¬ AnswersCurrent (M.step p h) (M.code p) (M.init p) (M.decl p).outside) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧ h.cpuFaults = false ∧
    ¬ AnswersCurrentB (M.execsB p h) (M.code p) h (M.decl
    p).outside) ∧
  (∃ p h k pt, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ (M.decl p).faults = some (k, pt) ∧ ¬ FaultsMasked
    (M.execsA p h) (M.decl p).outside k pt) ∧
  (∃ p h k pt, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ (M.decl p).faults = some (k, pt) ∧ ¬ FaultsMasked
    (M.execsB p h) (M.decl p).outside k pt) ∧
  -- The composition refuters carry the goal's fault gate, so they refute the composition conjuncts
  -- as now stated (refusal, not a fault, breaks the system).
  (∃ (ps : List String) (hs : Nat → Hw) (w : Wiring), (∃ p ∈ ps, ¬ M.accepts p) ∧ (∀ p ∈ ps, WellFormedText p) ∧
    (∀ k, k < ps.length → M.rowsHold (ps.getD k "") (hs k)) ∧
    (∀ k, k < ps.length → (hs k).faults = false ∧ (hs k).cpuFaults = false) ∧
    DualSessions (fun k => M.decl (ps.getD k "")) ps.length w ∧
    ¬ SystemKept (fun k => M.code (ps.getD k "")) (fun k => M.decl (ps.getD k "")) hs ps.length w
      (fun k => M.init (ps.getD k ""))) ∧
  (∃ (ps : List String) (hs : Nat → Hw) (w : Wiring), (∃ p ∈ ps, ¬ M.accepts p) ∧ (∀ p ∈ ps, WellFormedText p) ∧
    (∀ k, k < ps.length → M.rowsHold (ps.getD k "") (hs k)) ∧
    (∀ k, k < ps.length → (hs k).faults = false ∧ (hs k).cpuFaults = false) ∧
    DualSessions (fun k => M.decl (ps.getD k "")) ps.length w ∧
    ¬ SystemKeptB (fun k => M.execsB (ps.getD k "") (hs k)) (fun k => M.code (ps.getD k ""))
        (fun k => M.decl (ps.getD k "")) hs ps.length w) ∧
  (∃ (ps : List String) (oss : Nat → S.Os) (hws : Nat → S.SHw) (w : List S.SLink), (∃ p ∈ ps, ¬ M.accepts p) ∧ (∀ p ∈
    ps, WellFormedText p) ∧ w ≠ [] ∧
    (∀ k, k < ps.length → M.hwOkS (ps.getD k "") (hws k) ∧ S.OsOk (M.scontract (ps.getD k "")) (oss k)) ∧
    (∀ k, k < ps.length → (hws k).faults = false ∧ (hws k).cpuFaults = false) ∧
    ¬ S.SystemKept (fun k => M.simage (ps.getD k "")) oss hws ps.length w) ∧
  -- An accepted text whose effects all happen, on A and on B: a site behind a branch on an answer (the branch may jump
  -- past it), a site of another effect in a loop (a context comes back to it from the jump behind it), and every site
  -- of the text is acted on in some run. No accepted text owes this: an error path no run takes is safe and accepted.
  (∃ p h pa pb pl pj l t r m q sb sl eb el, M.accepts p ∧ M.rowsHold p h ∧
    (M.code p).instr pa = some (.take m q) ∧ (M.code p).instr (pa + 1) = some (.msgPayload r m) ∧
    (M.code p).instr (pa + 2) = some (.branch r t) ∧ pa + 2 < pb ∧ pb < t ∧
    (M.code p).instr pj = some (.jump l) ∧ l ≤ pl ∧ pl < pj ∧
    (∃ u u' c, Reaches (M.step p h) (M.init p) u ∧ deviceCtx p c = false ∧ u.ref.started c = true ∧
      (u.ctl c).pc = pj ∧ Reaches (M.step p h) u u' ∧ (u'.ctl c).pc = pl) ∧
    M.siteOf p pb = some sb ∧ M.siteOf p pl = some sl ∧ (sitesOf p)[sb]? = some [eb] ∧ (sitesOf p)[sl]? = some [el] ∧
    eb ≠ el ∧ ∀ s, s < (sitesOf p).length →
      SiteReached (M.step p h) (M.init p) (M.siteOf p) (deviceCtx p) s ∧
      SiteReachedB (M.execsB p h) (M.code p) h (M.decl p).outside (M.siteOf p) (deviceCtx p) s) ∧
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ ¬ M.EntryBound p) ∧
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ ¬ Code.Bounded (M.code p)) ∧
  (∃ p, ¬ M.accepts p ∧ ¬ WellFormedText p ∧ ¬ Code.Closed (M.elaborate p) ∧
    ∀ f ∈ (lineForms p).drop (headerLen p), f ≠ .bad) ∧
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ ¬ (∀ a, deviceBaseOfText p ≤ a → (M.elaborate p).instr a = none)) ∧
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ ¬ (∀ pc t, pc < deviceBaseOfText p → (M.code p).instr pc = some (.jump t) → t
    < deviceBaseOfText p)) ∧
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ ¬ (∀ pc r t, pc < deviceBaseOfText p → (M.code p).instr pc = some (.branch r
    t) → t < deviceBaseOfText p)) ∧
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ ¬ (∀ pc i, pc + 1 = deviceBaseOfText p → (M.code p).instr pc = some i → (∃ t,
    i = .jump t) ∨ i = .stop)) ∧
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ ¬ durableMappableS p) ∧
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ durableOfText p ≠ none ∧ 8 ∈ M.rowsOf p ∧ 11 ∈ M.rowsOf p) ∧
  (∃ p, M.accepts p ∧ durableOfText p ≠ none) ∧
  (∃ p, ¬ M.accepts p ∧ (stripText? 0 p.toList) = none) ∧
  (∀ p, M.accepts p → ∃ h, M.rowsHold p h) ∧
  (∀ p, M.accepts p → ∃ hw os, M.hwOkS p hw ∧ S.OsOk (M.scontract p) os) ∧
  (∃ p h es u, M.accepts p ∧ M.rowsHold p h ∧ h.cpuFaults = false ∧ ReachesBy (M.step p h) (M.init p) es u ∧
    M.AnswersAsked p h (M.init p) es u ∧ (∃ (i : Nat) (c : Ctx) (m : Msg), (emitted CEv.emit es)[i]? = some (Step.recv c
      m)) ∧
    (∀ c d cap a shp, (M.decl p).outside c = true → Step.grant c d cap a shp ∉ emitted CEv.emit es) ∧
    (∀ c d cap shp, (M.decl p).outside c = true → Step.share c d cap shp ∉ emitted CEv.emit es)) ∧
  (∃ p h c n pr r, ∃ A : Adversary, M.accepts p ∧ M.rowsHold p h ∧ (c, n, pr, r) ∈ (M.decl p).ends ∧ 0 < pr ∧
    (pr : ℚ) < (r : ℚ) ∧ A.ValidF h.freshRandom (M.code p) (M.decl p) h (M.init p) ∧
      A.OncePerAskF h.freshRandom (M.decl p) (M.init p) ∧
    (∃ hs, ReachedF h.freshRandom (M.decl p) (M.init p) A hs ∧ 0 < actsCount c (beforeHw hs)) ∧
    ∃ k, 0 < probOfF h.freshRandom (M.decl p) (M.init p) A (fun hh => StepsWithoutEnd (M.code p) (M.decl p) h (M.init p)
      c n (beforeHw
      hh)) k ∧
      probOfF h.freshRandom (M.decl p) (M.init p) A (fun hh => StepsWithoutEnd (M.code p) (M.decl p) h (M.init p)
        c n (beforeHw hh)) k
        < 1) ∧
  (∃ p h c, ∃ A : Adversary, M.accepts p ∧ M.rowsHold p h ∧ (M.decl p).terminates c = true ∧
    A.ValidF h.freshRandom (M.code p) (M.decl p) h (M.init p) ∧ A.OncePerAskF h.freshRandom (M.decl p) (M.init p) ∧
    ∃ hs, ReachedF h.freshRandom (M.decl p) (M.init p) A hs ∧ 0 < actsCount c (beforeHw hs) ∧
    (∀ ε : ℚ, 0 < ε → ∃ n, ∀ k, probOfF h.freshRandom (M.decl p) (M.init p) A
      (fun hh => StepsWithoutEnd (M.code p) (M.decl p) h (M.init p) c n (beforeHw hh)) k ≤ ε)) ∧
  (∃ p h c b, ∃ A : Adversary, M.accepts p ∧ M.rowsHold p h ∧ (M.decl p).expected c = some b ∧
    A.ValidF h.freshRandom (M.code p) (M.decl p) h (M.init p) ∧ A.OncePerAskF h.freshRandom (M.decl p) (M.init p) ∧
    ∃ hs, ReachedF h.freshRandom (M.decl p) (M.init p) A hs ∧ 0 < actsCount c (beforeHw hs) ∧
    ∃ k, 0 < expOfF h.freshRandom (M.decl p) (M.init p) A (fun hh => (actsCount c (beforeHw hh) : ℚ)) k [] ∧
      expOfF h.freshRandom (M.decl p) (M.init p) A (fun hh => (actsCount c (beforeHw hh) : ℚ)) k [] ≤ b) ∧
  (∃ p h q pr r ℓ, ∃ A A' : Adversary, M.accepts p ∧ M.rowsHold p h ∧ (M.decl p).privacy q = some (pr, r) ∧
    (M.decl p).random q = [] ∧
    A.ValidF h.freshRandom (M.code p) (M.decl p) h (M.init p) ∧ A.OncePerAskF h.freshRandom (M.decl p) (M.init p) ∧
      A.BlindF h.freshRandom (M.code p) (M.decl p) h
      (M.init p) ℓ ∧
    A'.ValidF h.freshRandom (M.code p) (M.decl p) h (M.init p) ∧ A'.OncePerAskF h.freshRandom (M.decl p) (M.init p) ∧
      A'.BlindF h.freshRandom (M.code p) (M.decl p) h
      (M.init p) ℓ ∧
    (∃ k, A.AlikeF h.freshRandom (M.code p) (M.decl p) h (M.init p) ℓ (some (q, k)) A') ∧
    (∃ hs, ReachedF h.freshRandom (M.decl p) (M.init p) A hs ∧ ReachedF h.freshRandom (M.decl p) (M.init p) A' hs ∧
      A hs ≠ A' hs ∧ beforeHw hs = hs) ∧
    ∃ k, ∃ T : List (Ctx × Nat × Nat × Nat) × List Nat → Prop, probOfF h.freshRandom (M.decl p) (M.init p)
      A (fun hs => T (sendsOf hs,
      sendTimes h hs)) k ≠
      probOfF h.freshRandom (M.decl p) (M.init p) A' (fun hs => T (sendsOf hs, sendTimes h hs)) k) ∧
  (∃ p h q pr r b ℓ, ∃ A : Adversary, M.accepts p ∧ M.rowsHold p h ∧ (M.decl p).guess q = some (pr, r, b) ∧
    (M.decl p).random q ≠ [] ∧ 0 < b ∧ pr < r ∧
    A.ValidF h.freshRandom (M.code p) (M.decl p) h (M.init p) ∧ A.OncePerAskF h.freshRandom (M.decl p) (M.init p) ∧
      A.BlindF h.freshRandom (M.code p) (M.decl p) h
      (M.init p) ℓ ∧
    (∃ hs, ReachedF h.freshRandom (M.decl p) (M.init p) A hs ∧ (firstAnswer q (beforeHw hs)).isSome ∧
      answersAll (beforeHw hs) ≤ b) ∧
    ∃ hs hs' a a', ReachedF h.freshRandom (M.decl p) (M.init p) A hs ∧ ReachedF h.freshRandom (M.decl p) (M.init p)
      A hs' ∧
      hs.length = hs'.length ∧ firstAnswer q (beforeHw hs) = some a ∧ firstAnswer q (beforeHw hs') = some a' ∧
      a ≠ a' ∧ answersBut q (beforeHw hs) = answersBut q (beforeHw hs') ∧ advView (M.decl p) h (beforeHw hs) ≠ advView
        (M.decl p) h (beforeHw hs')) ∧
  (∃ p h c n pr r, ∃ A : AdversaryB, M.accepts p ∧ M.rowsHold p h ∧ (c, n, pr, r) ∈ (M.decl p).ends ∧ 0 < pr ∧
    (pr : ℚ) < (r : ℚ) ∧ A.ValidF h.freshRandom (M.execsB p h) (M.decl p) (M.initDom p) ∧
    A.OncePerAskF h.freshRandom (M.decl p) (M.initDom p) ∧
    (∃ hs, ReachedBF h.freshRandom (M.decl p) (M.initDom p) A hs ∧ 0 < (lastExec (M.initDom p) (beforeHwB hs)).actsOf c)
      ∧
    ∃ k, 0 < probBF h.freshRandom (M.decl p) (M.initDom p) A (fun hh => StepsWithoutEndB (M.execsB p h)
      (M.decl p).outside (M.initDom
      p) c n (beforeHwB hh)) k ∧
      probBF h.freshRandom (M.decl p) (M.initDom p) A (fun hh => StepsWithoutEndB (M.execsB p h)
        (M.decl p).outside (M.initDom p) c n
        (beforeHwB hh)) k < 1) ∧
  (∃ p h c, ∃ A : AdversaryB, M.accepts p ∧ M.rowsHold p h ∧ (M.decl p).terminates c = true ∧
    A.ValidF h.freshRandom (M.execsB p h) (M.decl p) (M.initDom p) ∧ A.OncePerAskF h.freshRandom (M.decl p)
      (M.initDom p) ∧
    ∃ hs, ReachedBF h.freshRandom (M.decl p) (M.initDom p) A hs ∧ 0 < (lastExec (M.initDom p) (beforeHwB hs)).actsOf c ∧
    (∀ ε : ℚ, 0 < ε → ∃ n, ∀ k, probBF h.freshRandom (M.decl p) (M.initDom p) A
      (fun hh => StepsWithoutEndB (M.execsB p h) (M.decl p).outside (M.initDom p) c n (beforeHwB hh)) k ≤ ε)) ∧
  (∃ p h c b, ∃ A : AdversaryB, M.accepts p ∧ M.rowsHold p h ∧ (M.decl p).expected c = some b ∧
    A.ValidF h.freshRandom (M.execsB p h) (M.decl p) (M.initDom p) ∧ A.OncePerAskF h.freshRandom (M.decl p)
      (M.initDom p) ∧
    ∃ hs, ReachedBF h.freshRandom (M.decl p) (M.initDom p) A hs ∧ 0 < (lastExec (M.initDom p) (beforeHwB hs)).actsOf c ∧
    ∃ k, 0 < expBF h.freshRandom (M.decl p) (M.initDom p) A (fun h => ((lastExec (M.initDom p)
      (beforeHwB h)).actsOf c : ℚ)) k ∧
      expBF h.freshRandom (M.decl p) (M.initDom p) A (fun h => ((lastExec (M.initDom p) (beforeHwB h)).actsOf c : ℚ))
        k ≤ b) ∧
  (∃ p h q pr r ℓ, ∃ A A' : AdversaryB, M.accepts p ∧ M.rowsHold p h ∧ (M.decl p).privacy q = some (pr, r) ∧
    (M.decl p).random q = [] ∧
    A.ValidF h.freshRandom (M.execsB p h) (M.decl p) (M.initDom p) ∧ A.OncePerAskF h.freshRandom (M.decl p)
      (M.initDom p) ∧ A.BlindF h.freshRandom (M.execsB p h)
      (M.decl p) h.outsideTouches h.wall h.isolated ℓ (M.initDom p) ∧
    A'.ValidF h.freshRandom (M.execsB p h) (M.decl p) (M.initDom p) ∧ A'.OncePerAskF h.freshRandom (M.decl p)
      (M.initDom p) ∧ A'.BlindF h.freshRandom (M.execsB p h)
      (M.decl p) h.outsideTouches h.wall h.isolated ℓ (M.initDom p) ∧
    (∃ k, A.AlikeF h.freshRandom (M.execsB p h) (M.decl p) h.outsideTouches h.wall h.isolated ℓ (M.initDom p)
      (some (q, k)) A') ∧
    (∃ hs, ReachedBF h.freshRandom (M.decl p) (M.initDom p) A hs ∧ ReachedBF h.freshRandom (M.decl p) (M.initDom p)
      A' hs ∧ A hs ≠ A' hs ∧ beforeHwB
      hs = hs) ∧
    ∃ k, ∃ T : List (Ctx × Nat × Nat × Nat) × List Nat → Prop,
      probBF h.freshRandom (M.decl p) (M.initDom p) A (fun hs => T ((lastExec (M.initDom p) hs).sends,
        (lastExec (M.initDom p)
        hs).sendTimes h.wall h.isolated)) k ≠
        probBF h.freshRandom (M.decl p) (M.initDom p) A' (fun hs => T ((lastExec (M.initDom p) hs).sends,
          (lastExec (M.initDom p)
          hs).sendTimes h.wall h.isolated)) k) ∧
  (∃ p h q pr r b ℓ, ∃ A : AdversaryB, M.accepts p ∧ M.rowsHold p h ∧ (M.decl p).guess q = some (pr, r, b) ∧
    (M.decl p).random q ≠ [] ∧ 0 < b ∧ pr < r ∧
    A.ValidF h.freshRandom (M.execsB p h) (M.decl p) (M.initDom p) ∧ A.OncePerAskF h.freshRandom (M.decl p)
      (M.initDom p) ∧ A.BlindF h.freshRandom (M.execsB p h)
      (M.decl p) h.outsideTouches h.wall h.isolated ℓ (M.initDom p) ∧
    (∃ hs, ReachedBF h.freshRandom (M.decl p) (M.initDom p) A hs ∧ ((lastExec (M.initDom p)
      (beforeHwB hs)).firstAnswer q).isSome ∧
      (lastExec (M.initDom p) (beforeHwB hs)).answersAll ≤ b) ∧
    ∃ hs hs' a a', ReachedBF h.freshRandom (M.decl p) (M.initDom p) A hs ∧ ReachedBF h.freshRandom (M.decl p)
      (M.initDom p) A hs' ∧
      hs.length = hs'.length ∧ (lastExec (M.initDom p) (beforeHwB hs)).firstAnswer q = some a ∧
      (lastExec (M.initDom p) (beforeHwB hs')).firstAnswer q = some a' ∧ a ≠ a' ∧
      (lastExec (M.initDom p) (beforeHwB hs)).answersBut q = (lastExec (M.initDom p) (beforeHwB hs')).answersBut q ∧
      (beforeHwB hs).map (viewB (M.decl p) h.outsideTouches h.wall h.isolated) ≠ (beforeHwB hs').map (viewB (M.decl p)
        h.outsideTouches h.wall h.isolated)) ∧
  (∃ p os hw ℓ, ∃ A A' : S.SAdversary, M.accepts p ∧ M.hwOkS p hw ∧ S.OsOk (M.scontract p) os ∧
    S.ValidSF (M.simage p) os hw A ∧ S.OnceS (M.simage p) os hw A ∧ S.ValidSF (M.simage p) os hw A' ∧
    S.OnceS (M.simage p) os hw A' ∧ S.BlindSF (M.simage p) os hw ℓ A A ∧
    S.BlindSF (M.simage p) os hw ℓ A' A' ∧ S.BlindSF (M.simage p) os hw ℓ A A' ∧
    ∃ h, S.ReachedSF (M.simage p) os hw A h ∧ S.ReachedSF (M.simage p) os hw A' h ∧ A h ≠ A' h) ∧
  (∃ p os hw c n pr r, ∃ A : S.SAdversary, M.accepts p ∧ M.hwOkS p hw ∧ S.OsOk (M.scontract p) os ∧
    (c, n, pr, r) ∈ (M.simage p).decl.ends ∧ 0 < pr ∧ (pr : ℚ) < (r : ℚ) ∧ S.ValidSF (M.simage p) os hw A ∧
    S.OnceS (M.simage p) os hw A ∧
    ∃ m, 0 < S.probSF (M.simage p) os hw A (fun h => S.WithoutEndS (M.simage p) os c n (S.beforeHwS h)) m ∧
      S.probSF (M.simage p) os hw A (fun h => S.WithoutEndS (M.simage p) os c n (S.beforeHwS h)) m < 1) ∧
  (∃ p os hw c, ∃ A : S.SAdversary, M.accepts p ∧ M.hwOkS p hw ∧ S.OsOk (M.scontract p) os ∧
    (M.simage p).decl.terminates c = true ∧ S.ValidSF (M.simage p) os hw A ∧ S.OnceS (M.simage p) os hw A ∧
    ∃ h, S.ReachedSF (M.simage p) os hw A h ∧ 0 < S.stepsOfS (M.simage p) os c (S.beforeHwS h) ∧
    (∀ ε : ℚ, 0 < ε → ∃ n, ∀ m, S.probSF (M.simage p) os hw A
      (fun hh => S.WithoutEndS (M.simage p) os c n (S.beforeHwS hh)) m ≤ ε)) ∧
  (∃ p os hw c b, ∃ A : S.SAdversary, M.accepts p ∧ M.hwOkS p hw ∧ S.OsOk (M.scontract p) os ∧
    (M.simage p).decl.expected c = some b ∧ S.ValidSF (M.simage p) os hw A ∧ S.OnceS (M.simage p) os hw A ∧
    ∃ h, S.ReachedSF (M.simage p) os hw A h ∧ 0 < S.stepsOfS (M.simage p) os c (S.beforeHwS h) ∧
    ∃ m, 0 < S.expSF (M.simage p) os hw A (fun hh => (S.stepsOfS (M.simage p) os c (S.beforeHwS hh) : ℚ)) m ∧
      S.expSF (M.simage p) os hw A (fun hh => (S.stepsOfS (M.simage p) os c (S.beforeHwS hh) : ℚ)) m ≤ b) ∧
  (∃ p os hw q pr r ℓ, ∃ A A' : S.SAdversary, M.accepts p ∧ M.hwOkS p hw ∧ S.OsOk (M.scontract p) os ∧
    (M.simage p).decl.privacy q = some (pr, r) ∧ (M.simage p).decl.random q = [] ∧
    S.ValidSF (M.simage p) os hw A ∧ S.OnceS (M.simage p) os hw A ∧ S.ValidSF (M.simage p) os hw A' ∧
    S.OnceS (M.simage p) os hw A' ∧ (∃ j, S.AlikeSF (M.simage p) os hw ℓ (some (q, j)) A A') ∧
    S.AlikeSF (M.simage p) os hw ℓ none A A ∧ S.AlikeSF (M.simage p) os hw ℓ none A' A' ∧
    (∃ h, S.ReachedSF (M.simage p) os hw A h ∧ S.ReachedSF (M.simage p) os hw A' h ∧ A h ≠ A' h ∧ S.beforeHwS h = h) ∧
    ∃ m, ∃ T : List S.SObs → Prop,
      S.probSF (M.simage p) os hw A (fun h => T (S.observe (M.simage p) hw ℓ (S.traceOf os h))) m ≠
        S.probSF (M.simage p) os hw A' (fun h => T (S.observe (M.simage p) hw ℓ (S.traceOf os h))) m) ∧
  (∃ p os hw q pr r b, ∃ A : S.SAdversary, M.accepts p ∧ M.hwOkS p hw ∧ S.OsOk (M.scontract p) os ∧
    (M.simage p).decl.guess q = some (pr, r, b) ∧ (M.simage p).decl.random q ≠ [] ∧ 0 < b ∧ pr < r ∧
    S.ValidSF (M.simage p) os hw A ∧ S.OnceS (M.simage p) os hw A ∧ S.AlikeSF (M.simage p) os hw 0 none A A ∧
    (∃ h, S.ReachedSF (M.simage p) os hw A h ∧ (S.firstAnswerS (M.simage p) q (S.beforeHwS h)).isSome ∧ S.answersAllS
      (M.simage p) (S.beforeHwS h) ≤ b) ∧
    ∃ h h' a a', S.ReachedSF (M.simage p) os hw A h ∧ S.ReachedSF (M.simage p) os hw A h' ∧ h.length = h'.length ∧
      S.firstAnswerS (M.simage p) q (S.beforeHwS h) = some a ∧ S.firstAnswerS (M.simage p) q (S.beforeHwS h') = some a'
        ∧
      a ≠ a' ∧ S.answersButS (M.simage p) os q (S.beforeHwS h) = S.answersButS (M.simage p) os q (S.beforeHwS h') ∧
      S.observe (M.simage p) hw 0 (S.traceOf os (S.beforeHwS h)) ≠ S.observe (M.simage p) hw 0 (S.traceOf os
        (S.beforeHwS h'))) ∧
  (∃ p h, M.accepts p ∧ M.rowsHold p h ∧ IdealRun.RunWithUnit (impl M p h) (M.init p)) ∧
  (∃ p h, M.accepts p ∧ M.rowsHold p h ∧ IdealRun.RunWithUnit (implB (M.execsB p h) (M.decl p).outside
    (durableOfText p)) []) ∧
  (∃ p os hw, ∃ tr : S.STrace, ∃ s, M.accepts p ∧ M.hwOkS p hw ∧ S.OsOk (M.scontract p) os ∧ hw.sampling = true ∧
    S.SRun (M.simage p) os hw (S.SState.start os) tr s ∧
    S.OutsideKeeps tr (M.simage p) hw hw.confined ∧ (∀ c, IdealRun.Done (S.implS (M.simage p) os hw) c s) ∧
    (∃ pre post j a₁ a₂ r v, ∃ s₁ s₂ s₃ : S.SState,
      tr = pre ++ (s₁, .exec j a₁) :: (s₂, .sampled (.reg j r) v) :: (s₃, .exec j a₂) :: post ∧
      (S.implS (M.simage p) os hw).visible (some (.exec j a₁, S.touchedWords (M.simage p) os s₁ (.exec j a₁))) = false ∧
      ¬ IdealRun.Done (S.implS (M.simage p) os hw) j s₂) ∧
    ((tr.map fun q => some (q.2, S.touchedWords (M.simage p) os q.1 q.2)).filter
      (S.implS (M.simage p) os hw).visible).length ≥ 2)

/-- The rest of `CodeModel.NonVacuous`: the premise witnesses and refuters of
    `CodeModel.NonVacuousMid` together with the occurrence conjuncts of `CodeModel.NonVacuousTail`. -/
def CodeModel.NonVacuousRest (M : CodeModel) : Prop :=
  M.NonVacuousMid ∧ M.NonVacuousTail

end Gabbro.Core.Goal
