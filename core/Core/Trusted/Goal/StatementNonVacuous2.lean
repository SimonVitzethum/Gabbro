module

public import Core.Trusted.Goal.LegsS
public import Core.Trusted.Decl.Elaborate
public import Core.Trusted.Goal.StatementBase

/-
  The second part of `CodeModel.NonVacuous` (see `Goal.StatementNonVacuous` for the first part).
-/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
/-- The rest of `CodeModel.NonVacuous`: every premise witness and refuter after the image-list refuter,
    verbatim as in `Goal.StatementNonVacuous` before the split. -/
def CodeModel.NonVacuousRest (M : CodeModel) : Prop :=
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
    ∃ x, M.execsBFrom p h t0 img ua0 x ∧ ¬ M.BGuarantees p h x) ∧
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ ¬ M.SRealises p) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧ h.cpuFaults = false ∧
    ∃ ℓ, ¬ M.SecureA p h ℓ) ∧
  (∃ p h ℓ, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧ h.cpuFaults = false ∧
    ¬ ProbNoninterferent (M.code p) (M.decl p) h (M.init p)
    ℓ (M.lowObs p h ℓ)) ∧
  (∃ p h ℓ, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧ h.cpuFaults = false ∧
    ¬ ProbNoninterferentB (M.execsB p h) (M.decl p)
    (M.initDom p) ℓ (M.lowObsB p h ℓ) h.freshRandom) ∧
  (∃ p h ℓ, ∃ A A' : Adversary, M.accepts p ∧ M.rowsHold p h ∧
    (∃ hs, ReachedF h.freshRandom (M.decl p) (M.init p) A hs ∧ ReachedF h.freshRandom (M.decl p) (M.init p) A' hs ∧
      A hs ≠ A' hs) ∧
    A.ValidF h.freshRandom (M.code p) (M.decl p) h (M.init p) ∧ A'.ValidF h.freshRandom (M.code p) (M.decl p)
      h (M.init p) ∧
    A.BlindAtF h.freshRandom (M.decl p) (M.init p) ℓ (M.lowObs p h ℓ) ∧ A'.BlindAtF h.freshRandom (M.decl p) (M.init p)
      ℓ (M.lowObs p h ℓ) ∧
    A.SameLowF h.freshRandom (M.decl p) (M.init p) ℓ (M.lowObs p h ℓ) A' ∧
    (h.freshRandom = true → A.OncePerAskF h.freshRandom (M.decl p) (M.init p)) ∧
    (h.freshRandom = true → A'.OncePerAskF h.freshRandom (M.decl p) (M.init p))) ∧
  (∃ p h ℓ, ∃ A A' : AdversaryB, M.accepts p ∧ M.rowsHold p h ∧
    (∃ hs, ReachedBF h.freshRandom (M.decl p) (M.initDom p) A hs ∧ ReachedBF h.freshRandom (M.decl p) (M.initDom p)
      A' hs ∧ A hs ≠ A' hs) ∧
    A.ValidF h.freshRandom (M.execsB p h) (M.decl p) (M.initDom p) ∧ A'.ValidF h.freshRandom (M.execsB p h) (M.decl p)
      (M.initDom p) ∧
    A.BlindAtF h.freshRandom (M.decl p) (M.initDom p) ℓ (M.lowObsB p h ℓ) ∧ A'.BlindAtF h.freshRandom (M.decl p)
      (M.initDom p) ℓ (M.lowObsB p h ℓ) ∧
    A.SameLowF h.freshRandom (M.decl p) (M.initDom p) ℓ (M.lowObsB p h ℓ) A' ∧
    (h.freshRandom = true → A.OncePerAskF h.freshRandom (M.decl p) (M.initDom p)) ∧
    (h.freshRandom = true → A'.OncePerAskF h.freshRandom (M.decl p) (M.initDom p))) ∧
  (∃ p, ¬ M.accepts p ∧ ¬ DeclsWellFormed p) ∧
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ (S.osCatalogue (osOfText p)).isNone) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧ h.cpuFaults = false ∧
    ∃ ℓ, ¬ M.Secure p h ℓ (M.execsB p h)) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = true ∧ h.cpuFaults = false ∧
    ¬ IdealRun.RefinesIdeal (impl M p h) (M.init p)) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = true ∧
    ¬ IdealRun.RefinesIdeal (implB (M.code p) (fun x => ∃ w, M.execsB p
      { h with isolated := fun _ => false, wall := w } x)
      (M.decl p).outside (durableOfText p)) []) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧ h.cpuFaults = false ∧
    ¬ IdealRun.RefinesIdeal (impl M p h) (M.init p)) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧ h.cpuFaults = false ∧
    ¬ IdealRun.RefinesIdeal (implB (M.code p) (fun x => ∃ w, M.execsB p
      { h with isolated := fun _ => false, wall := w } x)
      (M.decl p).outside (durableOfText p)) []) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.cpuFaults = false ∧ ∃ state label,
    IsInfRun (M.code p) (M.decl p) h (M.init p) state label ∧ FairRun (M.code p) (M.decl p) h state label ∧
    ¬ M.Progresses p state label) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.cpuFaults = false ∧ ¬ M.Continues p h) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.cpuFaults = false ∧
    ¬ ProgressesB (M.execsB p h) (M.code p) h (fun c =>
    (M.decl p).outside c || deviceCtx p c)
    (deviceCtx p)) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ Code.ScOnly (M.code p) ∧ Code.ClockFree (M.code p) ∧
    ∃ x, M.execsB p h x ∧ x.NoOutsideWrites (M.decl p).outside ∧ ∀ y, M.execsA p h y → ¬ SameThreadsComm x y) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ (M.decl p).deterministic = true ∧ h.cpuFaults = false ∧
    ¬ DeterministicRuns (M.execsA p h) (M.decl p).outside) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ (M.decl p).deterministic = true ∧ h.cpuFaults = false ∧
    ¬ DeterministicRuns (M.execsB p h) (M.decl p).outside) ∧
  (∀ k, k < 5 → ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ ProbOnly (M.decl p) k ∧ h.cpuFaults = false ∧
    ¬ ProbGuarantees (M.code p) (M.decl p) h (M.init p) 0) ∧
  (∀ k, k < 5 → ∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ ProbOnly (M.decl p) k ∧ h.cpuFaults = false ∧
    ¬ ProbGuaranteesB (M.execsB p h) (M.decl p) h.outsideTouches h.wall h.isolated h.freshRandom 0 (M.initDom p)) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.cpuFaults = false ∧
    ¬ SharesKept (M.code p) (M.decl p) h (M.init p) (deviceCtx
    p)) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.cpuFaults = false ∧
    ¬ SharesKeptB (M.execsB p h) (M.code p) h (fun c =>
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
    ¬ FlowsKept (M.step p h) (M.code p) (M.decl p).level
    (M.init p)) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧ h.cpuFaults = false ∧
    ¬ FlowsKeptB (M.execsB p h) (M.code p) h (M.decl
    p).outside (M.decl p).level) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧ h.cpuFaults = false ∧
    ¬ AnswersCurrent (M.step p h) (M.code p) (M.init p) (M.decl p).outside) ∧
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ h.faults = false ∧ h.cpuFaults = false ∧
    ¬ AnswersCurrentB (M.execsB p h) (M.code p) h (M.decl
    p).outside) ∧
  (∃ p h k pt, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ (M.decl p).faults = some (k, pt) ∧ ¬ FaultsMasked
    (M.execsA p h) (M.decl p).outside k pt) ∧
  (∃ p h k pt, ¬ M.accepts p ∧ WellFormedText p ∧ M.rowsHold p h ∧ (M.decl p).faults = some (k, pt) ∧ ¬ FaultsMasked
    (M.execsB p h) (M.decl p).outside k pt) ∧
  (∃ (ps : List String) (hs : Nat → Hw) (w : Wiring), (∃ p ∈ ps, ¬ M.accepts p) ∧ (∀ p ∈ ps, WellFormedText p) ∧
    (∀ k, k < ps.length → M.rowsHold (ps.getD k "") (hs k)) ∧
    DualSessions (fun k => M.decl (ps.getD k "")) ps.length w ∧
    ¬ SystemKept (fun k => M.code (ps.getD k "")) (fun k => M.decl (ps.getD k "")) hs ps.length w
      (fun k => M.init (ps.getD k ""))) ∧
  (∃ (ps : List String) (hs : Nat → Hw) (w : Wiring), (∃ p ∈ ps, ¬ M.accepts p) ∧ (∀ p ∈ ps, WellFormedText p) ∧
    (∀ k, k < ps.length → M.rowsHold (ps.getD k "") (hs k)) ∧
    DualSessions (fun k => M.decl (ps.getD k "")) ps.length w ∧
    ¬ SystemKeptB (fun k => M.execsB (ps.getD k "") (hs k)) (fun k => M.code (ps.getD k ""))
        (fun k => M.decl (ps.getD k "")) hs ps.length w) ∧
  (∃ (ps : List String) (oss : Nat → S.Os) (hws : Nat → S.SHw) (w : List S.SLink), (∃ p ∈ ps, ¬ M.accepts p) ∧ (∀ p ∈
    ps, WellFormedText p) ∧ w ≠ [] ∧
    (∀ k, k < ps.length → M.hwOkS (ps.getD k "") (hws k) ∧ S.OsOk (M.scontract (ps.getD k "")) (oss k)) ∧
    ¬ S.SystemKept (fun k => M.simage (ps.getD k "")) oss hws ps.length w) ∧
  (∃ p s, ¬ M.accepts p ∧ WellFormedText p ∧ s < (sitesOf p).length ∧ (∃ h, M.rowsHold p h) ∧ ∀ h, M.rowsHold p h →
    ¬ SiteReached (M.step p h) (M.init p) (M.siteOf p) (deviceCtx p) s ∧
    ¬ SiteReachedB (M.execsB p h) (M.code p) h (M.decl p).outside (M.siteOf p)
      (deviceCtx p) s) ∧
  (∃ p h s, M.accepts p ∧ M.rowsHold p h ∧ h.crashes = false ∧ s < (sitesOf p).length ∧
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
  (∃ p, ¬ M.accepts p ∧ (stripText? 0 p.toList) = none) ∧
  (∀ p, M.accepts p → ∃ h, M.rowsHold p h) ∧
  (∀ p, M.accepts p → ∃ hw os, M.hwOkS p hw ∧ S.OsOk (M.scontract p) os) ∧
  (∃ p h es u, M.accepts p ∧ M.rowsHold p h ∧ h.cpuFaults = false ∧ ReachesBy (M.step p h) (M.init p) es u ∧
    AnswersAsked (emitted CEv.emit es) ∧ (∃ (i : Nat) (c : Ctx) (m : Msg), (emitted CEv.emit es)[i]? = some (Step.recv c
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
      (M.init p) ℓ ∧ NeighbourF h.freshRandom (M.decl p) (M.init p) q A A' ∧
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
    NeighbourBF h.freshRandom (M.decl p) (M.initDom p) q A A' ∧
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
    S.OnceS (M.simage p) os hw A' ∧ S.NeighbourSF (M.simage p) os hw q A A' ∧
    S.BlindSF (M.simage p) os hw ℓ A A ∧ S.BlindSF (M.simage p) os hw ℓ A' A' ∧ S.PayloadBlindSF (M.simage p)
      os hw ℓ A ∧
    S.PayloadBlindSF (M.simage p) os hw ℓ A' ∧
    (∃ h, S.ReachedSF (M.simage p) os hw A h ∧ S.ReachedSF (M.simage p) os hw A' h ∧ A h ≠ A' h ∧ S.beforeHwS h = h) ∧
    ∃ m, ∃ T : List S.SObs → Prop,
      S.probSF (M.simage p) os hw A (fun h => T (S.observe (M.simage p) hw ℓ (S.traceOf os (S.beforeHwS h)))) m ≠
        S.probSF (M.simage p) os hw A' (fun h => T (S.observe (M.simage p) hw ℓ (S.traceOf os (S.beforeHwS h)))) m) ∧
  (∃ p os hw q pr r b, ∃ A : S.SAdversary, M.accepts p ∧ M.hwOkS p hw ∧ S.OsOk (M.scontract p) os ∧
    (M.simage p).decl.guess q = some (pr, r, b) ∧ (M.simage p).decl.random q ≠ [] ∧ 0 < b ∧ pr < r ∧
    S.ValidSF (M.simage p) os hw A ∧ S.OnceS (M.simage p) os hw A ∧ S.BlindSF (M.simage p) os hw 0 A A ∧
    S.PayloadBlindSF (M.simage p) os hw 0 A ∧
    (∃ h, S.ReachedSF (M.simage p) os hw A h ∧ (S.firstAnswerS (M.simage p) q (S.beforeHwS h)).isSome ∧ S.answersAllS
      (M.simage p) (S.beforeHwS h) ≤ b) ∧
    ∃ h h' a a', S.ReachedSF (M.simage p) os hw A h ∧ S.ReachedSF (M.simage p) os hw A h' ∧ h.length = h'.length ∧
      S.firstAnswerS (M.simage p) q (S.beforeHwS h) = some a ∧ S.firstAnswerS (M.simage p) q (S.beforeHwS h') = some a'
        ∧
      a ≠ a' ∧ S.answersButS (M.simage p) os q (S.beforeHwS h) = S.answersButS (M.simage p) os q (S.beforeHwS h') ∧
      S.observe (M.simage p) hw 0 (S.traceOf os (S.beforeHwS h)) ≠ S.observe (M.simage p) hw 0 (S.traceOf os
        (S.beforeHwS h'))) ∧
  (∃ p h, M.accepts p ∧ M.rowsHold p h ∧ IdealRun.RunWithUnit (impl M p h) (M.init p)) ∧
  (∃ p h, M.accepts p ∧ M.rowsHold p h ∧ IdealRun.RunWithUnit (implB (M.code p) (fun x => ∃ w, M.execsB p { h with
    isolated := fun _ => false, wall := w } x) (M.decl p).outside (durableOfText p)) []) ∧
  (∃ p os hw, ∃ tr : S.STrace, ∃ s, M.accepts p ∧ M.hwOkS p hw ∧ S.OsOk (M.scontract p) os ∧ hw.sampling = true ∧
    S.SRun (M.simage p) os hw (S.SState.start os) tr s ∧
    S.OutsideKeeps tr (M.simage p) hw hw.confined ∧ (∀ c, IdealRun.Done (S.implS (M.simage p) os hw) c s) ∧
    (∃ pre post j a₁ a₂ r v, ∃ s₁ s₂ s₃ : S.SState,
      tr = pre ++ (s₁, .exec j a₁) :: (s₂, .sampled (.reg j r) v) :: (s₃, .exec j a₂) :: post ∧
      (S.implS (M.simage p) os hw).visible (some (.exec j a₁, S.touchedWords (M.simage p) os s₁ (.exec j a₁))) = false ∧
      ¬ IdealRun.Done (S.implS (M.simage p) os hw) j s₂) ∧
    ((tr.map fun q => some (q.2, S.touchedWords (M.simage p) os q.1 q.2)).filter
      (S.implS (M.simage p) os hw).shown).length ≥ 2) ∧
  -- Occurrence of every CEv/Step/Ev kind except glitch/clockRead and the kinds rows 24–31 forbid (for
  -- the texts that select 28/30)
  -- (accepted texts always select those rows; their refuters are in `StatementNonVacuous`).
  (∀ e : CEv, (∀ c pc r v cap, e ≠ .glitch c pc r v cap) → (∀ c pc r v cap npc, e ≠ .undSet c pc r v
    cap npc) → (∀ snap, e ≠ .restore snap) → (∀ c d, e ≠ .clockJump c d) →
    ∃ p h, M.accepts p ∧ M.rowsHold p h ∧ ∃ s t e', Reaches
    (M.step p h) (M.init p) s ∧ M.step p h s (some e') t ∧ e'.ctorIdx = e.ctorIdx) ∧
  (∀ r : Step, (∀ c pc g v cap, r ≠ .glitch c pc g v cap) → (∀ c v, r ≠ .clockRead c v) →
    (∀ l, r ≠ .undRead l) → (∀ l v, r ≠ .undWrite l v) → (∀ c pc g v cap npc, r ≠ .undReg c pc g v cap
    npc) → (∀ l, r ≠ .copyOut l) → (∀ l, r ≠ .physObs l) → (∀ snap, r ≠ .restore snap) →
    (∀ c d, r ≠ .clockJump c d) → (∀ d, r ≠ .resetDev d) →
    (∀ c base size label kind purpose dur layout exec shape content,
      r ≠ .allocFresh c base size label kind purpose dur layout exec shape content) → ∃ p h,
    M.accepts p ∧ M.rowsHold p h ∧ ∃ s e t r', Reaches (M.step p h) (M.init p) s ∧ M.step p h s e t ∧
    r' ∈ CEv.emit e ∧ r'.ctorIdx = r.ctorIdx) ∧
  (∀ e : Ev, (∀ c pc r v h, e ≠ .glitch c pc r v h) → (∀ c v, e ≠ .clockRead c v) →
    (∀ l v, e ≠ .undRead l v) → (∀ l v, e ≠ .undWrite l v) → (∀ c pc g v h npc, e ≠ .undSet c pc g v h
    npc) → (∀ l v, e ≠ .copyOut l v) → (∀ l v, e ≠ .physObs l v) → e ≠ .restore →
    (∀ c d, e ≠ .clockJump c d) → (∀ d, e ≠ .resetDev d) →
    (∀ c base size gen owner label kind purpose dur ly shp content,
      e ≠ .allocFresh c base size gen owner label kind purpose dur ly shp content) → ∃ p h, M.accepts p ∧
    M.rowsHold p h ∧ ∃ x i e', M.execsB p h x ∧ x.event i = some e' ∧ e'.ctorIdx = e.ctorIdx) ∧
  (∀ ch : TChoice, ∃ p h, M.accepts p ∧ M.rowsHold p h ∧ ∃ s t c pc n cell w ch' sc ds,
    Reaches (M.step p h) (M.init p) s ∧ M.step p h s (some (.spec c pc n cell w sc ds)) t ∧ ch' ∈ sc ∧
    ch'.ctorIdx = ch.ctorIdx ∧ TakenWhole n sc) ∧
  ∀ ch : TChoice, ∃ p h, M.accepts p ∧ M.rowsHold p h ∧ ∃ x i c pc n cell w ch' sc ds, M.execsB p h x ∧
    x.event i = some (.spec c pc n cell w sc ds) ∧ ch' ∈ sc ∧ ch'.ctorIdx = ch.ctorIdx ∧ TakenWhole n sc ∧
  (∃ p, ¬ M.accepts p ∧ ¬ WellFormedText p ∧
    ∃ (i : Nat) (k size : Operand) (label kind purpose : Nat) (exec : Bool), (lineForms p)[i]? =
      some (LineForm.atom (.alloc k size label kind purpose exec))) ∧
  (∃ p, ¬ M.accepts p ∧ ¬ WellFormedText p ∧
    ∃ c l, (c, l) ∈ entriesOfText p ∧ addrOfText p l = (placed p).length) ∧
  (∃ p, ¬ M.accepts p ∧ ¬ WellFormedText p ∧
    ∃ pc k size label kind purpose layout exec, (M.code p).instr pc =
      some (.alloc k size label kind purpose layout exec) ∧
      ∃ (i : Nat) (kk ss : Operand), (lineForms p)[i]? = some (LineForm.atom (.alloc kk ss label kind purpose exec))) ∧
  (∃ p, ¬ M.accepts p ∧ ¬ WellFormedText p ∧ (∃ c, deviceCtx p c = true) ∧
    ∃ pc k size label kind purpose layout exec, (M.code p).instr pc =
      some (.alloc k size label kind purpose layout exec) ∧
      ∃ (i : Nat) (kk ss : Operand), (lineForms p)[i]? = some (LineForm.atom (.alloc kk ss label kind purpose exec))) ∧
  (∃ x : Execution, (∀ i j h e a d l w h' e', x.event i = some (.access h e a d) →
    x.event j = some (.drainDev l) → e.loc = l → e'.ctx ≠ e.ctx →
    newestDevWriteAt x.event l w j h' e' → Hb x i j ∨ Hb x j i) ∧
    (∃ w h e, x.event w = some (.devWrite h e)) ∧ ∃ j l, x.event j = some (.drainDev l)) ∧
  (∃ x : Execution, ¬ ∀ i j h e a d l w h' e', x.event i = some (.access h e a d) →
    x.event j = some (.drainDev l) → e.loc = l → e'.ctx ≠ e.ctx →
    newestDevWriteAt x.event l w j h' e' → Hb x i j ∨ Hb x j i) ∧
  (∃ x : Execution, (∀ i h e, x.event i = some (.devWrite h e) →
    ∃ n c size owner label kind purpose dur ly shp,
      x.event n = some (.alloc c h.base size h.gen owner label kind purpose dur ly shp) ∧ n < i ∧
      h.base ≤ e.loc ∧ ly (e.loc - h.base) = some (e.ty, e.width) ∧ 0 < e.width ∧
      e.loc - h.base + e.width ≤ size ∧ (e.kind.writes = true → kind ≠ .code)) ∧
    ∃ i h e, x.event i = some (.devWrite h e)) ∧
  (∃ x : Execution, ¬ ∀ i h e, x.event i = some (.devWrite h e) →
    ∃ n c size owner label kind purpose dur ly shp,
      x.event n = some (.alloc c h.base size h.gen owner label kind purpose dur ly shp) ∧ n < i ∧
      h.base ≤ e.loc ∧ ly (e.loc - h.base) = some (e.ty, e.width) ∧ 0 < e.width ∧
      e.loc - h.base + e.width ≤ size ∧ (e.kind.writes = true → kind ≠ .code)) ∧
  (∃ (size : Nat) (layout : Nat → Option (Nat × Nat)), LayoutOk size layout) ∧
  (∃ (size : Nat) (layout : Nat → Option (Nat × Nat)), ¬ LayoutOk size layout) ∧
  (∃ s : State, memorySafeAt s (.drainDev 0)) ∧
  (∃ s : State, ¬ memorySafeAt s (.drainDev 0)) ∧
  (∃ x : Execution, (∀ i l w h e, x.event i = some (.drainDev l) →
    newestDevWriteAt x.event l w i h e → x.LiveAt w h.base h.gen ∧
    ¬ x.EndedBefore h.base h.gen i ∧
    ¬ ∃ k, Hb x w k ∧ k < i ∧ x.Loses e.ctx h k ∧
      (h.write = false ∨ ∀ g, k ≤ g → g < i → ¬ x.Gives e.ctx h g)) ∧
    (∃ w h e, x.event w = some (.devWrite h e)) ∧ ∃ i l, x.event i = some (.drainDev l)) ∧
  (∃ x : Execution, ¬ ∀ i l w h e, x.event i = some (.drainDev l) →
    newestDevWriteAt x.event l w i h e → x.LiveAt w h.base h.gen ∧
    ¬ x.EndedBefore h.base h.gen i ∧
    ¬ ∃ k, Hb x w k ∧ k < i ∧ x.Loses e.ctx h k ∧
      (h.write = false ∨ ∀ g, k ≤ g → g < i → ¬ x.Gives e.ctx h g)) ∧
  (∃ x : Execution, (∀ i j l w h' e' h e a d, x.event i = some (.drainDev l) →
    x.event j = some (.access h e a d) → e.loc = l → e'.ctx ≠ e.ctx →
    newestDevWriteAt x.event l w i h' e' → Hb x i j ∨ Hb x j i) ∧
    (∃ w h e, x.event w = some (.devWrite h e)) ∧ ∃ j l, x.event j = some (.drainDev l)) ∧
  (∃ x : Execution, ¬ ∀ i j l w h' e' h e a d, x.event i = some (.drainDev l) →
    x.event j = some (.access h e a d) → e.loc = l → e'.ctx ≠ e.ctx →
    newestDevWriteAt x.event l w i h' e' → Hb x i j ∨ Hb x j i) ∧
  (∃ x : Execution, (∀ i j h e c h', x.event i = some (.devWrite h e) →
    x.event j = some (.erase c h') → h'.base = h.base → h'.gen = h.gen →
    Hb x i j ∨ Hb x j i) ∧
    (∃ i h e, x.event i = some (.devWrite h e)) ∧ ∃ j c h, x.event j = some (.erase c h)) ∧
  (∃ x : Execution, ¬ ∀ i j h e c h', x.event i = some (.devWrite h e) →
    x.event j = some (.erase c h') → h'.base = h.base → h'.gen = h.gen →
    Hb x i j ∨ Hb x j i) ∧
  (∃ x : Execution, (∀ i j l w h' e' c h, x.event i = some (.drainDev l) →
    x.event j = some (.erase c h) → newestDevWriteAt x.event l w i h' e' →
    (∃ a size o lb kd pu, x.Created a h.base size h.gen o lb kd pu ∧ h.base ≤ l ∧
      l < h.base + size) → Hb x i j ∨ Hb x j i) ∧
    (∃ w h e, x.event w = some (.devWrite h e)) ∧ ∃ i l, x.event i = some (.drainDev l)) ∧
  (∃ x : Execution, ¬ ∀ i j l w h' e' c h, x.event i = some (.drainDev l) →
    x.event j = some (.erase c h) → newestDevWriteAt x.event l w i h' e' →
    (∃ a size o lb kd pu, x.Created a h.base size h.gen o lb kd pu ∧ h.base ≤ l ∧
      l < h.base + size) → Hb x i j ∨ Hb x j i) ∧
  (∃ x : Execution, (∀ i h e, x.event i = some (.devWrite h e) →
    (e.kind.writes = true → h.write = true) ∧ e.loc < 2 ^ 64 ∧
    ∃ n size owner label kind purpose, x.Created n h.base size h.gen owner label kind purpose ∧
      h.base ≤ e.loc ∧ e.loc < h.base + size ∧ n < i ∧ h.base + size ≤ 2 ^ 64 ∧
      (e.kind.writes = true → kind ≠ .code)) ∧
    ∃ i h e, x.event i = some (.devWrite h e)) ∧
  (∃ x : Execution, ¬ ∀ i h e, x.event i = some (.devWrite h e) →
    (e.kind.writes = true → h.write = true) ∧ e.loc < 2 ^ 64 ∧
    ∃ n size owner label kind purpose, x.Created n h.base size h.gen owner label kind purpose ∧
      h.base ≤ e.loc ∧ e.loc < h.base + size ∧ n < i ∧ h.base + size ≤ 2 ^ 64 ∧
      (e.kind.writes = true → kind ≠ .code)) ∧
  (∃ x : Execution, (∀ i h e, x.event i = some (.devWrite h e) → e.kind.writes = true →
    ∀ lb, x.CellLabel i h lb → Flows e.label lb) ∧
    ∃ i h e, x.event i = some (.devWrite h e)) ∧
  (∃ x : Execution, ¬ ∀ i h e, x.event i = some (.devWrite h e) → e.kind.writes = true →
    ∀ lb, x.CellLabel i h lb → Flows e.label lb) ∧
  -- Row 28 (`monotonicClock`) is forced for a text that reads the clock, and row 31 (`zeroesFresh`)
  -- always, each pinned as row 18 pins its row. Rows 29 and 30 are selected by `rowsOfText` itself
  -- (every text, resp. every device/outside text), so their refuters are the hardware choices
  -- without the field in which the row's step occurs (below).
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ (∃ pc r, (M.code p).instr pc = some (.clock r)) ∧
    28 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧
    24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧ ForcedRowsBut28 M p) ∧
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ 31 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧
    19 ∈ rowsOfText p ∧ 24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    29 ∈ rowsOfText p ∧ ForcedRows M p) ∧
  -- Rows 28–31 refuters (in `StatementNonVacuous`): without the row the attacker step occurs.
  -- Rows 28–31 are not vacuous: without the row the attacker step occurs (on A, B and S alike),
  -- under the gate its field names, and no accepted text (which selects the row) admits it.
  -- Row 28: a clock jump deviating from the monotonic clause. Row 29: a register glitch on hardware
  -- whose registers do not fault (`cpuFaults = false`), which only the mid-run field change admits.
  -- Row 30: a partial reset of a device context. Row 31: an unzeroed fresh allocation (on S, a
  -- fresh range holding earlier bytes, against `MemSafe`).
  (∃ p h es u c d, ¬ (h.wall [] = 0 ∧ ∀ tl x, h.wall tl + x.2 ≤ h.wall (tl ++ [x])) ∧
    ReachesBy (M.step p h) (M.init p) es u ∧ (some (.clockJump c d)) ∈ es) ∧
  (∃ p h x i c d, ¬ (h.wall [] = 0 ∧ ∀ tl x', h.wall tl + x'.2 ≤ h.wall (tl ++ [x'])) ∧
    M.execsB p h x ∧ x.event i = some (.clockJump c d)) ∧
  (∃ (p : String) (os : S.Os) (hw : S.SHw) (tr : S.STrace) (i : Nat) (st : S.SState) (v : Nat),
    hw.monotonicClock = false ∧ S.Runs (M.simage p) os hw tr ∧
    tr[i]? = some (st, S.SEv.clockJump v)) ∧
  (∃ p h es u c pc r v cap, h.stableHw = false ∧ h.cpuFaults = false ∧
    ReachesBy (M.step p h) (M.init p) es u ∧ (some (.glitch c pc r v cap)) ∈ es) ∧
  (∃ p h x i c pc r v hh, h.stableHw = false ∧ h.cpuFaults = false ∧ M.execsB p h x ∧
    x.event i = some (.glitch c pc r v hh)) ∧
  (∃ (p : String) (os : S.Os) (hw : S.SHw) (tr : S.STrace) (i : Nat) (st : S.SState) (k : Nat) (r : S.GReg) (v : Nat),
    hw.stableHw = false ∧ hw.cpuFaults = false ∧
    S.Runs (M.simage p) os hw tr ∧ tr[i]? = some (st, S.SEv.glitch k r v)) ∧
  (∃ p h es u d, h.noPartialReset = false ∧ ReachesBy (M.step p h) (M.init p) es u ∧
    (some (.env (.resetDev d))) ∈ es) ∧
  (∃ p h x i d, h.noPartialReset = false ∧ M.execsB p h x ∧ x.event i = some (.resetDev d)) ∧
  (∃ (p : String) (os : S.Os) (hw : S.SHw) (tr : S.STrace) (i : Nat) (st : S.SState) (k : Nat),
    hw.noPartialReset = false ∧ S.Runs (M.simage p) os hw tr ∧
    tr[i]? = some (st, S.SEv.resetDev k)) ∧
  (∃ p h es u c base size label kind purpose dur layout exec shape content,
    h.zeroesFresh = false ∧ ReachesBy (M.step p h) (M.init p) es u ∧
    (.allocFresh c base size label kind purpose dur layout exec shape content) ∈ emitted CEv.emit es) ∧
  (∃ p h x i c base size gen owner label kind purpose dur ly shp content,
    h.zeroesFresh = false ∧ M.execsB p h x ∧
    x.event i = some (.allocFresh c base size gen owner label kind purpose dur ly shp content)) ∧
  (∃ p os hw tr, os.zeroesMaps = false ∧ S.Runs (M.simage p) os hw tr ∧
    ¬ S.MemSafe tr (M.simage p)) ∧
  -- Row 30's warm restart (F5a): without the row a restart leaves device state alive.
  (∃ p h es u, h.noPartialReset = false ∧ (h.crashes = true ∨ h.stableHw = false) ∧
    ReachesBy (M.step p h) (M.init p) es u ∧ (some (.env .crashWarm)) ∈ es) ∧
  (∃ p h x i, h.noPartialReset = false ∧ (h.crashes = true ∨ h.stableHw = false) ∧
    M.execsB p h x ∧ x.event i = some .crashWarm) ∧
  (∃ (p : String) (os : S.Os) (hw : S.SHw) (tr : S.STrace) (i : Nat) (st : S.SState),
    hw.noPartialReset = false ∧ (hw.crashes = true ∨ hw.stableHw = false) ∧
    S.Runs (M.simage p) os hw tr ∧ tr[i]? = some (st, S.SEv.crashWarm))

end Gabbro.Core.Goal
