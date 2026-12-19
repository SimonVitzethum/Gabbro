module

public import Core.Trusted.Goal.Statement

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The legs of the goal without non-degeneracy (assignment K3-A9): `GabbroGoalLegs` is the body of
  `GabbroGoal` without its first conjunct `M.NonVacuous`, copied conjunct for conjunct, so that the
  legs of the test model `M0` can be assembled before its non-degeneracy (PERFECT-MODEL §8, K3:
  first the legs without `NonVacuous` for one program). The SC conjunct keeps the form
  `Statement.lean` states for it, over the name `SameThreadsComm`.
-/

/-- The legs of `GabbroGoal` without `M.NonVacuous`: every accepted program keeps every leg over
    A, B and S, exactly as in `GabbroGoal`. -/
def GabbroGoalLegs (M : CodeModel) : Prop :=
  (∀ p, M.accepts p → DeclsWellFormed p) ∧
  (∀ p, M.accepts p → WellFormedText p) ∧
  (∀ p, M.accepts p → (stripText? 0 p.toList).isSome) ∧
  (∀ p, M.accepts p → AdmissibleStart (M.start p)) ∧
  (LoaderOkFree canonicalLoaderFree) ∧
  -- The unconditional site-map pinning below, with the range property of `siteOfAddr`, bounds every named site.
  (∀ p, M.elaborate p = Gabbro.Core.Ref.elaborateText p) ∧
  (∀ p, M.accepts p → 7 ∈ M.rowsOf p) ∧
  (∀ p, M.accepts p → 18 ∈ M.rowsOf p) ∧
  (∀ p, M.accepts p → 19 ∈ M.rowsOf p) ∧
  (∀ p, M.accepts p → (∃ ch q side ts, (M.decl p).session ch = some (q, side, ts)) →
    20 ∈ M.rowsOf p) ∧
  (∀ p, M.accepts p → (M.decl p).faults = none → 3 ∈ M.rowsOf p) ∧
  (∀ p, M.accepts p → (∃ q, (M.decl p).random q ≠ []) → 17 ∈ M.rowsOf p) ∧
  (∀ p, M.accepts p → (∃ q a b k, (M.decl p).guess q = some (a, b, k)) → 17 ∈ M.rowsOf p) ∧
  (∀ p, M.accepts p →
    ((∃ pc r k d pu, (M.code p).instr pc = some (.mac r k d pu)) ∨
      (∃ pc k n pu al, (M.code p).instr pc = some (.crypto k n pu al)) ∨
      (∃ pc k d, (M.code p).instr pc = some (.wrap k d)) ∨
      (∃ pc k sz lb pu ly ex, (M.code p).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
      ∃ pc k st sz lb pu ly ex, (M.code p).instr pc =
        some (.allocS k st sz lb 1 pu ly ex)) →
    5 ∈ M.rowsOf p ∧ 10 ∈ M.rowsOf p ∧ 12 ∈ M.rowsOf p ∧ 15 ∈ M.rowsOf p ∧ 23 ∈ M.rowsOf p) ∧
  (∀ p, M.accepts p →
    ((∃ q, labelOfText p q ≠ 0) ∨
      (∃ c, (M.decl p).clearance c ≠ 0) ∨
      (∃ c, (M.decl p).device c = true ∧ (M.decl p).level (domainsOfText p c) ≠ 0) ∨
      (∃ q, (M.decl p).random q ≠ []) ∨
      (∃ q a b, (M.decl p).privacy q = some (a, b)) ∨
      (∃ q a b k, (M.decl p).guess q = some (a, b, k)) ∨
      (∃ pc k sz lb kd pu ly ex, (M.code p).instr pc = some (.alloc k sz lb kd pu ly ex) ∧ lb ≠ 0) ∨
      (∃ pc k st sz lb kd pu ly ex, (M.code p).instr pc = some (.allocS k st sz lb kd pu ly ex) ∧
        lb ≠ 0) ∨
      (∃ pc k st pg lb pu, (M.code p).instr pc = some (.allocP k st pg lb pu) ∧ lb ≠ 0) ∨
      (∃ pc q pl lb ch rel au, (M.code p).instr pc = some (.send q pl lb ch rel au) ∧ lb ≠ 0) ∨
      ∃ pc r a b, (M.code p).instr pc = some (.ctEq r a b)) →
    5 ∈ M.rowsOf p ∧ 12 ∈ M.rowsOf p ∧ 15 ∈ M.rowsOf p) ∧
  (∀ p c, M.accepts p → (M.decl p).outside c = true → 32 * c ∈ M.rowsOf p) ∧
  (∀ p, M.accepts p → (devicesOfText p ≠ [] ∨ (∃ c, (M.decl p).outside c = true)) →
    13 ∈ M.rowsOf p ∧ 21 ∈ M.rowsOf p ∧ 22 ∈ M.rowsOf p) ∧
  (∀ p h, M.accepts p → M.rowsHold p h → h.faults = false → h.cpuFaults = false → ∀ {es u}, ReachesBy (M.step p h)
    (M.init p) es u →
    M.AGuarantees p h es) ∧
  (∀ p h, M.accepts p → M.rowsHold p h → h.faults = false → h.cpuFaults = false →
    ∀ (s : State) (ctl : Ctx → Ctl), AdmissibleStart s → s.dom = M.initDom p →
      s.durRegion = durableOfText p → AdmissibleCtl (M.code p) ctl → ∀ {es u},
        ReachesBy (M.step p h) ⟨s, ctl, fun _ => 0, []⟩ es u →
        M.AGuaranteesFrom p h s es) ∧
  (∀ p h, M.accepts p → M.rowsHold p h → h.faults = false → h.cpuFaults = false → ∀ x, M.execsB p h x → M.BGuarantees p
    h x) ∧
  (∀ p h, M.accepts p → M.rowsHold p h → ∀ x, M.execsA p h x → M.execsB p h x) ∧
  (∀ p h, M.accepts p → M.rowsHold p h → h.faults = false → h.cpuFaults = false → ∀ ℓ, M.SecureA p h ℓ ∧ M.Secure p h ℓ
    (M.execsB p h) ∧
    ProbNoninterferent (M.code p) (M.decl p) h (M.init p) ℓ (M.lowObs p h ℓ) ∧
    ProbNoninterferentB (M.execsB p h) (M.decl p) (M.initDom p) ℓ (M.lowObsB p h ℓ)) ∧
  (∀ p h, M.accepts p → M.rowsHold p h → IdealRun.RefinesIdeal (impl M p h) (M.init p) ∧
    IdealRun.RefinesIdeal (implB (M.code p) (fun x => ∃ w, M.execsB p { h with isolated := fun _ => false, wall := w } x)
      (M.decl p).outside (durableOfText p)) [] ∧
    (∀ os hw, M.hwOkS p hw → S.OsOk (M.scontract p) os → (S.implS (M.simage p) os hw).Lawful)) ∧
  (∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false → ∀ state label,
    IsInfRun (M.code p) (M.decl p) h (M.init p) state label → FairRun (M.code p) (M.decl p) h state label →
    M.Progresses p state label) ∧
  (∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false → M.Continues p h) ∧
  (∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false → ProgressesB (M.execsB p h) (M.code p) h
    (fun c => (M.decl p).outside c || deviceCtx p c)
    (deviceCtx p)) ∧
  (∀ p h, M.accepts p → M.rowsHold p h → Code.ScOnly (M.code p) → Code.ClockFree (M.code p) →
    ∀ x, M.execsB p h x → (x.NoOutsideWrites (M.decl p).outside ∨ h.mca = true) →
      ∃ y, M.execsA p h y ∧ SameThreadsComm x y) ∧
  (∀ p h h', M.accepts p → M.rowsHold p h → M.rowsHold p h' → h.confined = h'.confined → h.hash = h'.hash → h.mac =
    h'.mac → h.keyOf = h'.keyOf →
    h.faults = h'.faults → h.cpuFaults = h'.cpuFaults → h.crashes = h'.crashes → h.pageWords = h'.pageWords →
      Code.ClockFree (M.code p) →
    (∀ x, M.execsA p h x → ∃ y, M.execsA p h' y ∧ SameThreads Ev.untimed x y) ∧
    ((h'.mca = true → h.mca = true) → ∀ x, M.execsB p h x → ∃ y, M.execsB p h' y ∧ SameThreads Ev.untimed x y)) ∧
  (∀ p h, M.accepts p → M.rowsHold p h → (M.decl p).deterministic = true → h.cpuFaults = false →
    DeterministicRuns (M.execsA p h) (M.decl p).outside ∧ DeterministicRuns (M.execsB p h) (M.decl p).outside) ∧
  (∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false → ∀ ℓ,
    ProbGuarantees (M.code p) (M.decl p) h (M.init p) ℓ ∧ ProbGuaranteesB (M.execsB p h) (M.decl p) h.outsideTouches
      h.wall h.isolated h.freshRandom ℓ (M.initDom p)) ∧
  (∀ p h, M.accepts p → M.rowsHold p h → h.cpuFaults = false →
    SharesKept (M.code p) (M.decl p) h (M.init p) (deviceCtx p) ∧
      SharesKeptB (M.execsB p h) (M.code p) h (fun c => (M.decl p).outside c || deviceCtx p c)
      (deviceCtx p) (M.decl p).share) ∧
  (∀ (ps : List String) (hs : Nat → Hw) w, (∀ p ∈ ps, M.accepts p) →
    (∀ k, k < ps.length → M.rowsHold (ps.getD k "") (hs k)) →
    DualSessions (fun k => M.decl (ps.getD k "")) ps.length w →
    SystemKept (fun k => M.code (ps.getD k "")) (fun k => M.decl (ps.getD k "")) hs ps.length w
      (fun k => M.init (ps.getD k "")) ∧
    SystemKeptB (fun k => M.execsB (ps.getD k "") (hs k)) (fun k => M.code (ps.getD k ""))
      (fun k => M.decl (ps.getD k "")) hs ps.length w) ∧
  (∀ p h, M.accepts p → M.rowsHold p h → h.faults = false → h.cpuFaults = false →
    EffectsFaithful (M.step p h) (M.init p) (sitesOf p) (M.siteOf p)
      (deviceCtx p) ∧
    EffectsFaithfulB (M.execsB p h) (M.code p) h (M.decl p).outside (sitesOf p)
      (M.siteOf p) (deviceCtx p) ∧
    FlowsKept (M.step p h) (M.code p) (M.decl p).level (M.init p) ∧ FlowsKeptB (M.execsB p h) (M.code p) h (M.decl
      p).outside (M.decl p).level ∧
    AnswersCurrent (M.step p h) (M.code p) (M.init p) ∧ AnswersCurrentB (M.execsB p h) (M.code p) h (M.decl p).outside)
      ∧
  (∀ p, M.accepts p → ∀ s, s < (sitesOf p).length → ∃ h, M.rowsHold p h ∧
    SiteReached (M.step p h) (M.init p) (M.siteOf p) (deviceCtx p) s ∧
    SiteReachedB (M.execsB p h) (M.code p) h (M.decl p).outside (M.siteOf p)
      (deviceCtx p) s) ∧
  (∀ p h k pt, M.accepts p → M.rowsHold p h → (M.decl p).faults = some (k, pt) →
    FaultsMasked (M.execsA p h) (M.decl p).outside k pt ∧ FaultsMasked (M.execsB p h) (M.decl p).outside k pt) ∧
  (∀ p, M.srules.Splits p) ∧
  S.SGoal M.srules M.sdeclOf M.scontract (fun p => M.accepts p = true) M.hwOkS ∧
  ∀ p, M.accepts p → (S.osCatalogue (osOfText p)).isSome ∧ durableMappableS p ∧ (M.srules.code p).length ≤ 2 ^ 32 ∧
    M.SRealises p ∧ M.EntryBound p ∧ Code.Bounded (M.code p) ∧
    Code.Closed (M.elaborate p) ∧
    (∀ pc k size label kind purpose layout exec, (M.code p).instr pc ≠
      some (.alloc k size label kind purpose layout exec)) ∧
    (∀ a, deviceBaseOfText p ≤ a → (M.elaborate p).instr a = none) ∧
    (∀ pc t, pc < deviceBaseOfText p → (M.code p).instr pc = some (.jump t) → t < deviceBaseOfText p) ∧
    (∀ pc r t, pc < deviceBaseOfText p → (M.code p).instr pc = some (.branch r t) → t < deviceBaseOfText p) ∧
    (∀ pc i, pc + 1 = deviceBaseOfText p → (M.code p).instr pc = some i →
      (∃ t, i = .jump t) ∨ i = .stop) ∧
  (∀ p pc, M.siteOf p pc = siteOfAddr p pc)


/-- `GabbroGoal` is its legs together with non-degeneracy. -/
theorem gabbroGoal_iff_legs : ∀ M : CodeModel, GabbroGoal M ↔ GabbroGoalLegs M ∧ M.NonVacuous :=
  fun M => ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

end Gabbro.Core.Goal
