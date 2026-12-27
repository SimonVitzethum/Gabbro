module

public import Core.Trusted.Goal.LegsS
public import Core.Trusted.Decl.Elaborate
public import Core.Trusted.Goal.StatementBase
public import Core.Trusted.Goal.StatementNonVacuousHead
public import Core.Trusted.Goal.StatementNonVacuous2

/- `CodeModel.NonVacuous`: premise witnesses, refuters and occurrence of every step/event kind.
    Head in `Goal.StatementNonVacuousHead`, rest in `Goal.StatementNonVacuous2`. -/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- Not degenerate. Accepted programs exist; selected rows can hold; conditional premise bundles hold accepted at full
    strength. Every S/A/B event, step and transient kind occurs in an accepted run, except the kinds rows 24–27 and
    29/31 (and, for the texts that select them, rows 28/30) forbid: accepted texts select those rows, so their steps
    occur only without the row (the refuters below). Each breakable leg is broken by a refused program (well-formed
    texts except where noted). Ideal/probabilistic premises are satisfiable non-trivially; each bound kind is broken by
    a refused program declaring only it. -/

def CodeModel.NonVacuous (M : CodeModel) : Prop :=
  M.NonVacuousHead ∧
  -- The visible-row conjuncts of `GabbroGoal` are not vacuous, and each pins the ground of refusal: the
  -- refused text is well formed and carries every row `GabbroGoal` forces for it except the pinned one
  -- (the always rows with 29 and 31, and `ForcedRows` minus the pinned row's own component).
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ 7 ∉ rowsOfText p ∧ 18 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧
    24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧ ForcedRows M p) ∧
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ (∃ q, (M.decl p).random q ≠ []) ∧
    17 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧
    24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧ ForcedRowsBut17 M p) ∧
  -- The row-17 B refuter carries the probabilistic leg's gates (`rowsHold`, `cpuFaults = false`
  -- as the leg states them, and the refused well-formed text), so it breaks the leg as stated.
  (∃ p h, ¬ M.accepts p ∧ WellFormedText p ∧ (∀ i ∈ alwaysRows, i ∈ M.rowsOf p) ∧ ForcedRowsBut17 M p ∧
    M.rowsHold p h ∧ h.faults = false ∧ h.freshRandom = false ∧ (∃ q, (M.decl p).random q ≠ []) ∧
    ¬ ProbGuaranteesB (InEnvelopeB (M.decl p) (M.execsB p h)) (M.decl p) h.outsideTouches h.wall h.isolated
      h.freshRandom 0 (M.initDom p) (timeKept p h)) ∧
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ 19 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧
    24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧ ForcedRows M p) ∧
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ (∃ ch q side ts, (M.decl p).session ch = some (q, side, ts)) ∧
    20 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧
    24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧ ForcedRowsBut20 M p) ∧
  -- Row 18: refused with every other forced row present (above); satisfiable with `PlatformOk`.
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ 18 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧
    24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧ ForcedRows M p) ∧
  -- Row 3 (`reliable`): refused with its trigger present (no fault envelope, `faults = none`)
  -- and every other forced row present, its own forced component dropped (`ForcedRowsBut3`).
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ (M.decl p).faults = none ∧ 3 ∉ rowsOfText p ∧
    7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧
    24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧ ForcedRowsBut3 M p) ∧
  -- Row 4 (`bounded`): refused with its trigger present (a declared budget or hold limit) and
  -- no `bounded` row selected, every other forced row present (`ForcedRowsBut4`).
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧
    ((∃ c n, (M.decl p).budget c = some n) ∨ (∃ l n, (M.decl p).holdLimit l = some n)) ∧
    (∀ m, 32 * m + 4 ∉ rowsOfText p) ∧
    7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧
    24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧ ForcedRowsBut4 M p) ∧
  (∃ h : Hw, h.PlatformOk ∧ h.imageIntact = true) ∧
  -- The secret, confinement and crypto row conjuncts are not vacuous, each with the refusal ground pinned.
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ SecretTrigger M p ∧
    12 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧
    24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧ ForcedRowsBut12 M p) ∧
  -- The time operands take (`t`, row 5) and the frequency (row 37): a text with a secret that states neither the row
  -- nor the open channel is refused for that alone; with either of the two one is accepted, and one that names the
  -- timing open holds its rows on hardware whose durations follow operands.
  (∀ t : Bool, ∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ SecretTrigger M p ∧
    (if t then 5 else 37) ∉ rowsOfText p ∧ (if t then opensTiming p else opensFrequency p) = false ∧
    7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧
    24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧
      ForcedRowsStating M p (if t then FrequencyStated p else TimingStated p)) ∧
  (∀ b, ∃ p, M.accepts p ∧ SecretTrigger M p ∧ opensTiming p = false ∧ opensFrequency p = b) ∧
  (∃ p h, M.accepts p ∧ SecretTrigger M p ∧ opensTiming p = true ∧ M.rowsHold p h ∧ ¬ (catalogue 5).holds h) ∧
  (∀ bus, ∃ p c, decide (2 ^ 64 ≤ c) = bus ∧ ¬ M.accepts p ∧ WellFormedText p ∧ (M.decl p).outside c = true ∧
    (32 * (c % 2 ^ 64)) ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧
    24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧ ForcedRowsButOutside M p ∧
    (∀ c', (M.decl p).outside c' = true → c' ≠ c → 32 * (c' % 2 ^ 64) ∈ rowsOfText p)) ∧
  -- A compromised device is no empty case: the bus side writes a cell an accepted program then takes back by a revoke.
  (∃ p h es u c c' cap cap' ev shp, M.accepts p ∧ M.rowsHold p h ∧ ReachesBy (M.step p h) (M.init p) es u ∧
    ev.kind = .write ∧ cap.loc = cap'.loc ∧ cap.gen = cap'.gen ∧ List.Sublist [.preempt (busSide c) c 0,
      .access (busSide c) cap ev none 0, .revoke c' cap' shp] (emitted CEv.emit es)) ∧
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ CryptoTrigger M p ∧
    23 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧
    24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧ ForcedRowsBut23 M p) ∧
  -- The blind-contract conjunct is not vacuous, refusal ground pinned (`osOfText ≠ 1`, all else forced).
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ SecretTrigger M p ∧
    osOfText p ≠ 1 ∧ 12 ∈ rowsOfText p ∧ 15 ∈ rowsOfText p ∧
    7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧
    24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧ ForcedRowsButOs M p) ∧
  -- Rows 24–27 of `GabbroGoal` are not vacuous, each pinned as the row-18 conjunct pins its row: a
  -- refused well-formed text carrying every other forced row (always and conditional, `ForcedRows`
  -- whole) but not the row in question; without its field the row's step breaks its leg (refuters).
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ 24 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧
    19 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
      29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧ ForcedRows M p) ∧
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ 25 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧
    19 ∈ rowsOfText p ∧ 24 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
      29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧ ForcedRows M p) ∧
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ 26 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧
    19 ∈ rowsOfText p ∧ 24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
      29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧ ForcedRows M p) ∧
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ 27 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧
    19 ∈ rowsOfText p ∧ 24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧
      29 ∈ rowsOfText p ∧ 31 ∈ rowsOfText p ∧ ForcedRows M p) ∧
  -- Each refuter below is bound to its pin text: refused, well formed, and without the row
  -- whose absence the pin above states, as in the pins themselves.
  (∃ p h es u, ¬ M.accepts p ∧ WellFormedText p ∧ 24 ∉ rowsOfText p ∧ h.noUndeclaredAccess = false ∧
    ReachesBy (M.step p h) (M.init p) es u ∧ ¬ MemorySafe (M.start p) (emitted CEv.emit es)) ∧
  (∃ p h x, ¬ M.accepts p ∧ WellFormedText p ∧ 24 ∉ rowsOfText p ∧ h.noUndeclaredAccess = false ∧
    M.execsB p h x ∧ ¬ Typed x) ∧
  (∃ p os hw tr, ¬ M.accepts p ∧ WellFormedText p ∧ 24 ∉ rowsOfText p ∧ hw.noUndeclaredAccess = false ∧
    S.Runs (M.simage p) os hw tr ∧ ¬ S.MemSafe tr (M.simage p)) ∧
  (∃ p h es u, ¬ M.accepts p ∧ WellFormedText p ∧ 25 ∉ rowsOfText p ∧ h.residentPrivate = false ∧
    ReachesBy (M.step p h) (M.init p) es u ∧ ¬ MemorySafe (M.start p) (emitted CEv.emit es)) ∧
  (∃ p h x, ¬ M.accepts p ∧ WellFormedText p ∧ 25 ∉ rowsOfText p ∧ h.residentPrivate = false ∧
    M.execsB p h x ∧ ¬ Typed x) ∧
  (∃ p os hw tr, ¬ M.accepts p ∧ WellFormedText p ∧ 25 ∉ rowsOfText p ∧ hw.residentPrivate = false ∧
    S.Runs (M.simage p) os hw tr ∧ ¬ S.MemSafe tr (M.simage p)) ∧
  (∃ p h es u, ¬ M.accepts p ∧ WellFormedText p ∧ 26 ∉ rowsOfText p ∧ h.noPhysicalObservation = false ∧
    ReachesBy (M.step p h) (M.init p) es u ∧ ¬ MemorySafe (M.start p) (emitted CEv.emit es)) ∧
  (∃ p h x, ¬ M.accepts p ∧ WellFormedText p ∧ 26 ∉ rowsOfText p ∧ h.noPhysicalObservation = false ∧
    M.execsB p h x ∧ ¬ Typed x) ∧
  (∃ p os hw tr, ¬ M.accepts p ∧ WellFormedText p ∧ 26 ∉ rowsOfText p ∧ hw.noPhysicalObservation = false ∧
    S.Runs (M.simage p) os hw tr ∧ ¬ S.MemSafe tr (M.simage p)) ∧
  (∃ p os hw tr k rip nxt t, ¬ M.accepts p ∧ WellFormedText p ∧ 26 ∉ rowsOfText p ∧ hw.noPhysicalObservation = false ∧
    S.Runs (M.simage p) os hw tr ∧ S.SObs.physCF k rip nxt t ∈ S.observe (M.simage p) hw 0 tr) ∧
  (∃ p h es u, ¬ M.accepts p ∧ WellFormedText p ∧ 27 ∉ rowsOfText p ∧ h.noRestore = false ∧
    ReachesBy (M.step p h) (M.init p) es u ∧ ¬ CryptoHygienic (M.start p) (emitted CEv.emit es)) ∧
  (∃ p h x, ¬ M.accepts p ∧ WellFormedText p ∧ 27 ∉ rowsOfText p ∧ h.noRestore = false ∧
    M.execsB p h x ∧ ¬ CryptoHygiene x) ∧
  (∃ p os hw tr, ¬ M.accepts p ∧ WellFormedText p ∧ 27 ∉ rowsOfText p ∧ hw.noRestore = false ∧
    S.Runs (M.simage p) os hw tr ∧ ¬ S.CryptoHygiene tr (M.simage p)) ∧
  M.NonVacuousRest

end Gabbro.Core.Goal
