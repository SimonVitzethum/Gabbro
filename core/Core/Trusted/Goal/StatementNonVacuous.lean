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

/-- The conditional rows `GabbroGoal` forces beyond the always rows: the implications of the row-18 pin
    below, verbatim — whole in the row-24–27 pins, inline (minus the pin's own row) in the older pins. -/
def ForcedRows (M : CodeModel) (p : String) : Prop :=
  ((∃ ch q side ts, (M.decl p).session ch = some (q, side, ts)) → 20 ∈ rowsOfText p) ∧
  ((M.decl p).faults = none → 3 ∈ rowsOfText p) ∧ ((∃ q, (M.decl p).random q ≠ []) →
    17 ∈ rowsOfText p) ∧ ((∃ q a b k, (M.decl p).guess q = some (a, b, k)) → 17 ∈ rowsOfText p) ∧
  (((∃ pc r k d pu, (M.code p).instr pc = some (.mac r k d pu)) ∨
        (∃ pc k n pu al, (M.code p).instr pc = some (.crypto k n pu al)) ∨
        (∃ pc k d, (M.code p).instr pc = some (.wrap k d)) ∨
        (∃ pc k sz lb pu ly ex, (M.code p).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
        ∃ pc k st sz lb pu ly ex, (M.code p).instr pc =
          some (.allocS k st sz lb 1 pu ly ex)) →
    5 ∈ rowsOfText p ∧ 10 ∈ rowsOfText p ∧ 12 ∈ rowsOfText p ∧ 15 ∈ rowsOfText p ∧ 23 ∈ rowsOfText p) ∧
  (((∃ q, labelOfText p q ≠ 0) ∨ (∃ c, (M.decl p).clearance c ≠ 0) ∨
        (∃ c, (M.decl p).device c = true ∧ (M.decl p).level (domainsOfText p c) ≠ 0) ∨
        (∃ q, (M.decl p).random q ≠ []) ∨ (∃ q a b, (M.decl p).privacy q = some (a, b)) ∨
        (∃ q a b k, (M.decl p).guess q = some (a, b, k)) ∨
        (∃ pc k sz lb kd pu ly ex, (M.code p).instr pc = some (.alloc k sz lb kd pu ly ex) ∧ lb ≠ 0) ∨
        (∃ pc k st sz lb kd pu ly ex, (M.code p).instr pc = some (.allocS k st sz lb kd pu ly ex) ∧ lb ≠ 0) ∨
        (∃ pc k st pg lb pu, (M.code p).instr pc = some (.allocP k st pg lb pu) ∧ lb ≠ 0) ∨
        (∃ pc q pl lb ch rel au, (M.code p).instr pc = some (.send q pl lb ch rel au) ∧ lb ≠ 0) ∨
        ∃ pc r a b, (M.code p).instr pc = some (.ctEq r a b)) →
    5 ∈ rowsOfText p ∧ 12 ∈ rowsOfText p ∧ 15 ∈ rowsOfText p) ∧
  (∀ c, (M.decl p).outside c = true → 32 * c ∈ rowsOfText p) ∧
  ((devicesOfText p ≠ [] ∨ (∃ c, (M.decl p).outside c = true)) →
    13 ∈ rowsOfText p ∧ 21 ∈ rowsOfText p ∧ 22 ∈ rowsOfText p)

/-- Not degenerate. Accepted programs exist; selected rows can hold; conditional premise bundles hold accepted
    at full strength. Every S/A/B event, step and transient kind occurs in an accepted run, except the kinds
    rows 24–27 forbid (accepted texts always select those rows; their refuters are below). Each breakable leg
    is broken by a refused well-formed text (except where noted); ideal/probabilistic premises are satisfiable
    non-trivially, and each bound kind is broken by a refused program declaring only it. -/

def CodeModel.NonVacuous (M : CodeModel) : Prop :=
  M.NonVacuousHead ∧
  -- The visible-row conjuncts of `GabbroGoal` are not vacuous, and each pins the ground of refusal: the
  -- refused text is well formed and carries every other row `GabbroGoal` forces for it.
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ 7 ∉ rowsOfText p ∧ 18 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧
    24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    ((∃ ch q side ts, (M.decl p).session ch = some (q, side, ts)) → 20 ∈ rowsOfText p) ∧
    ((M.decl p).faults = none → 3 ∈ rowsOfText p) ∧ ((∃ q, (M.decl p).random q ≠ []) →
      17 ∈ rowsOfText p) ∧ ((∃ q a b k, (M.decl p).guess q = some (a, b, k)) → 17 ∈ rowsOfText p) ∧
    (((∃ pc r k d pu, (M.code p).instr pc = some (.mac r k d pu)) ∨
          (∃ pc k n pu al, (M.code p).instr pc = some (.crypto k n pu al)) ∨
          (∃ pc k d, (M.code p).instr pc = some (.wrap k d)) ∨
          (∃ pc k sz lb pu ly ex, (M.code p).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
          ∃ pc k st sz lb pu ly ex, (M.code p).instr pc =
            some (.allocS k st sz lb 1 pu ly ex)) →
      5 ∈ rowsOfText p ∧ 10 ∈ rowsOfText p ∧ 12 ∈ rowsOfText p ∧ 15 ∈ rowsOfText p ∧ 23 ∈ rowsOfText p) ∧
    (((∃ q, labelOfText p q ≠ 0) ∨ (∃ c, (M.decl p).clearance c ≠ 0) ∨
          (∃ c, (M.decl p).device c = true ∧ (M.decl p).level (domainsOfText p c) ≠ 0) ∨
          (∃ q, (M.decl p).random q ≠ []) ∨ (∃ q a b, (M.decl p).privacy q = some (a, b)) ∨
          (∃ q a b k, (M.decl p).guess q = some (a, b, k)) ∨
          (∃ pc k sz lb kd pu ly ex, (M.code p).instr pc = some (.alloc k sz lb kd pu ly ex) ∧ lb ≠ 0) ∨
          (∃ pc k st sz lb kd pu ly ex, (M.code p).instr pc = some (.allocS k st sz lb kd pu ly ex) ∧ lb ≠ 0) ∨
          (∃ pc k st pg lb pu, (M.code p).instr pc = some (.allocP k st pg lb pu) ∧ lb ≠ 0) ∨
          (∃ pc q pl lb ch rel au, (M.code p).instr pc = some (.send q pl lb ch rel au) ∧ lb ≠ 0) ∨
          ∃ pc r a b, (M.code p).instr pc = some (.ctEq r a b)) →
      5 ∈ rowsOfText p ∧ 12 ∈ rowsOfText p ∧ 15 ∈ rowsOfText p) ∧
    (∀ c, (M.decl p).outside c = true → 32 * c ∈ rowsOfText p) ∧
    ((devicesOfText p ≠ [] ∨ (∃ c, (M.decl p).outside c = true)) →
      13 ∈ rowsOfText p ∧ 21 ∈ rowsOfText p ∧ 22 ∈ rowsOfText p)) ∧
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ (∃ q, (M.decl p).random q ≠ []) ∧
    17 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧
    24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    ((∃ ch q side ts, (M.decl p).session ch = some (q, side, ts)) → 20 ∈ rowsOfText p) ∧
    ((M.decl p).faults = none → 3 ∈ rowsOfText p) ∧
    (((∃ pc r k d pu, (M.code p).instr pc = some (.mac r k d pu)) ∨
          (∃ pc k n pu al, (M.code p).instr pc = some (.crypto k n pu al)) ∨
          (∃ pc k d, (M.code p).instr pc = some (.wrap k d)) ∨
          (∃ pc k sz lb pu ly ex, (M.code p).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
          ∃ pc k st sz lb pu ly ex, (M.code p).instr pc =
            some (.allocS k st sz lb 1 pu ly ex)) →
      5 ∈ rowsOfText p ∧ 10 ∈ rowsOfText p ∧ 12 ∈ rowsOfText p ∧ 15 ∈ rowsOfText p ∧ 23 ∈ rowsOfText p) ∧
    (((∃ q, labelOfText p q ≠ 0) ∨ (∃ c, (M.decl p).clearance c ≠ 0) ∨
          (∃ c, (M.decl p).device c = true ∧ (M.decl p).level (domainsOfText p c) ≠ 0) ∨
          (∃ q, (M.decl p).random q ≠ []) ∨ (∃ q a b, (M.decl p).privacy q = some (a, b)) ∨
          (∃ q a b k, (M.decl p).guess q = some (a, b, k)) ∨
          (∃ pc k sz lb kd pu ly ex, (M.code p).instr pc = some (.alloc k sz lb kd pu ly ex) ∧ lb ≠ 0) ∨
          (∃ pc k st sz lb kd pu ly ex, (M.code p).instr pc = some (.allocS k st sz lb kd pu ly ex) ∧ lb ≠ 0) ∨
          (∃ pc k st pg lb pu, (M.code p).instr pc = some (.allocP k st pg lb pu) ∧ lb ≠ 0) ∨
          (∃ pc q pl lb ch rel au, (M.code p).instr pc = some (.send q pl lb ch rel au) ∧ lb ≠ 0) ∨
          ∃ pc r a b, (M.code p).instr pc = some (.ctEq r a b)) →
      5 ∈ rowsOfText p ∧ 12 ∈ rowsOfText p ∧ 15 ∈ rowsOfText p) ∧
    (∀ c, (M.decl p).outside c = true → 32 * c ∈ rowsOfText p) ∧
    ((devicesOfText p ≠ [] ∨ (∃ c, (M.decl p).outside c = true)) →
      13 ∈ rowsOfText p ∧ 21 ∈ rowsOfText p ∧ 22 ∈ rowsOfText p)) ∧
  (∃ p h, h.freshRandom = false ∧ (∃ q, (M.decl p).random q ≠ []) ∧
    ¬ ProbGuaranteesB (M.execsB p h) (M.decl p) h.outsideTouches h.wall h.isolated h.freshRandom 0 (M.initDom p)) ∧
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ 19 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧
    24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    ((∃ ch q side ts, (M.decl p).session ch = some (q, side, ts)) → 20 ∈ rowsOfText p) ∧
    ((M.decl p).faults = none → 3 ∈ rowsOfText p) ∧ ((∃ q, (M.decl p).random q ≠ []) →
      17 ∈ rowsOfText p) ∧ ((∃ q a b k, (M.decl p).guess q = some (a, b, k)) → 17 ∈ rowsOfText p) ∧
    (((∃ pc r k d pu, (M.code p).instr pc = some (.mac r k d pu)) ∨
          (∃ pc k n pu al, (M.code p).instr pc = some (.crypto k n pu al)) ∨
          (∃ pc k d, (M.code p).instr pc = some (.wrap k d)) ∨
          (∃ pc k sz lb pu ly ex, (M.code p).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
          ∃ pc k st sz lb pu ly ex, (M.code p).instr pc =
            some (.allocS k st sz lb 1 pu ly ex)) →
      5 ∈ rowsOfText p ∧ 10 ∈ rowsOfText p ∧ 12 ∈ rowsOfText p ∧ 15 ∈ rowsOfText p ∧ 23 ∈ rowsOfText p) ∧
    (((∃ q, labelOfText p q ≠ 0) ∨ (∃ c, (M.decl p).clearance c ≠ 0) ∨
          (∃ c, (M.decl p).device c = true ∧ (M.decl p).level (domainsOfText p c) ≠ 0) ∨
          (∃ q, (M.decl p).random q ≠ []) ∨ (∃ q a b, (M.decl p).privacy q = some (a, b)) ∨
          (∃ q a b k, (M.decl p).guess q = some (a, b, k)) ∨
          (∃ pc k sz lb kd pu ly ex, (M.code p).instr pc = some (.alloc k sz lb kd pu ly ex) ∧ lb ≠ 0) ∨
          (∃ pc k st sz lb kd pu ly ex, (M.code p).instr pc = some (.allocS k st sz lb kd pu ly ex) ∧ lb ≠ 0) ∨
          (∃ pc k st pg lb pu, (M.code p).instr pc = some (.allocP k st pg lb pu) ∧ lb ≠ 0) ∨
          (∃ pc q pl lb ch rel au, (M.code p).instr pc = some (.send q pl lb ch rel au) ∧ lb ≠ 0) ∨
          ∃ pc r a b, (M.code p).instr pc = some (.ctEq r a b)) →
      5 ∈ rowsOfText p ∧ 12 ∈ rowsOfText p ∧ 15 ∈ rowsOfText p) ∧
    (∀ c, (M.decl p).outside c = true → 32 * c ∈ rowsOfText p) ∧
    ((devicesOfText p ≠ [] ∨ (∃ c, (M.decl p).outside c = true)) →
      13 ∈ rowsOfText p ∧ 21 ∈ rowsOfText p ∧ 22 ∈ rowsOfText p)) ∧
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ (∃ ch q side ts, (M.decl p).session ch = some (q, side, ts)) ∧
    20 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧
    24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    ((M.decl p).faults = none → 3 ∈ rowsOfText p) ∧ ((∃ q, (M.decl p).random q ≠ []) →
      17 ∈ rowsOfText p) ∧ ((∃ q a b k, (M.decl p).guess q = some (a, b, k)) → 17 ∈ rowsOfText p) ∧
    (((∃ pc r k d pu, (M.code p).instr pc = some (.mac r k d pu)) ∨
          (∃ pc k n pu al, (M.code p).instr pc = some (.crypto k n pu al)) ∨
          (∃ pc k d, (M.code p).instr pc = some (.wrap k d)) ∨
          (∃ pc k sz lb pu ly ex, (M.code p).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
          ∃ pc k st sz lb pu ly ex, (M.code p).instr pc =
            some (.allocS k st sz lb 1 pu ly ex)) →
      5 ∈ rowsOfText p ∧ 10 ∈ rowsOfText p ∧ 12 ∈ rowsOfText p ∧ 15 ∈ rowsOfText p ∧ 23 ∈ rowsOfText p) ∧
    (((∃ q, labelOfText p q ≠ 0) ∨ (∃ c, (M.decl p).clearance c ≠ 0) ∨
          (∃ c, (M.decl p).device c = true ∧ (M.decl p).level (domainsOfText p c) ≠ 0) ∨
          (∃ q, (M.decl p).random q ≠ []) ∨ (∃ q a b, (M.decl p).privacy q = some (a, b)) ∨
          (∃ q a b k, (M.decl p).guess q = some (a, b, k)) ∨
          (∃ pc k sz lb kd pu ly ex, (M.code p).instr pc = some (.alloc k sz lb kd pu ly ex) ∧ lb ≠ 0) ∨
          (∃ pc k st sz lb kd pu ly ex, (M.code p).instr pc = some (.allocS k st sz lb kd pu ly ex) ∧ lb ≠ 0) ∨
          (∃ pc k st pg lb pu, (M.code p).instr pc = some (.allocP k st pg lb pu) ∧ lb ≠ 0) ∨
          (∃ pc q pl lb ch rel au, (M.code p).instr pc = some (.send q pl lb ch rel au) ∧ lb ≠ 0) ∨
          ∃ pc r a b, (M.code p).instr pc = some (.ctEq r a b)) →
      5 ∈ rowsOfText p ∧ 12 ∈ rowsOfText p ∧ 15 ∈ rowsOfText p) ∧
    (∀ c, (M.decl p).outside c = true → 32 * c ∈ rowsOfText p) ∧
    ((devicesOfText p ≠ [] ∨ (∃ c, (M.decl p).outside c = true)) →
      13 ∈ rowsOfText p ∧ 21 ∈ rowsOfText p ∧ 22 ∈ rowsOfText p)) ∧
  -- Row 18: refused with every other forced row present (above); satisfiable with `PlatformOk`.
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ 18 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧
    24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    ((∃ ch q side ts, (M.decl p).session ch = some (q, side, ts)) → 20 ∈ rowsOfText p) ∧
    ((M.decl p).faults = none → 3 ∈ rowsOfText p) ∧ ((∃ q, (M.decl p).random q ≠ []) →
      17 ∈ rowsOfText p) ∧ ((∃ q a b k, (M.decl p).guess q = some (a, b, k)) → 17 ∈ rowsOfText p) ∧
    (((∃ pc r k d pu, (M.code p).instr pc = some (.mac r k d pu)) ∨
          (∃ pc k n pu al, (M.code p).instr pc = some (.crypto k n pu al)) ∨
          (∃ pc k d, (M.code p).instr pc = some (.wrap k d)) ∨
          (∃ pc k sz lb pu ly ex, (M.code p).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
          ∃ pc k st sz lb pu ly ex, (M.code p).instr pc =
            some (.allocS k st sz lb 1 pu ly ex)) →
      5 ∈ rowsOfText p ∧ 10 ∈ rowsOfText p ∧ 12 ∈ rowsOfText p ∧ 15 ∈ rowsOfText p ∧ 23 ∈ rowsOfText p) ∧
    (((∃ q, labelOfText p q ≠ 0) ∨ (∃ c, (M.decl p).clearance c ≠ 0) ∨
          (∃ c, (M.decl p).device c = true ∧ (M.decl p).level (domainsOfText p c) ≠ 0) ∨
          (∃ q, (M.decl p).random q ≠ []) ∨ (∃ q a b, (M.decl p).privacy q = some (a, b)) ∨
          (∃ q a b k, (M.decl p).guess q = some (a, b, k)) ∨
          (∃ pc k sz lb kd pu ly ex, (M.code p).instr pc = some (.alloc k sz lb kd pu ly ex) ∧ lb ≠ 0) ∨
          (∃ pc k st sz lb kd pu ly ex, (M.code p).instr pc = some (.allocS k st sz lb kd pu ly ex) ∧ lb ≠ 0) ∨
          (∃ pc k st pg lb pu, (M.code p).instr pc = some (.allocP k st pg lb pu) ∧ lb ≠ 0) ∨
          (∃ pc q pl lb ch rel au, (M.code p).instr pc = some (.send q pl lb ch rel au) ∧ lb ≠ 0) ∨
          ∃ pc r a b, (M.code p).instr pc = some (.ctEq r a b)) →
      5 ∈ rowsOfText p ∧ 12 ∈ rowsOfText p ∧ 15 ∈ rowsOfText p) ∧
    (∀ c, (M.decl p).outside c = true → 32 * c ∈ rowsOfText p) ∧
    ((devicesOfText p ≠ [] ∨ (∃ c, (M.decl p).outside c = true)) →
      13 ∈ rowsOfText p ∧ 21 ∈ rowsOfText p ∧ 22 ∈ rowsOfText p)) ∧
  (∃ h : Hw, h.PlatformOk ∧ h.imageIntact = true) ∧
  -- The secret, confinement and crypto row conjuncts are not vacuous, each with the refusal ground pinned.
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧
    ((∃ q, labelOfText p q ≠ 0) ∨ (∃ c, (M.decl p).clearance c ≠ 0) ∨
          (∃ c, (M.decl p).device c = true ∧ (M.decl p).level (domainsOfText p c) ≠ 0) ∨
          (∃ q, (M.decl p).random q ≠ []) ∨ (∃ q a b, (M.decl p).privacy q = some (a, b)) ∨
          (∃ q a b k, (M.decl p).guess q = some (a, b, k)) ∨
          (∃ pc k sz lb kd pu ly ex, (M.code p).instr pc = some (.alloc k sz lb kd pu ly ex) ∧ lb ≠ 0) ∨
          (∃ pc k st sz lb kd pu ly ex, (M.code p).instr pc = some (.allocS k st sz lb kd pu ly ex) ∧ lb ≠ 0) ∨
          (∃ pc k st pg lb pu, (M.code p).instr pc = some (.allocP k st pg lb pu) ∧ lb ≠ 0) ∨
          (∃ pc q pl lb ch rel au, (M.code p).instr pc = some (.send q pl lb ch rel au) ∧ lb ≠ 0) ∨
          ∃ pc r a b, (M.code p).instr pc = some (.ctEq r a b)) ∧
    12 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧
    24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    ((∃ ch q side ts, (M.decl p).session ch = some (q, side, ts)) → 20 ∈ rowsOfText p) ∧
    ((M.decl p).faults = none → 3 ∈ rowsOfText p) ∧ ((∃ q, (M.decl p).random q ≠ []) →
      17 ∈ rowsOfText p) ∧ ((∃ q a b k, (M.decl p).guess q = some (a, b, k)) → 17 ∈ rowsOfText p) ∧
    (((∃ pc r k d pu, (M.code p).instr pc = some (.mac r k d pu)) ∨
          (∃ pc k n pu al, (M.code p).instr pc = some (.crypto k n pu al)) ∨
          (∃ pc k d, (M.code p).instr pc = some (.wrap k d)) ∨
          (∃ pc k sz lb pu ly ex, (M.code p).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
          ∃ pc k st sz lb pu ly ex, (M.code p).instr pc =
            some (.allocS k st sz lb 1 pu ly ex)) →
      5 ∈ rowsOfText p ∧ 10 ∈ rowsOfText p ∧ 15 ∈ rowsOfText p ∧ 23 ∈ rowsOfText p) ∧
    (((∃ q, labelOfText p q ≠ 0) ∨ (∃ c, (M.decl p).clearance c ≠ 0) ∨
          (∃ c, (M.decl p).device c = true ∧ (M.decl p).level (domainsOfText p c) ≠ 0) ∨
          (∃ q, (M.decl p).random q ≠ []) ∨ (∃ q a b, (M.decl p).privacy q = some (a, b)) ∨
          (∃ q a b k, (M.decl p).guess q = some (a, b, k)) ∨
          (∃ pc k sz lb kd pu ly ex, (M.code p).instr pc = some (.alloc k sz lb kd pu ly ex) ∧ lb ≠ 0) ∨
          (∃ pc k st sz lb kd pu ly ex, (M.code p).instr pc = some (.allocS k st sz lb kd pu ly ex) ∧ lb ≠ 0) ∨
          (∃ pc k st pg lb pu, (M.code p).instr pc = some (.allocP k st pg lb pu) ∧ lb ≠ 0) ∨
          (∃ pc q pl lb ch rel au, (M.code p).instr pc = some (.send q pl lb ch rel au) ∧ lb ≠ 0) ∨
          ∃ pc r a b, (M.code p).instr pc = some (.ctEq r a b)) → 5 ∈ rowsOfText p ∧ 15 ∈ rowsOfText p) ∧
    (∀ c, (M.decl p).outside c = true → 32 * c ∈ rowsOfText p) ∧
    ((devicesOfText p ≠ [] ∨ (∃ c, (M.decl p).outside c = true)) →
      13 ∈ rowsOfText p ∧ 21 ∈ rowsOfText p ∧ 22 ∈ rowsOfText p)) ∧
  (∃ p c, ¬ M.accepts p ∧ WellFormedText p ∧ (M.decl p).outside c = true ∧
    (32 * c) ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧
    24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    ((∃ ch q side ts, (M.decl p).session ch = some (q, side, ts)) → 20 ∈ rowsOfText p) ∧
    ((M.decl p).faults = none → 3 ∈ rowsOfText p) ∧ ((∃ q, (M.decl p).random q ≠ []) →
      17 ∈ rowsOfText p) ∧ ((∃ q a b k, (M.decl p).guess q = some (a, b, k)) → 17 ∈ rowsOfText p) ∧
    (((∃ pc r k d pu, (M.code p).instr pc = some (.mac r k d pu)) ∨
          (∃ pc k n pu al, (M.code p).instr pc = some (.crypto k n pu al)) ∨
          (∃ pc k d, (M.code p).instr pc = some (.wrap k d)) ∨
          (∃ pc k sz lb pu ly ex, (M.code p).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
          ∃ pc k st sz lb pu ly ex, (M.code p).instr pc =
            some (.allocS k st sz lb 1 pu ly ex)) →
      5 ∈ rowsOfText p ∧ 10 ∈ rowsOfText p ∧ 12 ∈ rowsOfText p ∧ 15 ∈ rowsOfText p ∧ 23 ∈ rowsOfText p) ∧
    (((∃ q, labelOfText p q ≠ 0) ∨ (∃ c, (M.decl p).clearance c ≠ 0) ∨
          (∃ c, (M.decl p).device c = true ∧ (M.decl p).level (domainsOfText p c) ≠ 0) ∨
          (∃ q, (M.decl p).random q ≠ []) ∨ (∃ q a b, (M.decl p).privacy q = some (a, b)) ∨
          (∃ q a b k, (M.decl p).guess q = some (a, b, k)) ∨
          (∃ pc k sz lb kd pu ly ex, (M.code p).instr pc = some (.alloc k sz lb kd pu ly ex) ∧ lb ≠ 0) ∨
          (∃ pc k st sz lb kd pu ly ex, (M.code p).instr pc = some (.allocS k st sz lb kd pu ly ex) ∧ lb ≠ 0) ∨
          (∃ pc k st pg lb pu, (M.code p).instr pc = some (.allocP k st pg lb pu) ∧ lb ≠ 0) ∨
          (∃ pc q pl lb ch rel au, (M.code p).instr pc = some (.send q pl lb ch rel au) ∧ lb ≠ 0) ∨
          ∃ pc r a b, (M.code p).instr pc = some (.ctEq r a b)) →
      5 ∈ rowsOfText p ∧ 12 ∈ rowsOfText p ∧ 15 ∈ rowsOfText p) ∧
    ((devicesOfText p ≠ [] ∨ (∃ c, (M.decl p).outside c = true)) →
      13 ∈ rowsOfText p ∧ 21 ∈ rowsOfText p ∧ 22 ∈ rowsOfText p) ∧
    (∀ c', (M.decl p).outside c' = true → c' ≠ c → 32 * c' ∈ rowsOfText p)) ∧
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧
    ((∃ pc r k d pu, (M.code p).instr pc = some (.mac r k d pu)) ∨
          (∃ pc k n pu al, (M.code p).instr pc = some (.crypto k n pu al)) ∨
          (∃ pc k d, (M.code p).instr pc = some (.wrap k d)) ∨
          (∃ pc k sz lb pu ly ex, (M.code p).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
          ∃ pc k st sz lb pu ly ex, (M.code p).instr pc =
            some (.allocS k st sz lb 1 pu ly ex)) ∧
    23 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧
    24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    ((∃ ch q side ts, (M.decl p).session ch = some (q, side, ts)) → 20 ∈ rowsOfText p) ∧
    ((M.decl p).faults = none → 3 ∈ rowsOfText p) ∧ ((∃ q, (M.decl p).random q ≠ []) →
      17 ∈ rowsOfText p) ∧ ((∃ q a b k, (M.decl p).guess q = some (a, b, k)) → 17 ∈ rowsOfText p) ∧
    (((∃ pc r k d pu, (M.code p).instr pc = some (.mac r k d pu)) ∨
          (∃ pc k n pu al, (M.code p).instr pc = some (.crypto k n pu al)) ∨
          (∃ pc k d, (M.code p).instr pc = some (.wrap k d)) ∨
          (∃ pc k sz lb pu ly ex, (M.code p).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
          ∃ pc k st sz lb pu ly ex, (M.code p).instr pc =
            some (.allocS k st sz lb 1 pu ly ex)) →
      5 ∈ rowsOfText p ∧ 10 ∈ rowsOfText p ∧ 12 ∈ rowsOfText p ∧ 15 ∈ rowsOfText p) ∧
    (((∃ q, labelOfText p q ≠ 0) ∨ (∃ c, (M.decl p).clearance c ≠ 0) ∨
          (∃ c, (M.decl p).device c = true ∧ (M.decl p).level (domainsOfText p c) ≠ 0) ∨
          (∃ q, (M.decl p).random q ≠ []) ∨ (∃ q a b, (M.decl p).privacy q = some (a, b)) ∨
          (∃ q a b k, (M.decl p).guess q = some (a, b, k)) ∨
          (∃ pc k sz lb kd pu ly ex, (M.code p).instr pc = some (.alloc k sz lb kd pu ly ex) ∧ lb ≠ 0) ∨
          (∃ pc k st sz lb kd pu ly ex, (M.code p).instr pc = some (.allocS k st sz lb kd pu ly ex) ∧ lb ≠ 0) ∨
          (∃ pc k st pg lb pu, (M.code p).instr pc = some (.allocP k st pg lb pu) ∧ lb ≠ 0) ∨
          (∃ pc q pl lb ch rel au, (M.code p).instr pc = some (.send q pl lb ch rel au) ∧ lb ≠ 0) ∨
          ∃ pc r a b, (M.code p).instr pc = some (.ctEq r a b)) →
      5 ∈ rowsOfText p ∧ 12 ∈ rowsOfText p ∧ 15 ∈ rowsOfText p) ∧
    (∀ c, (M.decl p).outside c = true → 32 * c ∈ rowsOfText p) ∧
    ((devicesOfText p ≠ [] ∨ (∃ c, (M.decl p).outside c = true)) →
      13 ∈ rowsOfText p ∧ 21 ∈ rowsOfText p ∧ 22 ∈ rowsOfText p)) ∧
  -- The blind-contract conjunct is not vacuous, refusal ground pinned (`osOfText ≠ 1`, all else forced).
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧
    ((∃ q, labelOfText p q ≠ 0) ∨ (∃ c, (M.decl p).clearance c ≠ 0) ∨
          (∃ c, (M.decl p).device c = true ∧ (M.decl p).level (domainsOfText p c) ≠ 0) ∨
          (∃ q, (M.decl p).random q ≠ []) ∨ (∃ q a b, (M.decl p).privacy q = some (a, b)) ∨
          (∃ q a b k, (M.decl p).guess q = some (a, b, k)) ∨
          (∃ pc k sz lb kd pu ly ex, (M.code p).instr pc = some (.alloc k sz lb kd pu ly ex) ∧ lb ≠ 0) ∨
          (∃ pc k st sz lb kd pu ly ex, (M.code p).instr pc = some (.allocS k st sz lb kd pu ly ex) ∧
            lb ≠ 0) ∨
          (∃ pc k st pg lb pu, (M.code p).instr pc = some (.allocP k st pg lb pu) ∧ lb ≠ 0) ∨
          (∃ pc q pl lb ch rel au, (M.code p).instr pc = some (.send q pl lb ch rel au) ∧ lb ≠ 0) ∨
          ∃ pc r a b, (M.code p).instr pc = some (.ctEq r a b)) ∧
    osOfText p ≠ 1 ∧ 5 ∈ rowsOfText p ∧ 12 ∈ rowsOfText p ∧ 15 ∈ rowsOfText p ∧
    7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧ 19 ∈ rowsOfText p ∧
    24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧
    ((∃ ch q side ts, (M.decl p).session ch = some (q, side, ts)) → 20 ∈ rowsOfText p) ∧
    ((M.decl p).faults = none → 3 ∈ rowsOfText p) ∧ ((∃ q, (M.decl p).random q ≠ []) →
      17 ∈ rowsOfText p) ∧ ((∃ q a b k, (M.decl p).guess q = some (a, b, k)) → 17 ∈ rowsOfText p) ∧
    (((∃ pc r k d pu, (M.code p).instr pc = some (.mac r k d pu)) ∨
          (∃ pc k n pu al, (M.code p).instr pc = some (.crypto k n pu al)) ∨
          (∃ pc k d, (M.code p).instr pc = some (.wrap k d)) ∨
          (∃ pc k sz lb pu ly ex, (M.code p).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
          ∃ pc k st sz lb pu ly ex, (M.code p).instr pc =
            some (.allocS k st sz lb 1 pu ly ex)) →
      5 ∈ rowsOfText p ∧ 10 ∈ rowsOfText p ∧ 12 ∈ rowsOfText p ∧ 15 ∈ rowsOfText p ∧ 23 ∈ rowsOfText p) ∧
    (∀ c, (M.decl p).outside c = true → 32 * c ∈ rowsOfText p) ∧
    ((devicesOfText p ≠ [] ∨ (∃ c, (M.decl p).outside c = true)) →
      13 ∈ rowsOfText p ∧ 21 ∈ rowsOfText p ∧ 22 ∈ rowsOfText p)) ∧
  -- Rows 24–27 of `GabbroGoal` are not vacuous, each pinned as the row-18 conjunct pins its row: a
  -- refused well-formed text carrying every other forced row (always and conditional, `ForcedRows`
  -- whole) but not the row in question; without its field the row's step breaks its leg (refuters).
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ 24 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧
    19 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧ ForcedRows M p) ∧
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ 25 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧
    19 ∈ rowsOfText p ∧ 24 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧ ForcedRows M p) ∧
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ 26 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧
    19 ∈ rowsOfText p ∧ 24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 27 ∈ rowsOfText p ∧ ForcedRows M p) ∧
  (∃ p, ¬ M.accepts p ∧ WellFormedText p ∧ 27 ∉ rowsOfText p ∧ 7 ∈ rowsOfText p ∧ 18 ∈ rowsOfText p ∧
    19 ∈ rowsOfText p ∧ 24 ∈ rowsOfText p ∧ 25 ∈ rowsOfText p ∧ 26 ∈ rowsOfText p ∧ ForcedRows M p) ∧
  (∃ p h es u, h.noUndeclaredAccess = false ∧ ReachesBy (M.step p h) (M.init p) es u ∧
    ¬ MemorySafe (M.start p) (emitted CEv.emit es)) ∧
  (∃ p h x, h.noUndeclaredAccess = false ∧ M.execsB p h x ∧ ¬ Typed x) ∧
  (∃ p os hw tr, hw.noUndeclaredAccess = false ∧ S.Runs (M.simage p) os hw tr ∧
    ¬ S.MemSafe tr (M.simage p)) ∧
  (∃ p h es u, h.residentPrivate = false ∧ ReachesBy (M.step p h) (M.init p) es u ∧
    ¬ MemorySafe (M.start p) (emitted CEv.emit es)) ∧
  (∃ p h x, h.residentPrivate = false ∧ M.execsB p h x ∧ ¬ Typed x) ∧
  (∃ p os hw tr, hw.residentPrivate = false ∧ S.Runs (M.simage p) os hw tr ∧
    ¬ S.MemSafe tr (M.simage p)) ∧
  (∃ p h es u, h.noPhysicalObservation = false ∧ ReachesBy (M.step p h) (M.init p) es u ∧
    ¬ MemorySafe (M.start p) (emitted CEv.emit es)) ∧
  (∃ p h x, h.noPhysicalObservation = false ∧ M.execsB p h x ∧ ¬ Typed x) ∧
  (∃ p os hw tr, hw.noPhysicalObservation = false ∧ S.Runs (M.simage p) os hw tr ∧
    ¬ S.MemSafe tr (M.simage p)) ∧
  (∃ p h es u, h.noRestore = false ∧ ReachesBy (M.step p h) (M.init p) es u ∧
    ¬ CryptoHygienic (M.start p) (emitted CEv.emit es)) ∧
  (∃ p h x, h.noRestore = false ∧ M.execsB p h x ∧ ¬ CryptoHygiene x) ∧
  (∃ p os hw tr, hw.noRestore = false ∧ S.Runs (M.simage p) os hw tr ∧
    ¬ S.CryptoHygiene tr (M.simage p)) ∧
  M.NonVacuousRest

end Gabbro.Core.Goal
