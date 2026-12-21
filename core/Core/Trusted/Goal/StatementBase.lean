module

public import Core.Trusted.Goal.LegsS
public import Core.Trusted.Decl.Elaborate

/-
  The skeleton of the goal model: the choice-run vocabulary the probabilistic legs read (`choiceRuns`,
  `TakenWhole`, `ProbOnly`). `GabbroGoal` is in `Goal.Statement`, `CodeModel.NonVacuous` in
  `Goal.StatementNonVacuous`; the legs are in `Goal.Legs` and `Goal.LegsS`.
-/

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- A choice of a transient script that runs an instruction (a redirect runs none). -/
def choiceRuns : TChoice → Bool
  | .redirect _ => false
  | _ => true

/-- A transient run of `n` instructions took its whole script `sc`: every choice that runs an instruction ran
    one, and the script ends with such a choice, so no choice of it was squashed. -/
def TakenWhole (n : Nat) (sc : List TChoice) : Prop :=
  n = (sc.filter choiceRuns).length ∧ 0 < n ∧ sc.getLast?.any choiceRuns = true

/-- The declarations `d` declare probabilistic bounds of the kind `k` only: `0` bounds on ending, `1` ending
    almost surely, `2` bounds on the expected steps, `3` privacy bounds, `4` guessing bounds. -/
def ProbOnly (d : Decl) (k : Nat) : Prop :=
  (k ≠ 0 → d.ends = []) ∧ (k ≠ 1 → ∀ c, d.terminates c = false) ∧ (k ≠ 2 → ∀ c, d.expected c = none) ∧
    (k ≠ 3 → ∀ q, d.privacy q = none) ∧ (k ≠ 4 → ∀ q, d.guess q = none)

/-- The conditional rows `GabbroGoal` forces for a text beyond the always rows: the implications of
    the row-18 pin conjunct below, verbatim. The row-24–27 pins carry it whole; the older pins carry
    it inline, omitting the implications whose consequent is the pin's own missing row. -/
def ForcedRows (M : CodeModel) (p : String) : Prop :=
  ((∃ pc r, (M.code p).instr pc = some (.clock r)) → 28 ∈ rowsOfText p) ∧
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
    13 ∈ rowsOfText p ∧ 21 ∈ rowsOfText p ∧ 22 ∈ rowsOfText p ∧ 30 ∈ rowsOfText p)

/-- `ForcedRows` without its row-28 conjunct: the row-28 pin carries this, its text reading the
    clock without selecting the row (`28 ∉ rowsOfText p` in the pin). -/
def ForcedRowsBut28 (M : CodeModel) (p : String) : Prop :=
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
    13 ∈ rowsOfText p ∧ 21 ∈ rowsOfText p ∧ 22 ∈ rowsOfText p ∧ 30 ∈ rowsOfText p)

end Gabbro.Core.Goal
