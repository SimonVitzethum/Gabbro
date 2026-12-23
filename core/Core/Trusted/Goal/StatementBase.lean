module

public import Core.Trusted.Goal.LegsS
public import Core.Trusted.Decl.Elaborate

/-
  The skeleton of the goal model: the choice-run vocabulary the probabilistic legs read (`choiceRuns`,
  `TakenWhole`, `ProbOnly`). `GabbroGoal` is in `Goal.Statement`, `CodeModel.NonVacuous` in
  `Goal.StatementNonVacuous`; the legs are in `Goal.Legs` and `Goal.LegsS`. The conditional row
  bundles `GabbroGoal` forces are named components here (`Forced*`), so each row pin in
  `CodeModel.NonVacuous` states literally "everything the goal forces except this row":
  `ForcedRows` minus the pinned row's own component (or, for rows inside a component's
  consequent, the component with that conjunct dropped).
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

/-- A keyed operation or a kind-`1` allocation is present (the crypto trigger of `GabbroGoal`). -/
def CryptoTrigger (M : CodeModel) (p : String) : Prop :=
  (∃ pc r k d pu, (M.code p).instr pc = some (.mac r k d pu)) ∨
    (∃ pc k n pu al, (M.code p).instr pc = some (.crypto k n pu al)) ∨
    (∃ pc k d, (M.code p).instr pc = some (.wrap k d)) ∨
    (∃ pc k sz lb pu ly ex, (M.code p).instr pc = some (.alloc k sz lb 1 pu ly ex)) ∨
    ∃ pc k st sz lb pu ly ex, (M.code p).instr pc =
      some (.allocS k st sz lb 1 pu ly ex)

/-- The text holds a secret (the secret trigger of `GabbroGoal`, deliberately overapproximating). -/
def SecretTrigger (M : CodeModel) (p : String) : Prop :=
  (∃ q, labelOfText p q ≠ 0) ∨ (∃ c, (M.decl p).clearance c ≠ 0) ∨
    (∃ d, (M.decl p).level d ≠ 0) ∨ (∃ n, (M.decl p).channelLevel n ≠ 0) ∨
    (∃ q, (M.decl p).random q ≠ []) ∨ (∃ q a b, (M.decl p).privacy q = some (a, b)) ∨
    (∃ q a b k, (M.decl p).guess q = some (a, b, k)) ∨
    (∃ pc k sz lb kd pu ly ex, (M.code p).instr pc = some (.alloc k sz lb kd pu ly ex) ∧ lb ≠ 0) ∨
    (∃ pc k st sz lb kd pu ly ex, (M.code p).instr pc = some (.allocS k st sz lb kd pu ly ex) ∧
      lb ≠ 0) ∨
    (∃ pc k st pg lb pu, (M.code p).instr pc = some (.allocP k st pg lb pu) ∧ lb ≠ 0) ∨
    (∃ pc q pl lb ch rel au, (M.code p).instr pc = some (.send q pl lb ch rel au) ∧ lb ≠ 0) ∨
    ∃ pc r a b, (M.code p).instr pc = some (.ctEq r a b)

/-- Row 28 (`monotonicClock`) is forced by a clock read. -/
def ForcedClock28 (M : CodeModel) (p : String) : Prop :=
  ((∃ pc r, (M.code p).instr pc = some (.clock r)) → 28 ∈ rowsOfText p)

/-- A declared session forces row 20. -/
def ForcedSession20 (M : CodeModel) (p : String) : Prop :=
  ((∃ ch q side ts, (M.decl p).session ch = some (q, side, ts)) → 20 ∈ rowsOfText p)

/-- Without a fault envelope row 3 is forced. -/
def ForcedFault3 (M : CodeModel) (p : String) : Prop :=
  ((M.decl p).faults = none → 3 ∈ rowsOfText p)

/-- A random question forces row 17. -/
def ForcedRandom17 (M : CodeModel) (p : String) : Prop :=
  ((∃ q, (M.decl p).random q ≠ []) → 17 ∈ rowsOfText p)

/-- A guessing bound forces row 17. -/
def ForcedGuess17 (M : CodeModel) (p : String) : Prop :=
  ((∃ q a b k, (M.decl p).guess q = some (a, b, k)) → 17 ∈ rowsOfText p)

/-- The crypto trigger forces rows 5, 10, 12, 15, 23 and a stated frequency. -/
def ForcedCrypto (M : CodeModel) (p : String) : Prop :=
  (CryptoTrigger M p → 5 ∈ rowsOfText p ∧ 10 ∈ rowsOfText p ∧ 12 ∈ rowsOfText p ∧
    15 ∈ rowsOfText p ∧ 23 ∈ rowsOfText p ∧ FrequencyStated p)

/-- The crypto component without row 12: the row-12 pin's minus-form. -/
def ForcedCryptoNo12 (M : CodeModel) (p : String) : Prop :=
  (CryptoTrigger M p → 5 ∈ rowsOfText p ∧ 10 ∈ rowsOfText p ∧ 15 ∈ rowsOfText p ∧
    23 ∈ rowsOfText p ∧ FrequencyStated p)

/-- The crypto component without row 23: the row-23 pin's minus-form. -/
def ForcedCryptoNo23 (M : CodeModel) (p : String) : Prop :=
  (CryptoTrigger M p → 5 ∈ rowsOfText p ∧ 10 ∈ rowsOfText p ∧ 12 ∈ rowsOfText p ∧
    15 ∈ rowsOfText p ∧ FrequencyStated p)

/-- The secret trigger forces rows 5, 12, 15, the blind S contract `os 1` and a stated frequency. -/
def ForcedSecret (M : CodeModel) (p : String) : Prop :=
  (SecretTrigger M p → 5 ∈ rowsOfText p ∧ 12 ∈ rowsOfText p ∧ 15 ∈ rowsOfText p ∧
    osOfText p = 1 ∧ FrequencyStated p)

/-- The secret component without row 12: the row-12 pin's minus-form (the blind contract stays). -/
def ForcedSecretNo12 (M : CodeModel) (p : String) : Prop :=
  (SecretTrigger M p → 5 ∈ rowsOfText p ∧ 15 ∈ rowsOfText p ∧ osOfText p = 1 ∧ FrequencyStated p)

/-- The secret component without the blind contract: the blind pin's minus-form. -/
def ForcedSecretNoOs (M : CodeModel) (p : String) : Prop :=
  (SecretTrigger M p → 5 ∈ rowsOfText p ∧ 12 ∈ rowsOfText p ∧ 15 ∈ rowsOfText p ∧ FrequencyStated p)

/-- Every declared outside party and every declared device (by its bus side) is confined (row `32 * c`). -/
def ForcedOutside (M : CodeModel) (p : String) : Prop :=
  (∀ c, (M.decl p).outside c = true → 32 * (c % 2 ^ 64) ∈ rowsOfText p)

/-- A device or outside party forces rows 9, 13, 21, 22, 30. Row 9 (`multiCopyAtomic`) with every
    outside or device writer makes the B-to-A sequential-consistency coupling unconditional for
    accepted texts (no `NoOutsideWrites ∨ mca` disjunct). -/
def ForcedDevices (M : CodeModel) (p : String) : Prop :=
  ((devicesOfText p ≠ [] ∨ (∃ c, (M.decl p).outside c = true)) →
    9 ∈ rowsOfText p ∧ 13 ∈ rowsOfText p ∧ 21 ∈ rowsOfText p ∧ 22 ∈ rowsOfText p ∧ 30 ∈ rowsOfText p)

/-- A declared budget or hold limit forces a `bounded` row (`32 * m + 4` for some `m`): without
    the row the declared bound itself need not hold (every duration may exceed it), so a text
    declaring a budget or a hold limit selects the row that bounds durations. -/
def ForcedBounded4 (M : CodeModel) (p : String) : Prop :=
  (((∃ c n, (M.decl p).budget c = some n) ∨ (∃ l n, (M.decl p).holdLimit l = some n)) →
    ∃ m, 32 * m + 4 ∈ rowsOfText p)

/-- A durable region forces row 11 and excludes row 8. -/
def ForcedDurable (M : CodeModel) (p : String) : Prop :=
  (durableOfText p ≠ none → 8 ∉ M.rowsOf p ∧ 11 ∈ M.rowsOf p)

/-- `ForcedRows` without its row-28 conjunct: the row-28 pin carries this, its text reading the
    clock without selecting the row (`28 ∉ rowsOfText p` in the pin). -/
def ForcedRowsBut28 (M : CodeModel) (p : String) : Prop :=
  ForcedSession20 M p ∧ ForcedFault3 M p ∧ ForcedRandom17 M p ∧ ForcedGuess17 M p ∧
    ForcedCrypto M p ∧ ForcedSecret M p ∧ ForcedOutside M p ∧ ForcedDevices M p ∧
    ForcedBounded4 M p ∧ ForcedDurable M p

/-- `ForcedRowsBut28` with its row-28 conjunct: the conditional rows `GabbroGoal` forces for a
    text beyond the always rows, the row-28 implication whole. The row-24–27 pins carry it whole;
    the other pins carry it minus the pinned row's own component (`ForcedRowsBut*` below). -/
def ForcedRows (M : CodeModel) (p : String) : Prop :=
  ForcedClock28 M p ∧ ForcedRowsBut28 M p

/-- `ForcedRows` without the durable component: the row-11 pin's bundle (the pin states the durable region and that row
    8 is absent itself). -/
def ForcedRowsBut11 (M : CodeModel) (p : String) : Prop :=
  ForcedClock28 M p ∧ ForcedSession20 M p ∧ ForcedFault3 M p ∧ ForcedRandom17 M p ∧ ForcedGuess17 M p ∧
    ForcedCrypto M p ∧ ForcedSecret M p ∧ ForcedOutside M p ∧ ForcedDevices M p ∧ ForcedBounded4 M p

/-- `ForcedRows` without the two row-17 components: the row-17 pin's bundle. -/
def ForcedRowsBut17 (M : CodeModel) (p : String) : Prop :=
  ForcedClock28 M p ∧ ForcedSession20 M p ∧ ForcedFault3 M p ∧ ForcedCrypto M p ∧
    ForcedSecret M p ∧ ForcedOutside M p ∧ ForcedDevices M p ∧ ForcedBounded4 M p ∧ ForcedDurable M p

/-- `ForcedRows` without the session component: the row-20 pin's bundle. -/
def ForcedRowsBut20 (M : CodeModel) (p : String) : Prop :=
  ForcedClock28 M p ∧ ForcedFault3 M p ∧ ForcedRandom17 M p ∧ ForcedGuess17 M p ∧
    ForcedCrypto M p ∧ ForcedSecret M p ∧ ForcedOutside M p ∧ ForcedDevices M p ∧
    ForcedBounded4 M p ∧ ForcedDurable M p

/-- `ForcedRows` without the fault component: the row-3 pin's bundle (the pin states
    `(M.decl p).faults = none` itself). -/
def ForcedRowsBut3 (M : CodeModel) (p : String) : Prop :=
  ForcedClock28 M p ∧ ForcedSession20 M p ∧ ForcedRandom17 M p ∧ ForcedGuess17 M p ∧
    ForcedCrypto M p ∧ ForcedSecret M p ∧ ForcedOutside M p ∧ ForcedDevices M p ∧
    ForcedBounded4 M p ∧ ForcedDurable M p

/-- `ForcedRows` without the bounded component: the row-4 pin's bundle (the pin states the
    declared budget or hold limit itself). -/
def ForcedRowsBut4 (M : CodeModel) (p : String) : Prop :=
  ForcedClock28 M p ∧ ForcedSession20 M p ∧ ForcedFault3 M p ∧ ForcedRandom17 M p ∧
    ForcedGuess17 M p ∧ ForcedCrypto M p ∧ ForcedSecret M p ∧ ForcedOutside M p ∧
    ForcedDevices M p ∧ ForcedDurable M p

/-- `ForcedRows` with rows 12 dropped from both consequents that force it: the row-12 pin's bundle. -/
def ForcedRowsBut12 (M : CodeModel) (p : String) : Prop :=
  ForcedClock28 M p ∧ ForcedSession20 M p ∧ ForcedFault3 M p ∧ ForcedRandom17 M p ∧
    ForcedGuess17 M p ∧ ForcedCryptoNo12 M p ∧ ForcedSecretNo12 M p ∧ ForcedOutside M p ∧
    ForcedDevices M p ∧ ForcedBounded4 M p ∧ ForcedDurable M p

/-- `ForcedRows` with row 23 dropped from the crypto consequent: the row-23 pin's bundle. -/
def ForcedRowsBut23 (M : CodeModel) (p : String) : Prop :=
  ForcedClock28 M p ∧ ForcedSession20 M p ∧ ForcedFault3 M p ∧ ForcedRandom17 M p ∧
    ForcedGuess17 M p ∧ ForcedCryptoNo23 M p ∧ ForcedSecret M p ∧ ForcedOutside M p ∧
    ForcedDevices M p ∧ ForcedBounded4 M p ∧ ForcedDurable M p

/-- `ForcedRows` with the blind contract dropped from the secret consequent: the blind pin's
  bundle (the pin states `osOfText p ≠ 1` itself). -/
def ForcedRowsButOs (M : CodeModel) (p : String) : Prop :=
  ForcedClock28 M p ∧ ForcedSession20 M p ∧ ForcedFault3 M p ∧ ForcedRandom17 M p ∧
    ForcedGuess17 M p ∧ ForcedCrypto M p ∧ ForcedSecretNoOs M p ∧ ForcedOutside M p ∧
    ForcedDevices M p ∧ ForcedBounded4 M p ∧ ForcedDurable M p

/-- `ForcedRows` without the stated frequency: the row-37 pin's bundle (the pin states that the text selects neither
    the row nor the open channel). -/
def ForcedRowsBut37 (M : CodeModel) (p : String) : Prop :=
  ForcedClock28 M p ∧ ForcedSession20 M p ∧ ForcedFault3 M p ∧ ForcedRandom17 M p ∧ ForcedGuess17 M p ∧
    (CryptoTrigger M p → 5 ∈ rowsOfText p ∧ 10 ∈ rowsOfText p ∧ 12 ∈ rowsOfText p ∧ 15 ∈ rowsOfText p ∧
      23 ∈ rowsOfText p) ∧
    (SecretTrigger M p → 5 ∈ rowsOfText p ∧ 12 ∈ rowsOfText p ∧ 15 ∈ rowsOfText p ∧ osOfText p = 1) ∧
    ForcedOutside M p ∧ ForcedDevices M p ∧ ForcedBounded4 M p ∧ ForcedDurable M p

/-- `ForcedRows` without the outside-confinement component: the row-`32 * c` pin's bundle (the
    pin states the confinement of every other party itself). -/
def ForcedRowsButOutside (M : CodeModel) (p : String) : Prop :=
  ForcedClock28 M p ∧ ForcedSession20 M p ∧ ForcedFault3 M p ∧ ForcedRandom17 M p ∧
    ForcedGuess17 M p ∧ ForcedCrypto M p ∧ ForcedSecret M p ∧ ForcedDevices M p ∧
    ForcedBounded4 M p ∧ ForcedDurable M p

end Gabbro.Core.Goal
