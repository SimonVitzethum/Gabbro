module

public import Core.Ast.LowLevel.Exec.Timing.Syntax
public import Core.Beobachtung.Schranken
public import Core.Katalog.Rows.CoreScheduling

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.Timing

open Gabbro.Core.Beobachtung
open Gabbro.Core.Katalog
open Gabbro.Core.Katalog.Rows

/-- The per-core clock observation under the named `ClockRate` row. `clockOk` is
    false when the selected platform does not answer a clock read at all; every
    timing form then takes its explicit else channel instead of inventing a value.
    `core` keeps sibling cores distinct for the core-scheduling connection. -/
structure TimingState where
  cycle : Nat := 0
  clockOk : Bool := true
  core : Nat := 0
  deriving DecidableEq

/-- The vocabulary admitted inside a timed body. Ordinary steps, lower-bound waits
    and device accesses carry a declared cycle cost. Re-randomisation and the three
    blocking operations are in the vocabulary only so the checker can refuse them
    by decision; they never contribute an unbounded cost. -/
inductive TimedOp where
  | plain (cost : Nat)
  | wait (duration : Nat)
  | device (latency : Nat)
  | rerandomize
  | lockWait
  | waitInterrupt
  | allocate
  deriving DecidableEq

def TimedOp.cost : TimedOp → Nat
  | .plain cost => cost
  | .wait duration => duration
  | .device latency => latency
  | .rerandomize | .lockWait | .waitInterrupt | .allocate => 0

def TimedOp.blocking : TimedOp → Bool
  | .plain _ | .wait _ | .device _ => false
  | .rerandomize | .lockWait | .waitInterrupt | .allocate => true

/-- The declared cycle cost of a body, summed from the per-operation rows. -/
def timedCost : List TimedOp → Nat
  | [] => 0
  | op :: rest => op.cost + timedCost rest

/-- Whether a body contains an operation that must never appear inside `timed`. -/
def timedBlocked : List TimedOp → Bool
  | [] => false
  | op :: rest => op.blocking || timedBlocked rest

/-- The checker decision for a timed body: no blocking or re-randomising operation,
    and the declared cost stays within the deadline. A body that fails is refused;
    it is never turned into a warning or a run-time check. -/
def timedBodyAdmissible (deadline : Nat) (body : List TimedOp) : Bool :=
  decide (timedBlocked body = false ∧ timedCost body ≤ deadline)

theorem timedBodyAdmissible_iff (deadline : Nat) (body : List TimedOp) :
    timedBodyAdmissible deadline body = true ↔
      timedBlocked body = false ∧ timedCost body ≤ deadline := by
  simp only [timedBodyAdmissible, decide_eq_true_eq]

theorem timedCost_append (first second : List TimedOp) :
    timedCost (first ++ second) = timedCost first + timedCost second := by
  induction first with
  | nil => simp only [List.nil_append, timedCost, Nat.zero_add]
  | cons op rest ih => simp only [timedCost, List.cons_append, ih, Nat.add_assoc]

/-- Concrete small bodies: one bounded ordinary step is admitted, one
    re-randomisation is refused. These are proved, not decided by evaluation. -/
theorem timedPlainAdmissible (cost deadline : Nat) (h : cost ≤ deadline) :
    timedBodyAdmissible deadline [.plain cost] = true := by
  simp only [timedBodyAdmissible, decide_eq_true_eq]
  constructor
  · rfl
  · simpa only [timedCost, TimedOp.cost, Nat.add_zero] using h

theorem timedPlainUnblocked (cost : Nat) : timedBlocked [.plain cost] = false := by
  simp only [timedBlocked, TimedOp.blocking]
  rfl

theorem timedRerandomizeBlocked : timedBlocked [.rerandomize] = true := by
  simp only [timedBlocked, TimedOp.blocking]
  rfl

theorem timedRerandomizeRefused (deadline : Nat) :
    timedBodyAdmissible deadline [.rerandomize] = false := by
  cases h : timedBodyAdmissible deadline [.rerandomize] with
  | false => rfl
  | true =>
      have hb := (timedBodyAdmissible_iff deadline [.rerandomize]).1 h
      rw [timedRerandomizeBlocked] at hb
      cases hb.1

/-- A timed block's declaration uses the existing time-declaration record with the
    written deadline as its limit and fallback cost ceiling. The hardware duration
    row is selected by the catalogue, never by the program. -/
def timedDeclaration (deadline : Nat) : Zeitdeklaration := ⟨0, deadline, deadline⟩

end Gabbro.Core.Ast.LowLevel.Timing
