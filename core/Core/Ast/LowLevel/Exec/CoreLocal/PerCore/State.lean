module

public import Core.Ast.LowLevel.Exec.CoreLocal.PerCore.Syntax

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.PerCore

open Gabbro.Core.Text

/-- The neutral per-core part of the machine frame. `coreCount` is the number of
    cores of the context; `core` is the acting core. A declared slot has one cell
    per core, stored as a function on (slot, core) pairs: a cell of a core is not
    reachable through another core's key. -/
structure PerCoreState where
  pc : Nat := 0
  coreCount : Nat := 0
  core : Nat := 0
  slots : List Nat := []
  sizes : List (Nat × Nat) := []
  cells : (Nat × Nat) → Option Nat := fun _ => none
  deriving DecidableEq

/-- The declared byte count of a slot, resolved from the slot table. -/
def slotSize (s : PerCoreState) (slot : Nat) : Option Nat :=
  match s.sizes.find? (fun p => p.1 == slot) with
  | some p => some p.2
  | none => none

/-- The cell of a slot that belongs to one core. -/
def perCoreCell (s : PerCoreState) (slot core : Nat) : Option Nat :=
  s.cells (slot, core)

/-- Store into exactly one core's cell. The cells of every other core keep their
    keys and their values. -/
def perCoreStore (s : PerCoreState) (slot core value : Nat) : PerCoreState :=
  { s with cells := Function.update s.cells (slot, core) (some value) }

/-- Load the cell of the acting core. -/
def perCoreLoad (s : PerCoreState) (slot : Nat) : Option Nat :=
  perCoreCell s slot s.core

/-- The cells installed by one declaration: one fresh zero cell for every core
    of the context, keyed by that core alone. -/
def installCells (coreCount slot : Nat) : (Nat × Nat) → Option Nat :=
  fun pair => if pair.1 == slot ∧ pair.2 < coreCount then some 0 else none

/-- The checker's decision: the acting core exists, a positive size is declared,
    and the slot is not declared twice. -/
def perCoreAdmissible (s : PerCoreState) (slot bytes : Nat) : Bool :=
  decide (0 < s.coreCount ∧ s.core < s.coreCount ∧ 0 < bytes ∧
    s.slots.contains slot = false)

theorem perCoreAdmissible_iff (s : PerCoreState) (slot bytes : Nat) :
    perCoreAdmissible s slot bytes = true ↔
      0 < s.coreCount ∧ s.core < s.coreCount ∧ 0 < bytes ∧
        s.slots.contains slot = false := by
  unfold perCoreAdmissible
  simp only [decide_eq_true_eq]

end Gabbro.Core.Ast.LowLevel.PerCore
