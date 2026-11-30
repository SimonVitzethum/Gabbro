module

public import Core.Ast.LowLevel.Exec.CoreLocal.CoreId.Syntax

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.CoreId

open Gabbro.Core.Text

/-- The neutral core-identity part of the machine frame. `coreCount` is the
    number of cores of the context (`kernzahl`), `core` the acting core and
    `context` the identity of the context whose lifetime bounds stability. -/
structure CoreIdState where
  pc : Nat := 0
  coreCount : Nat := 0
  core : Nat := 0
  context : Nat := 0
  werte : Nat → Option Nat := fun _ => none

/-- The checker's decision: the acting core exists in the context. -/
def coreIdAdmissible (s : CoreIdState) : Bool :=
  decide (0 < s.coreCount ∧ s.core < s.coreCount)

theorem coreIdAdmissible_iff (s : CoreIdState) :
    coreIdAdmissible s = true ↔ 0 < s.coreCount ∧ s.core < s.coreCount := by
  unfold coreIdAdmissible
  simp only [decide_eq_true_eq]

/-- A slot of a context holds a core number that belongs to the acting core. -/
def coreIdStable (s : CoreIdState) (destination : Nat) : Prop :=
  ∀ value, s.werte destination = some value → value = s.core

/-- A read binds the acting core number in the destination slot and keeps every
    other slot. It changes the machine state by writing that one slot. -/
def bindCoreId (s : CoreIdState) (destination : Nat) : CoreIdState :=
  { s with
    pc := s.pc + 1
    werte := fun slot => if slot = destination then some s.core else s.werte slot }

end Gabbro.Core.Ast.LowLevel.CoreId
