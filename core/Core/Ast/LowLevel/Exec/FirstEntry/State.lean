module

public import Core.Ast.LowLevel.Exec.FirstEntry.Syntax

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.FirstEntry

open Gabbro.Core.Text

/-- The neutral state of a first entry. Entry declarations and target code items
    are held as authority; an installed frame is recorded once. -/
structure FirstEntryState where
  pc : Nat := 0
  entries : List Nat := []
  targets : List Nat := []
  installed : List Nat := []
  deriving DecidableEq

/-- The checker's decision: the entry declaration and the target are held, and
    the first-entry frame has not already been installed. -/
def firstEntryAdmissible (s : FirstEntryState) (entry target : Nat) : Bool :=
  decide (s.entries.contains entry = true ∧ s.targets.contains target = true ∧
    s.installed.contains entry = false)

theorem firstEntryAdmissible_iff (s : FirstEntryState) (entry target : Nat) :
    firstEntryAdmissible s entry target = true ↔
      s.entries.contains entry = true ∧ s.targets.contains target = true ∧
        s.installed.contains entry = false := by
  unfold firstEntryAdmissible
  simp only [decide_eq_true_eq]

end Gabbro.Core.Ast.LowLevel.FirstEntry
