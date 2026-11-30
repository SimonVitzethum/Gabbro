module

public import Core.Ast.LowLevel.Exec.CoreLocal.PerCore.Meaning

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.PerCore

open Gabbro.Core.Text

/-- Every declaration prints to exactly its canonical token production. -/
def PerCorePrintAussage : Prop :=
  ∀ (form : PerCoreForm) (tree : PerCoreTree form),
    tree.production (tree.printPieces.map PrintedToken.value)

/-- Scope resolution never invents a slot or handler. -/
def PerCoreElaborateAussage : Prop :=
  ∀ (form : PerCoreForm) (tree : PerCoreTree form) (scope : PerCoreScope)
    (op : PerCoreInstruction),
    elaboratePerCore scope tree = some op → PerCoreElaborationResult tree scope op

/-- The checker decision is sound and complete for its written conditions. -/
def PerCoreAdmissibleAussage : Prop :=
  (∀ s slot bytes, perCoreAdmissible s slot bytes = true →
      0 < s.coreCount ∧ s.core < s.coreCount ∧ 0 < bytes ∧
        s.slots.contains slot = false) ∧
  (∀ s slot bytes, 0 < s.coreCount ∧ s.core < s.coreCount ∧ 0 < bytes ∧
      s.slots.contains slot = false → perCoreAdmissible s slot bytes = true)

/-- A refused declaration takes the else channel with an unchanged frame. -/
def PerCoreElseAussage : Prop :=
  ∀ s slot bytes handler, perCoreAdmissible s slot bytes = false →
    evaluatePerCore s slot bytes handler = some (s, .elseDecl handler)

/-- A fresh cell exists for every core of the context after an admitted
    declaration. This is a property of the machine state, not the defining
    equality of the evaluator: it says what the declaration installs, and does
    not name the record that the evaluator builds. -/
def perCoreInstalled (s : PerCoreState) (slot : Nat) : Prop :=
  ∀ core, core < s.coreCount → perCoreCell s slot core = some 0

def PerCoreInstallAussage : Prop :=
  ∀ s slot bytes handler outcome,
    evaluatePerCore s slot bytes handler = some outcome →
    outcome.2 = .declared →
      perCoreInstalled outcome.1 slot ∧
      outcome.1.slots.contains slot = true ∧ slotSize outcome.1 slot = some bytes ∧
      outcome.1.core = s.core ∧ outcome.1.coreCount = s.coreCount ∧
      outcome.1.pc = s.pc + 1

/-- Isolation between two cores: a store by one core to its own cell leaves the
    cell of another core untouched. The statement quantifies over two distinct
    cores and reads only the cell function of the machine state. -/
def PerCoreIsolationAussage : Prop :=
  ∀ s slot core₁ core₂ value, core₁ ≠ core₂ →
    perCoreCell (perCoreStore s slot core₁ value) slot core₂ =
      perCoreCell s slot core₂

/-- The owning core reaches its own cell: after it stores a value, its load
    returns that value. Together with isolation, no other core's store can
    change what this core loads. -/
def PerCoreOwnAccessAussage : Prop :=
  ∀ (s : PerCoreState) slot core value,
    perCoreLoad (perCoreStore { s with core := core } slot core value) slot = some value

/-- A non-degenerate instance: a declared slot in a two-core context installs
    both cells and an admitted declaration reaches the else-free channel. -/
def PerCoreSatisfiableAussage : Prop :=
  ∃ (op : PerCoreInstruction) (s : PerCoreState) (outcome : PerCoreState × PerCoreResult),
    op = .declare 0 4 0 ∧ s.coreCount = 2 ∧ s.core = 0 ∧
    evaluatePerCore s 0 4 0 = some outcome ∧ outcome.2 = .declared ∧
    perCoreInstalled outcome.1 0

/-- The complete proved statement of the single L5.5 form. -/
def PerCoreDeclAussage : Prop :=
  PerCorePrintAussage ∧ PerCoreElaborateAussage ∧ PerCoreSatisfiableAussage

/-- The complete proved packet of the L5.5 family. -/
def PerCoreAussage : Prop :=
  PerCoreDeclAussage ∧ PerCoreAdmissibleAussage ∧ PerCoreElseAussage ∧
    PerCoreInstallAussage ∧ PerCoreIsolationAussage ∧ PerCoreOwnAccessAussage

end Gabbro.Core.Ast.LowLevel.PerCore
