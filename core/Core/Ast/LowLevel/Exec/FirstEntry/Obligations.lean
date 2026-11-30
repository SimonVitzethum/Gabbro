module

public import Core.Ast.LowLevel.Exec.FirstEntry.Meaning

@[expose] public section

namespace Gabbro.Core.Ast.LowLevel.FirstEntry

open Gabbro.Core.Text

/-- Every first entry prints to exactly its canonical token production. -/
def FirstEntryPrintAussage : Prop :=
  ∀ (form : FirstEntryForm) (tree : FirstEntryTree form),
    tree.production (tree.printPieces.map PrintedToken.value)

/-- Scope resolution never invents an entry, target or handler. -/
def FirstEntryElaborateAussage : Prop :=
  ∀ (form : FirstEntryForm) (tree : FirstEntryTree form) (scope : FirstEntryScope)
    (op : FirstEntryInstruction),
    elaborateFirstEntry scope tree = some op → FirstEntryElaborationResult tree scope op

/-- The checker decision is sound and complete for its written conditions. -/
def FirstEntryAdmissibleAussage : Prop :=
  (∀ s entry target, firstEntryAdmissible s entry target = true →
      s.entries.contains entry = true ∧ s.targets.contains target = true ∧
        s.installed.contains entry = false) ∧
  (∀ s entry target, s.entries.contains entry = true ∧ s.targets.contains target = true ∧
      s.installed.contains entry = false → firstEntryAdmissible s entry target = true)

/-- A refused first entry takes the else channel with an unchanged frame. -/
def FirstEntryElseAussage : Prop :=
  ∀ s entry target handler, firstEntryAdmissible s entry target = false →
    evaluateFirstEntry s entry target handler = some (s, .elseEntry handler)

/-- An admitted first entry installs its frame once and advances the program
    point. -/
def FirstEntryInstalledAussage : Prop :=
  ∀ s entry target handler, firstEntryAdmissible s entry target = true →
    evaluateFirstEntry s entry target handler =
      some ({ s with pc := s.pc + 1, installed := entry :: s.installed }, .frameInstalled)

/-- The held entries and targets are authority bound to the frame: a first entry
    cannot change them in either channel. -/
def FirstEntryFrameAussage : Prop :=
  ∀ s entry target handler outcome, evaluateFirstEntry s entry target handler = some outcome →
    outcome.1.entries = s.entries ∧ outcome.1.targets = s.targets

/-- A non-degenerate instance: an admitted first entry reaches the else-free
    installed channel. No compiler run and no witness program is involved. -/
def FirstEntrySatisfiableAussage : Prop :=
  ∃ op s outcome,
    op = .install 0 0 0 ∧ FirstEntryInstruction.evaluate op s = some outcome ∧
      outcome.2 = .frameInstalled

/-- The complete proved statement of the single L5.4 form. -/
def FirstEntryFormAussage : Prop :=
  FirstEntryPrintAussage ∧ FirstEntryElaborateAussage ∧ FirstEntrySatisfiableAussage

/-- The complete proved packet of the L5.4 family. -/
def FirstEntryAussage : Prop :=
  FirstEntryFormAussage ∧ FirstEntryAdmissibleAussage ∧ FirstEntryElseAussage ∧
    FirstEntryInstalledAussage ∧ FirstEntryFrameAussage

end Gabbro.Core.Ast.LowLevel.FirstEntry
