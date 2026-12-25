module

public import Core.Lang.M0a.Image.Rules

/-
  The model of the stage: the checker, the elaboration and the sites of `model`, the rules of the translation to machine
  S, and the private memory its images ask the loader for, with the words of the locks in it.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Goal

/-- The model of the stage. -/
def stage : CodeModel := { model template with ownMemory := ownMemory, lockMemory := lockMemory }

end Gabbro.Core.Lang.M0a
