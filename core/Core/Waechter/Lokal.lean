module

public meta import Lean
public meta import Core.Waechter.Decision

/-
  The decision guard restricted to named modules: `#check_decisions M₁ M₂ …` runs the same check as
  `#check_core` (Decision.lean) over the declarations of exactly these modules. Agent checks run it
  on the modules they changed, so a decision outside the small finite fragment is reported before
  the lead's package build.
-/

open Lean Elab Command Meta

namespace Gabbro.Core.Waechter

/-- Runs the decision guard over the declarations of the named modules. -/
elab "#check_decisions " mods:ident* : command => do
  let env ← getEnv
  let wanted := mods.map (·.getId)
  let names := env.constants.fold (init := (#[] : Array Name)) fun acc n _ =>
    match env.getModuleIdxFor? n with
    | some i =>
        match env.header.moduleNames[i.toNat]? with
        | some m => if wanted.contains m then acc.push n else acc
        | none => acc
    | none => acc
  let known := wanted.filter fun m => env.header.moduleNames.contains m
  for m in wanted do
    unless env.header.moduleNames.contains m do
      logError m!"unknown module {m} in #check_decisions"
  let errs ← liftTermElabM (proofErrors names false)
  for e in errs do logError e
  logInfo m!"decision guard: {names.size} declarations in {known.size} of {wanted.size} modules, {errs.size} errors"

end Gabbro.Core.Waechter
