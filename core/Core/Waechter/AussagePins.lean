module
public meta import Lean
public meta import Core.Waechter.Dependencies

open Lean Meta

namespace Gabbro.Core.Waechter

/-- True when `type` is `Prop` or a family whose conclusion after all Pi binders is `Prop` (shape
    only, no elaboration). Mirrors `istAussagenTypSyn` in `AussagenErweitert`. -/
private meta def istAussagenTypPin : Expr → Bool
  | .forallE _ _ b _ => istAussagenTypPin b
  | e => e.isProp

/-- Every Core proposition whose name ends in `Aussage`, and every `…Statement` proposition
    declared in a tier-1 module, that lives outside the guard namespace must be a pin root or
    reachable from one through Core dependencies. Otherwise an edit to its statement can pass
    unnoticed because no hash pin covers it. The proposition test is the elaborator's
    `Meta.isProp` (which unfolds aliases), bounded per declaration: a type too deep for the
    bounded test is itself a finding, never silently skipped. Report each uncovered
    declaration by its full name. -/
public meta def aussagePinErrors (env : Environment) (index : DependencyIndex)
    (pins : Array (Name × UInt64)) : MetaM (Array String) := do
  let mut covered : Std.HashSet Name := {}
  for (root, _) in pins do
    covered := covered.insert root
    for name in index.closure root do
      covered := covered.insert name
  let mut errors := #[]
  for name in coreDeclarations env do
    let some moduleIdx := env.getModuleIdxFor? name | continue
    let declaring := env.header.modules[moduleIdx.toNat]!.module
    if (`Core.Waechter).isPrefixOf declaring then continue
    let inTier1 := trustedBaseModules.contains declaring
    let nameString := name.toString
    unless nameString.endsWith "Aussage" || (inTier1 && nameString.endsWith "Statement") do
      continue
    if covered.contains name then continue
    let some info := env.find? name | continue
    let mut isProp := istAussagenTypPin info.type
    let mut undecided := false
    unless isProp do
      if info.type.approxDepth.toNat > 200 then
        undecided := true
      else
        -- An undecidable test (exception) counts as a proposition: fail-closed, the
        -- declaration is pin-checked instead of skipped.
        isProp ← tryCatchRuntimeEx (Meta.isProp info.type) fun _ => pure true
    if undecided then
      errors := errors.push s!"statement pin check for {name} could not decide whether its type is a proposition within the depth bound: statement texts are checked, never skipped silently"
    else if isProp then
      errors := errors.push s!"unpinned statement declaration {name}"
  return errors

end Gabbro.Core.Waechter
