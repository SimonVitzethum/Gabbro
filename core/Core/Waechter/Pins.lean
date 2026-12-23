module
public meta import Lean
public meta import Core.Waechter.Dependencies
public meta import Core.Waechter.Table.CompanionPins

open Lean

namespace Gabbro.Core.Waechter

private meta def declarationHash (info : ConstantInfo) : UInt64 := Id.run do
  let h := mixHash (hash info.name) (hash info.levelParams)
  let h := mixHash h info.type.hash
  let payload : UInt64 × UInt64 :=
    match info with
    | .axiomInfo _ => (1, 0)
    | .defnInfo d => (2, d.value.hash)
    | .thmInfo d => (3, d.value.hash)
    | .opaqueInfo d => (4, d.value.hash)
    | .quotInfo _ => (5, 0)
    | .inductInfo d => (6, hash d.ctors)
    | .ctorInfo d => (7, mixHash (hash d.induct) (hash d.cidx))
    | .recInfo d => (8, d.rules.foldl (fun r (rule : RecursorRule) =>
        mixHash r (mixHash (hash rule.ctor) rule.rhs.hash)) 0)
  return mixHash (mixHash h payload.1) payload.2

/-- The pin roots that must always be pinned: the goal, the B non-vacuity statement, what
    compiling keeps in the first stage of the language, the
    `…Statement` pins outside tier 1 (one domain-coherence and five clause statements)
    and the collective root that hashes the guard configuration lists. `pinErrors` refuses a build whose pin table drops any of them, so a pin
    cannot be deleted silently. -/
public meta def requiredPinRoots : Array Name := #[
  `Gabbro.Core.Goal.GabbroGoal,
  `Gabbro.Core.Axiomatic.NonVacuousB,
  `Gabbro.Core.Assumption.DomainCoherenceUndecidableStatement,
  `Gabbro.Core.Assumption.Clause.ClauseSyntaxStatement,
  `Gabbro.Core.Assumption.Clause.ClauseSoundStatement,
  `Gabbro.Core.Assumption.Clause.ClauseCompleteStatement,
  `Gabbro.Core.Assumption.Clause.ClauseDecisionStatement,
  `Gabbro.Core.Assumption.Clause.ClauseSatisfiableStatement,
  `Gabbro.Core.Lang.M0a.StageCompilesStatement,
  `Gabbro.Core.Lang.M0a.StagePreservesStatement,
  `Gabbro.Core.Waechter.waechterConfigPinRoot]

/-- Pins the structural type and value of each named declaration and its full Core dependency graph.
    Inductive constructor lists and constructor types are included. Lean and Mathlib are trusted interfaces.
    This hash detects structural edits under the pinned toolchain. Semantic equivalence requires a proof. -/
public meta def pinErrors (env : Environment) (index : DependencyIndex) (pins : Array (Name × UInt64)) : Array String := Id.run do
  let mut hashes : Std.HashMap Name UInt64 := {}
  let mut pinHashes : Std.HashMap Name UInt64 := {}
  let mut measured := #[]
  let mut errors := #[]
  let pinNames := pins.map (·.1)
  let mut seenRequired : Std.HashSet Name := {}
  for root in requiredPinRoots do
    if seenRequired.contains root then
      errors := errors.push s!"duplicate required pin root {root}"
    seenRequired := seenRequired.insert root
    unless pinNames.contains root do
      errors := errors.push
        s!"required pin root {root} is not pinned: the required roots stay pinned (Pins.lean, requiredPinRoots)"
  for (root, expected) in pins do
    if !isCoreConstant env root || (env.find? root).isNone then
      errors := errors.push s!"missing hash pin root {root}"
    let actual ← match pinHashes[root]? with
      | some actual => pure actual
      | none => do
        let mut actual := 0
        for name in index.closure root do
          let declaration ← match hashes[name]? with
            | some declaration => pure declaration
            | none => do
              let declaration := (env.find? name).map declarationHash |>.getD 0
              hashes := hashes.insert name declaration
              pure declaration
          actual := mixHash actual declaration
        pinHashes := pinHashes.insert root actual
        pure actual
    measured := measured.push s!"(`{root}, {actual})"
    if actual != expected then
      errors := errors.push s!"hash mismatch for {root} (expected {expected}, measured {actual})"
  if !errors.isEmpty then
    errors := errors.push ("Measured pins (update after the statement change was reviewed):\n#[" ++
      String.intercalate ",\n  " measured.toList ++ "]")
  return errors

/-- The satisfiability companions of a statement name: the dotted `X.erfuellbar` and
    `X.nichtTrivial` forms next to the `_erfuellbar` and `_nichtTrivial` suffix forms. -/
private meta def companionCandidates (root : Name) : Array Name :=
  let dotted := #[root ++ `erfuellbar, root ++ `nichtTrivial]
  match root with
  | .str parent s =>
    dotted ++ #[Name.str parent (s ++ "_erfuellbar"), Name.str parent (s ++ "_nichtTrivial")]
  | _ => dotted

/-- Whether a declaration name ends in `Statement` or `Aussage` (its last component). -/
private meta def isStatementName (name : Name) : Bool :=
  name.toString.endsWith "Statement" || name.toString.endsWith "Aussage"

/-- The types of the satisfiability companions of pinned statements are pinned by their type
    hash alone (`companionTypePins`): the hash mixes the name with the type, so a proof change
    that keeps the type does not move the pin and any type change does. Every table entry must
    name an existing declaration with the measured type hash, and every companion that exists
    for a pinned `…Statement`/`…Aussage` must be listed, so a new companion cannot appear
    unpinned and an existing one's type cannot weaken silently. -/
public meta def companionTypeErrors (env : Environment)
    (pins : Array (Name × UInt64)) : Array String := Id.run do
  let mut errors := #[]
  let mut measured := #[]
  let mut table : Std.HashMap Name UInt64 := {}
  for (name, expected) in companionTypePins do
    if table.contains name then
      errors := errors.push s!"duplicate companion pin for {name}"
    table := table.insert name expected
    match env.find? name with
    | none =>
      errors := errors.push s!"companion pin {name} names a declaration that does not exist"
    | some info =>
      let actual := mixHash (hash name) info.type.hash
      measured := measured.push s!"(`{name}, {actual})"
      if actual != expected then
        errors := errors.push
          s!"companion type mismatch for {name} (expected {expected}, measured {actual})"
  for (root, _) in pins do
    if isStatementName root then
      for cand in companionCandidates root do
        if env.contains cand && !table.contains cand then
          errors := errors.push
            s!"companion {cand} of pinned statement {root} is not in the companion type pin table"
  if !errors.isEmpty then
    errors := errors.push ("Measured companion pins (update after the statement change was reviewed):\n#[" ++
      String.intercalate ",\n  " measured.toList ++ "]")
  return errors

end Gabbro.Core.Waechter
