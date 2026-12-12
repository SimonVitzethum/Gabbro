module
public meta import Lean
public meta import Core.Waechter.Package
meta import all Lean.Util.CollectAxioms

open Lean

namespace Gabbro.Core.Waechter

private meta structure DirectDependencies where
  core : Array Name
  all : Array Name
  isCore : Bool

public meta structure DependencyIndex where
  closures : Std.HashMap Name (Array Name)
  closingErrors : Array String

/-- Index the direct edges once and keep the closures of the actual guard
    roots, so declarations deep in the graph do not each need their own transitive set. The closing
    guard uses the same edges but stops at the explicitly trusted roots, even if they are in Core. -/
public meta def indexDependencies (env : Environment) (roots closingRoots : Array Name)
    (trusted : NameSet) : DependencyIndex := Id.run do
  let mut direct : Std.HashMap Name (Option DirectDependencies) := {}
  let mut closures : Std.HashMap Name (Array Name) := {}
  let mut closingErrors := #[]
  let rootGroups := roots.map (fun root => (some root, #[root])) ++ #[(none, closingRoots)]
  for (root, start) in rootGroups do
    if root.any closures.contains then continue
    let closing := root.isNone
    let mut seen : Std.HashSet Name := {}
    let mut pending := start.toList
    let mut reachable := #[]
    while let name :: rest := pending do
      pending := rest
      if seen.contains name || (closing && trusted.contains name) then continue
      seen := seen.insert name
      if !closing then
        if let some closure := closures[name]? then
          -- A previously checked root contributes its whole closure.
          for dep in closure do
            if dep == name || !seen.contains dep then
              seen := seen.insert dep
              reachable := reachable.push dep
          continue
      let edges ← match direct[name]? with
        | some edges => pure edges
        | none => do
          let edges := (env.find? name).map fun info =>
            let all := info.getUsedConstantsAsSet.toArray
            ⟨all.filter (isCoreConstant env), all, isCoreConstant env name⟩
          direct := direct.insert name edges
          pure edges
      if let some edges := edges then
        if !closing || edges.isCore then
          reachable := reachable.push name
          pending := (if closing then edges.all else edges.core).toList ++ pending
        else
          closingErrors := closingErrors.push s!"closing dependency {name} is outside the trusted roots"
      else if closing then
        closingErrors := closingErrors.push s!"missing closing dependency {name}"
    if let some root := root then
      closures := closures.insert root (reachable.qsort Name.lt)
  return ⟨closures, closingErrors⟩

public meta def DependencyIndex.closure (index : DependencyIndex) (root : Name) : Array Name :=
  index.closures[root]?.getD #[]


public meta def standardAxioms : NameSet :=
  .ofList [`propext, `Classical.choice, `Quot.sound]

/-- Reuses Lean's serialized axiom summaries without running library initializers a second time.
    This bridge uses the axiom extension of the pinned Lean toolchain. -/
public meta def withAxiomSummaries (env : Environment) : Environment :=
  let entries := env.header.modules.mapIdx fun i _ => exportedAxiomsExt.getModuleEntries env i
  exportedAxiomsExt.setState env { importedModuleEntries := entries }

private meta def hasCheckedRecursion (env : Environment) (info : ConstantInfo) : Bool :=
  (Compiler.isUnsafeRecName? info.name).any fun original =>
    env.isSafeDefinition original &&
    env.getModuleIdxFor? original == env.getModuleIdxFor? info.name &&
    (env.find? original).any (·.type == info.type)

public meta def coreDeclarations (env : Environment) : Array Name := Id.run do
  let mut names := #[]
  for (imp, data) in env.header.modules.zip env.header.moduleData do
    if isCoreModule imp.module then
      names := names ++ data.constNames
  return names.qsort Name.lt

/-- Whether Lean itself knows `name` as a generated equation lemma: registered in the match
    equation table (`isMatchEqnTheorem`), or an `eq_<n>`/`eq_def`/`eq_unfold` lemma of a safe
    parent definition (`declFromEqLikeName`). A user theorem that merely carries an
    equation-shaped component (say `base.eq_1` next to an unrelated `base`) is not exempted:
    only names Lean generated for a real parent count. -/
private meta def eqnLikeSuffix (s : String) : Bool :=
  s == "eq_def" || s == "eq_unfold" || (s.startsWith "eq_" && (s.drop 3).isNat)

/-- Matcher equation lemmas `f.match_<n>.eq_<m>`: Lean's registry lookup misses these in a
    public (non-audit) environment, so check the parent directly: the constant `f.match_<n>`
    itself (the name without its last component) must exist in the same module. A user name of
    this shape therefore needs its own real matcher declaration above it, not merely some
    `match_<n>` declaration in the module. -/
private meta def matcherEquationName (env : Environment) (name : Name) : Bool :=
  let parts := name.eraseMacroScopes.toString.splitOn "."
  match parts.reverse with
  | s :: ms :: rest =>
    eqnLikeSuffix s && ms.startsWith "match_" && (ms.drop 6).isNat &&
      (match env.getModuleIdxFor? name with
       | some idx =>
         let parent := String.intercalate "." (ms :: rest).reverse
         env.header.moduleData[idx.toNat]!.constNames.any (fun (c : Name) =>
           c.eraseMacroScopes.toString == parent)
       | none => false)
  | _ => false

private meta def generatedEquationName (env : Environment) (name : Name) : Bool :=
  Lean.Meta.Match.isMatchEqnTheorem env name ||
    (Lean.Meta.declFromEqLikeName env name).isSome ||
    matcherEquationName env name

/-- Lean's auxiliary-declaration naming (`CoreM.mkAuxDeclName`): `<infix>_<n>[_<m>]`, the
    numeric components appended by `Name.appendIndexAfter`. -/
private meta def auxNumbered (pfx p : String) : Bool :=
  p.startsWith pfx && ((p.drop pfx.length).toString.splitOn "_").all String.isNat

/-- The last components Lean itself generates: the auxiliary declarations of `mkAuxDeclName`
    (`_proof_<n>`, `_aux_<n>`), the unfold helpers (`_unfold`, the smart-unfolding `_sunfold`,
    the well-founded-recursion match arg pusher `_arg_pusher`), the matcher definitions
    (`match_<n>`), and the fixed suffixes of structures and inductives. Only the last component
    counts: a `_private` component (the prefix of every private declaration) or any other
    underscore component elsewhere in the name exempts nothing, so a private theorem or a
    proof-valued private definition in tier 1 is caught exactly like a public one. -/
private meta def generatedLastComponent (p : String) : Bool :=
  p == "_unfold" || p == "_sunfold" || p == "_arg_pusher" || p == "_flat_ctor" ||
    auxNumbered "_proof_" p || auxNumbered "_aux_" p || auxNumbered "match_" p ||
    ["injEq", "inj", "noConfusion", "sizeOf_spec", "brecOn", "below", "ofNat_ctorIdx"].contains p

/-- Names Lean generates itself and a user never writes: macro-scoped names, the equation
    lemmas above, the generated last components (`generatedLastComponent`), projections and
    auxiliary recursors. A private declaration's `_private` prefix is not among them: only its
    last component counts, exactly as for a public name. Everything else in tier 1 is
    user-written text, private or not. -/
private meta def registeredGeneratedName (env : Environment) (name : Name) : Bool :=
  name.hasMacroScopes || generatedEquationName env name ||
    env.isProjectionFn name || isAuxRecursor env name || isNoConfusion env name

/-- A name that only looks generated: its last component is a generated suffix, or a component before it
    starts with `_` (other than `_private`). A user can write such a name, so it counts as generated only for
    a declaration without source ranges (`tier1ProofErrors` checks that). -/
private meta def generatedLookingName (name : Name) : Bool :=
  let parts := name.eraseMacroScopes.toString.splitOn "."
  let last := parts.getLast?.getD ""
  let parent := (parts.dropLast).getLast?.getD ""
  generatedLastComponent last || (last == "eq" && (parent == "brecOn" || parent == "below")) ||
    (parts.dropLast).any (fun q => q.startsWith "_" && q != "_private")

/-- Audits public and private Core declarations for unsafe and partial definitions,
    forbidden names, direct native reduction references and all transitive axioms. Lean records transitive
    axiom information for imported library interfaces. Lean's generated recursion code is checked against its
    safe original. The source guard covers tokens erased by elaboration. -/
public meta def declarationAudit (names : Array Name) : CoreM (Array String × Array (Name × Expr)) := do
  let env ← getEnv
  let mut errors := #[]
  let mut decisionBodies := #[]
  for name in names do
    let some info := env.find? name | continue
    let shortName := name.toString
    if shortName.endsWith "_zeuge" then
      errors := errors.push s!"{name} has a forbidden declaration suffix"
    if (info.isPartial || info.isUnsafe) && !hasCheckedRecursion env info then
      errors := errors.push s!"{name} has forbidden declaration safety"
    let used := info.getUsedConstantsAsSet
    if used.contains `Lean.ofReduceBool then
      errors := errors.push s!"{name} depends on Lean.ofReduceBool"
    if !generatedEquationName env name then
      if let some body := info.value? true then
        if used.contains ``of_decide_eq_true then
          decisionBodies := decisionBodies.push (name, body)
    for ax in ← collectAxioms name do
      unless standardAxioms.contains ax do
        errors := errors.push s!"{name} depends on forbidden axiom {ax}"
  return (errors, decisionBodies)

public meta structure AcceptanceSpec where
  acceptance : Array Name := #[]
  ideal : Array Name := #[]
  syntaxModules : Array Name := #[]
  idealModules : Array Name := #[]
  catalogueModules : Array Name := #[]
  forbidden : Array Name := #[]
  forbiddenModules : Array Name := #[]

/-- M4 lists the ideal entry points and their module prefixes. M5 lists every acceptance definition
    (including its three components) and the syntax and catalogue module prefixes. The forward traversal
    checks each Core dependency, including helpers behind allowed definitions. Forbidden declaration and
    module prefixes take priority over the allowed modules. The reverse traversal checks the ideal entry
    points for every acceptance definition. Review the placement and meaning of definitions in the approved
    modules. Lean cannot infer semantic layers from their expressions alone. -/
public meta def acceptanceErrors (env : Environment) (index : DependencyIndex) (spec : AcceptanceSpec) : Array String := Id.run do
  let mut errors := #[]
  if spec.acceptance.isEmpty then
    for name in coreDeclarations env do
      let looksAcceptance := match name with
        | .str _ s => s.startsWith "Accepted" || s.startsWith "Akzeptiert"
        | _ => false
      if looksAcceptance then
        errors := errors.push s!"{name} exists but the acceptance whitelist is empty: fill AcceptanceSpec (PERFECT-MODEL §6.2)"
  let allowedModules := spec.syntaxModules ++ spec.idealModules ++ spec.catalogueModules
  for name in spec.acceptance ++ spec.ideal do
    unless isCoreConstant env name && (env.find? name).isSome do
      errors := errors.push s!"acceptance boundary names missing Core declaration {name}"
  for modulePrefix in allowedModules do
    unless modulePrefix != `Core && isCoreModule modulePrefix &&
        env.header.moduleNames.any (modulePrefix.isPrefixOf ·) do
      errors := errors.push s!"invalid acceptance module prefix {modulePrefix}"
  let isAcceptance := fun name =>
    spec.acceptance.any fun root =>
      root.isPrefixOf name && env.getModuleIdxFor? root == env.getModuleIdxFor? name
  let mut violations : Std.HashMap Name (Option (Name × String)) := {}
  for root in spec.acceptance do
    for name in index.closure root do
      let violation ← match violations[name]? with
        | some cached => pure cached
        | none => do
          let violation := (env.getModuleIdxFor? name).bind fun idx =>
            let mod := env.header.modules[idx.toNat]!.module
            if spec.forbidden.any (·.isPrefixOf name) || spec.forbiddenModules.any (·.isPrefixOf mod) then
              some (mod, "is forbidden")
            else if !allowedModules.any (·.isPrefixOf mod) && !isAcceptance name then
              some (mod, "is outside the whitelist")
            else none
          violations := violations.insert name violation
          pure violation
      if let some (mod, reason) := violation then
        errors := errors.push s!"acceptance dependency {root} -> {name} in {mod} {reason}"
  for root in spec.ideal do
    for name in index.closure root do
      if isAcceptance name then
        errors := errors.push s!"ideal dependency {root} -> {name} reaches acceptance"
  return errors
/-- Tier 1 must not hide trusted text: every definition and statement that a self-contained trusted module
    uses lies in a module of the trusted base. Theorems are leaves, since the kernel checks their proofs. -/
public meta def trustedClosureErrors (env : Environment) (trusted pure : List Name) : Array String := Id.run do
  let mut errors := #[]
  let mut seen : Std.HashSet Name := {}
  let mut pending : List Name := []
  for modName in pure do
    match env.getModuleIdx? modName with
    | some index => pending := env.header.moduleData[index.toNat]!.constNames.toList ++ pending
    | none => errors := errors.push s!"self-contained trusted module {modName} is not imported"
  while let name :: rest := pending do
    pending := rest
    if seen.contains name then continue
    seen := seen.insert name
    let some info := env.find? name |
      errors := errors.push s!"trusted closure name {name} was not found in the audit environment"
      continue
    if info matches .thmInfo _ then continue
    for dep in info.getUsedConstantsAsSet.toArray do
      if !isCoreConstant env dep then continue
      if (env.find? dep).any (· matches .thmInfo _) then continue
      if let some index := env.getModuleIdxFor? dep then
        let declaring := env.header.modules[index.toNat]!.module
        unless trusted.contains declaring do
          errors := errors.push s!"trusted text {name} uses {dep} from {declaring}, outside the trusted base"
      pending := dep :: pending
  return errors

/-- Whether `type` (a definition's elaborated type) is a proposition the definition proves:
    after stripping binders the result is a `Prop` by the elaborator's test and not a sort literal
    (`def f : Prop := …` is a statement, `def g : P := …` with a proposition `P` is a proof). -/
private meta def proofValuedType (env : Environment) (type : Expr) : MetaM Bool :=
  Lean.Meta.forallTelescope type fun _ result => do
    if result.isSort then return false
    tryCatchRuntimeEx (Lean.Meta.isProp result) fun _ => return false

/-- Elaborated tier-1 hygiene (A1/A2): no theorem and no proof-valued definition or opaque in a
    tier-1 module, whatever its source spelling. Names Lean generates itself
    (`registeredGeneratedName`, and generated-looking names without source ranges) are exempt; everything else counts. This is the backstop behind the
    lexical `declaresProof` rule in `Package.lean`, which whitespace and comment separators
    can evade. `instance` and `abbrev` elaborate to definitions (`.defnInfo`), so a
    proof-valued instance (say `instance : Fact p`) or abbreviation is caught here as well. -/
public meta def tier1ProofErrors (trusted : List Name) : MetaM (Array String) := do
  let env ← getEnv
  let mut errors := #[]
  for modName in trusted do
    match env.getModuleIdx? modName with
    | none => pure ()
    | some index =>
      for name in env.header.moduleData[index.toNat]!.constNames do
        if registeredGeneratedName env name then continue
        if generatedLookingName name && (← findDeclarationRanges? name).isNone then continue
        let some info := env.find? name |
          errors := errors.push s!"tier-1 name {name} of {modName} was not found in the audit environment"
          continue
        match info with
        | .thmInfo _ =>
          errors := errors.push s!"tier-1 module {modName} proves {name}: tier 1 holds definitions and statements only (its proofs live in Core/Trusted/Proofs/)"
        | .defnInfo d =>
          if ← proofValuedType env d.type then
            errors := errors.push s!"tier-1 module {modName} defines the proof {name} of a proposition: a proof-valued definition is a theorem (tier 1 holds definitions and statements only)"
        | .opaqueInfo d =>
          if ← proofValuedType env d.type then
            errors := errors.push s!"tier-1 module {modName} defines the opaque proof {name} of a proposition"
        | _ => pure ()
  return errors
end Gabbro.Core.Waechter
