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

/-- Whether Lean itself knows `name` as a generated equation lemma. Shape alone is not
    registration (a user can declare `base.eq_1` before `base`, where Lean's reserved-name
    predicate is still false): the name must be the theorem Lean generates for a safe parent
    definition (exact `mkEqLikeNameFor` spelling, the whole `eq_1 … eq_n` sequence present as
    theorems, or a registered matcher equation of a core matcher), its type must be an
    equality over that parent, it must follow the parent in its module, and (checked by the
    caller) it carries no source range. -/
private meta def eqnLikeSuffix (s : String) : Bool :=
  s == "eq_def" || s == "eq_unfold" || (s.startsWith "eq_" && (s.drop 3).isNat)

private meta def equationTypeOver (type : Expr) (parents : List Name) : Bool :=
  let body := type.getForallBody
  let lhs? := match body.getAppFn.constName?, body.getAppArgs with
    | some `Eq, #[_, lhs, _] => some lhs
    | some `HEq, #[_, lhs, _, _] => some lhs
    | _, _ => none
  lhs?.any fun lhs => parents.any (fun p => lhs.getAppFn.constName? == some p)

/-- The spellings Lean may store an equation lemma under for one parent: the plain name
    and the exposed/private name of `mkEqLikeNameFor`. The audit environment's exposed-body
    view need not reproduce the spelling of the module that generated the lemma, so both
    count (the remaining conditions — equality type over the parent, the whole sequence,
    order, no source range — are what a forgery cannot satisfy together). -/
private meta def eqnNameVariants (env : Environment) (parent : Name) (suffix : String) :
    List Name :=
  [Name.str parent suffix, Lean.Meta.mkEqLikeNameFor env parent suffix]

private meta def eqnSequenceOk (env : Environment) (parents : List Name) (suffix : String)
    (matcher : Bool) : Bool :=
  if suffix == "eq_def" || suffix == "eq_unfold" then !matcher
  else if !(suffix.startsWith "eq_" && (suffix.drop 3).isNat) then false
  else
    match (suffix.drop 3).toNat? with
    | none => false
    | some n => (List.range' 1 n).all fun i =>
      parents.any fun parent =>
        (eqnNameVariants env parent s!"eq_{i}").any fun cand =>
          (env.find? cand).any (· matches .thmInfo _)

private meta def eqnAfterParent (env : Environment) (name parent : Name) : Bool :=
  match env.getModuleIdxFor? name with
  | none => true
  | some idx =>
    let consts := env.header.moduleData[idx.toNat]!.constNames
    match consts.findIdx? (· == parent) with
    | none => true
    | some pi => (consts.findIdx? (· == name)).any (· > pi)

private meta def equationLemmaShape (env : Environment) (name : Name) : Bool :=
  match env.find? name, name with
  | some (.thmInfo ci), .str p suffix =>
    let parents := [p, privateToUserName p]
    let matcherCase :=
      (Lean.Meta.isMatcherCore env p || Lean.Meta.isMatcherCore env (privateToUserName p)) &&
      (Lean.Meta.Match.isMatchEqnTheorem env name ||
        eqnSequenceOk env parents suffix true) &&
      parents.any (eqnAfterParent env name)
    let plainCase := parents.any fun parent =>
      (env.setExporting false).isSafeDefinition parent &&
        (eqnNameVariants env parent suffix).any (· == name) &&
        eqnSequenceOk env parents suffix false && eqnAfterParent env name parent
    eqnLikeSuffix suffix && equationTypeOver ci.type parents && (matcherCase || plainCase)
  | _, _ => false

/-- A generated equation lemma of the audit environment: Lean-registered shape (above) and
    no source range of its own. A forged equation-shaped theorem carries the range of the
    line that wrote it. -/
private meta def isGeneratedEquationLemma {m : Type → Type} [Monad m] [MonadEnv m]
    [MonadLiftT BaseIO m] (env : Environment) (name : Name) : m Bool := do
  if !equationLemmaShape env name then return false
  return (← findDeclarationRanges? name).isNone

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
    p == "_unsafe_rec" || p == "_f" ||
    auxNumbered "_proof_" p || auxNumbered "_aux_" p || auxNumbered "match_" p ||
    auxNumbered "_sparseCasesOn_" p ||
    ["injEq", "inj", "noConfusion", "sizeOf_spec", "brecOn", "below", "ofNat_ctorIdx"].contains p

/-- Names Lean registers as generated itself, which a user cannot forge: projections,
    auxiliary recursors and no-confusion constructions. Equation lemmas are decided by
    `isGeneratedEquationLemma`; macro-scoped names only without source ranges (in the tier-1
    loop). Names that only look generated (`generatedLookingName`) are likewise exempt only
    without source ranges. -/
private meta def registeredGeneratedName (env : Environment) (name : Name) : Bool :=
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
    opaque, `extern` and `implemented_by` declarations (the elaborated backstop behind the
    source tokens, guard modules included), forbidden names, direct native reduction
    references and all transitive axioms. Lean records transitive
    axiom information for imported library interfaces. Lean's generated recursion code is checked against its
    safe original. The source guard covers tokens erased by elaboration. -/
public meta def declarationAudit (names : Array Name) : CoreM (Array String × Array (Name × Expr)) := do
  let env ← getEnv
  let mut errors := #[]
  let mut decisionBodies := #[]
  for name in names do
    let some info := env.find? name |
      errors := errors.push s!"declaration {name} was not found in the audit environment"
      continue
    let shortName := name.toString
    if shortName.endsWith "_zeuge" then
      errors := errors.push s!"{name} has a forbidden declaration suffix"
    if (info.isPartial || info.isUnsafe) && !hasCheckedRecursion env info then
      errors := errors.push s!"{name} has forbidden declaration safety"
    if info matches .opaqueInfo _ then
      errors := errors.push s!"{name} is opaque: opaque definitions are forbidden in core"
    if isExtern env name then
      errors := errors.push s!"{name} is extern: external definitions are forbidden in core"
    if (Lean.Compiler.getImplementedBy? env name).isSome then
      errors := errors.push s!"{name} has an implemented_by replacement: forbidden in core"
    let used := info.getUsedConstantsAsSet
    if used.contains `Lean.ofReduceBool then
      errors := errors.push s!"{name} depends on Lean.ofReduceBool"
    if !(← isGeneratedEquationLemma env name) then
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

/-- Whether the parent definition of a `_proof_` auxiliary is a well-founded recursion:
    its value runs through a `WellFounded.*` fixpoint, so its auxiliary is a termination
    proof. -/
private meta def parentIsWellFounded (env : Environment) (name : Name) : Bool :=
  let parent := match name with | .str p _ => p | _ => name
  [parent, privateToUserName parent].any fun p =>
    (env.find? p).any fun info =>
      (info.value? true).any fun v =>
        v.getUsedConstants.toList.any (fun c => (`WellFounded).isPrefixOf c)

/-- Whether the parent of a `_proof_` auxiliary is apparatus of a tier-1 definition itself:
    a well-founded recursion (termination proof), a `DecidableEq` definition (the
    `deriving DecidableEq` apparatus: `decEq` components and `instDecidable*` instances),
    or a definition extracting data by `Classical.choose` (its auxiliary is the unfolding
    apparatus of the choice pattern). A user tactic proof in an ordinary tier-1 definition
    has an ordinary parent and counts. -/
private meta def parentIsApparatus (env : Environment) (name : Name) : Bool :=
  if parentIsWellFounded env name then true
  else
    let parent := match name with | .str p _ => p | _ => name
    let parentLast := match parent with | .str _ s => s | _ => ""
    if parentLast == "decEq" || parentLast.startsWith "instDecidable" then true
    else
      [parent, privateToUserName parent].any fun p =>
        (env.find? p).any fun info =>
          (info.value? true).any fun v =>
            v.getUsedConstants.toList.any (fun c =>
              c == ``Classical.choose || c == ``Classical.choice)


/-- One embedded proof term: a `Prop`-typed argument (or `let` value) that is elaborated
    inline, not a reference to a constant or a bound variable. The cast machinery
    (`Eq.mpr`/`Eq.mp`/`cast`), the `GetElem` validity argument and the `Fin.mk` bound are
    definition-internal proof positions and are exempt; everything else stored in data
    position (a subtype component, a structure field, a `Decidable` instance built from a
    proof) is a proof in tier 1. -/
private meta def proofTermFinding (arg : Expr) (exempt : Bool) : MetaM (Array String) := do
  if exempt then return #[]
  let exemptShape := match arg with
    | .const .. | .fvar .. | .bvar .. | .lit .. | .sort .. | .proj .. => true
    | _ => false
  if exemptShape then return #[]
  let some ty ← tryCatchRuntimeEx (some <$> Lean.Meta.inferType arg) fun _ => pure none
    | return #[]
  if ← tryCatchRuntimeEx (Lean.Meta.isProp ty) fun _ => pure false then
    return #[s!"proof term of type {(ty.getAppFn.constName?.map (·.toString)).getD "?"} headed by {(arg.getAppFn.constName?.map (·.toString)).getD "?"}"]
  return #[]

private meta def embeddedProofs (env : Environment) (inDecidableInstance : Bool) :
    Nat → Expr → MetaM (Array String)
  | 0, _ => pure #[]
  | fuel + 1, e => do
    match e with
    | .app _ _ =>
      let headName := e.getAppFn.constName?
      let matcherHead := headName.any fun h =>
        match h with | .str _ s => auxNumbered "match_" s | _ => false
      let exemptParent := matcherHead || (headName.any fun h =>
        [``Eq.mpr, ``Eq.mp, ``cast, `GetElem.getElem, `Fin.mk,
         ``Classical.choose, ``Classical.choice].contains h ||
        (inDecidableInstance && [``Decidable.isTrue, ``Decidable.isFalse].contains h))
      let mut out ← embeddedProofs env inDecidableInstance fuel e.getAppFn
      for arg in e.getAppArgs do
        let mut skip := false
        if headName.any (fun h => (`WellFounded).isPrefixOf h) then
          let ty? ← tryCatchRuntimeEx (some <$> Lean.Meta.inferType arg) fun _ => pure none
          if let some ty := ty? then
            if ty.getAppFn.constName? == some `WellFounded then skip := true
        unless skip do
          -- A proof by reference to a generated `_proof_` helper is judged at the helper
          -- declaration (tier1ProofErrors): exempt here only when that helper's parent is
          -- itself apparatus, so a tactic proof in an ordinary definition is caught twice.
          let proofAuxExempt := match arg.getAppFn.constName? with
            | some h =>
              (match h with | .str _ s => auxNumbered "_proof_" s | _ => false) &&
                parentIsApparatus env h
            | none => false
          out := out ++ (← proofTermFinding arg (exemptParent || proofAuxExempt))
          out := out ++ (← embeddedProofs env inDecidableInstance fuel arg)
      return out
    | .lam n t b bi =>
      let inDomain ← embeddedProofs env inDecidableInstance fuel t
      let inBody ← Lean.Meta.withLocalDecl n bi t fun x => embeddedProofs env inDecidableInstance fuel (b.instantiate1 x)
      return inDomain ++ inBody
    | .forallE n t b bi =>
      let inDomain ← embeddedProofs env inDecidableInstance fuel t
      let inBody ← Lean.Meta.withLocalDecl n bi t fun x => embeddedProofs env inDecidableInstance fuel (b.instantiate1 x)
      return inDomain ++ inBody
    | .letE n t v b _ =>
      let inType ← embeddedProofs env inDecidableInstance fuel t
      let inValue ← embeddedProofs env inDecidableInstance fuel v
      let flag ← proofTermFinding v false
      let inBody ← Lean.Meta.withLocalDecl n .default t fun x => embeddedProofs env inDecidableInstance fuel (b.instantiate1 x)
      return inType ++ inValue ++ flag ++ inBody
    | .mdata _ b => embeddedProofs env inDecidableInstance fuel b
    | .proj _ _ b => embeddedProofs env inDecidableInstance fuel b
    | _ => pure #[]

private meta def tier1RunnableError (name : Name) (type : Expr) : Option String :=
  let last := match name with | .str _ s => s | _ => ""
  if last == "main" then
    some s!"{name} is a main declaration: tier 1 contains no runnable code (PERFECT-MODEL §7.1)"
  else if type.getForallBody.getAppFn.constName? == some `IO then
    some s!"{name} has an IO type: tier 1 contains no runnable code (PERFECT-MODEL §7.1)"
  else none

/-- Elaborated tier-1 hygiene: no theorem, no proof-valued definition or opaque, no embedded
    proof term, no `main`/`IO`, in a tier-1 module, whatever its source spelling. Names Lean
    generates itself (`registeredGeneratedName`, equation lemmas over a source-range-free
    registration, generated-looking names without source ranges) are exempt; a `_proof_`
    auxiliary counts unless it is the termination proof of a well-founded tier-1 definition.
    This is the backstop behind the lexical `declaresProof` rule in `Package.lean`.
    `instance` and `abbrev` elaborate to definitions, so a proof-valued instance is caught. -/
public meta def tier1ProofErrors (trusted : List Name) : MetaM (Array String) := do
  let env ← getEnv
  let mut errors := #[]
  for modName in trusted do
    match env.getModuleIdx? modName with
    | none =>
      errors := errors.push s!"tier-1 module {modName} is not imported in the audit environment"
    | some index =>
      for name in env.header.moduleData[index.toNat]!.constNames do
        if ← isGeneratedEquationLemma env name then continue
        if registeredGeneratedName env name then continue
        if name.hasMacroScopes && (← findDeclarationRanges? name).isNone then continue
        let some info := env.find? name |
          errors := errors.push s!"tier-1 name {name} of {modName} was not found in the audit environment"
          continue
        let last := match name with | .str _ s => s | _ => ""
        if auxNumbered "_proof_" last then
          let proofValued ← match info with
            | .thmInfo _ => pure true
            | .defnInfo d => proofValuedType env d.type
            | .opaqueInfo d => proofValuedType env d.type
            | _ => pure false
          if proofValued && !parentIsApparatus env name &&
              info.type.getForallBody.getAppFn.constName? != some `LawfulBEq then
            errors := errors.push s!"tier-1 module {modName} contains the proof helper {name} of a proposition: a proof in tier 1 (its proofs live in Core/Trusted/Proofs/)"
          continue
        if generatedLookingName name && (← findDeclarationRanges? name).isNone then continue
        match info with
        | .thmInfo _ =>
          errors := errors.push s!"tier-1 module {modName} proves {name}: tier 1 holds definitions and statements only (its proofs live in Core/Trusted/Proofs/)"
        | .defnInfo d =>
          if ← proofValuedType env d.type then
            errors := errors.push s!"tier-1 module {modName} defines the proof {name} of a proposition: a proof-valued definition is a theorem (tier 1 holds definitions and statements only)"
          if let some msg := tier1RunnableError name d.type then
            errors := errors.push s!"tier-1 module {modName}: {msg}"
          let inDecidableInstance := last.startsWith "instDecidable" ||
            (last == "decEq" && (match name with
              | .str p _ => match p with | .str _ s => s.startsWith "instDecidable" | _ => false
              | _ => false))
          let findings ← embeddedProofs env inDecidableInstance
            (d.value.approxDepth.toNat + 2) d.value
          unless findings.isEmpty do
            errors := errors.push s!"tier-1 module {modName} defines {name} with an embedded {findings[0]!}: proofs are leaves and live in Core/Trusted/Proofs/ (PERFECT-MODEL §6.9, §7)"
        | .opaqueInfo d =>
          if ← proofValuedType env d.type then
            errors := errors.push s!"tier-1 module {modName} defines the opaque proof {name} of a proposition"
          if let some msg := tier1RunnableError name d.type then
            errors := errors.push s!"tier-1 module {modName}: {msg}"
        | _ => pure ()
  return errors
end Gabbro.Core.Waechter
