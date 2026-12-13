module
public meta import Lean
public meta import Core.Waechter.Package
public meta import Core.Waechter.Table.EqnLemma
public meta import Core.Waechter.Table.EmbeddedProofs
public meta import Core.Waechter.Table.Generated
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

/-- Names Lean registers as generated itself, which a user cannot forge: projections,
    auxiliary recursors and no-confusion constructions. Equation lemmas are decided by
    `isGeneratedEquationLemma`. Macro scopes never exempt a declaration in the tier-1
    loop: a range-less macro-shaped name is judged like any other unless its parent, kind
    and type head verify it as generated apparatus (`verifiedGenerated`). -/
private meta def registeredGeneratedName (env : Environment) (name : Name) : Bool :=
  env.isProjectionFn name || isAuxRecursor env name || isNoConfusion env name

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
    tryCatchRuntimeEx (Lean.Meta.isProp result) fun _ => return true

/-- The head constant of an auxiliary's type after stripping binders, looking through one
    projection: a decreasing proof of a well-founded recursion can have the form
    `(invImage r wf).1 x y`, whose head is a projection, not a constant. -/
private meta def auxTypeHead (type : Expr) : Option Name :=
  let body := type.getForallBody
  match body.getAppFn.constName? with
  | some head => some head
  | none =>
    match body.getAppFn with
    | .proj _ _ target => target.getAppFn.constName?
    | _ => none

/-- Whether `e` contains an application headed by `head` with an argument headed by `argHead`,
    at fuel-bounded depth. -/
private meta def containsHeadedApp (head argHead : Name) : Nat → Expr → Bool
  | 0, _ => false
  | fuel + 1, e =>
    (e.getAppFn.constName? == some head &&
      e.getAppArgs.any (fun a => a.getAppFn.constName? == some argHead)) ||
    (match e with
     | .app f a => containsHeadedApp head argHead fuel f || containsHeadedApp head argHead fuel a
     | .lam _ t b _ =>
       containsHeadedApp head argHead fuel t || containsHeadedApp head argHead fuel b
     | .forallE _ t b _ =>
       containsHeadedApp head argHead fuel t || containsHeadedApp head argHead fuel b
     | .letE _ t v b _ =>
       containsHeadedApp head argHead fuel t || containsHeadedApp head argHead fuel v ||
         containsHeadedApp head argHead fuel b
     | .mdata _ b => containsHeadedApp head argHead fuel b
     | .proj _ _ b => containsHeadedApp head argHead fuel b
     | _ => false)

/-- The values of the parent definition of an auxiliary, under both its stored and its
    user-visible name. -/
private meta def parentValues (env : Environment) (name : Name) : List Expr :=
  let parent := match name with | .str p _ => p | _ => name
  [parent, privateToUserName parent].filterMap fun p =>
    (env.find? p).bind fun info => info.value? true

/-- Origin evidence for a generated auxiliary: it carries no source range and its parent
    definition stands in the same module (under the stored or the user-visible name).
    A user-written helper of that name carries a range and fails here. -/
private meta def sameModuleParentDef (env : Environment) (name : Name) : Bool :=
  let parent := match name with | .str p _ => p | _ => name
  let parentModule := (env.getModuleIdxFor? parent).or
    (env.getModuleIdxFor? (privateToUserName parent))
  match env.getModuleIdxFor? name, parentModule with
  | some a, some b =>
    a == b && ((env.find? parent).or (env.find? (privateToUserName parent))).any
      (fun info => match info with | .defnInfo _ => true | _ => false)
  | _, _ => false

/-- Whether a `_proof_` auxiliary genuinely originates from the compiler: no source
    range of its own and a parent definition in its own module. -/
private meta def proofAuxOriginOk (env : Environment) (name : Name) : MetaM Bool := do
  if (← findDeclarationRanges? name).isSome then return false
  return sameModuleParentDef env name

/-- Whether a `match_` head genuinely is the compiler-generated matcher of a definition
    in its own module: the constant table shows the parent definition in the same module
    (`matcherParentDef`) and the matcher itself carries no source range. -/
private meta def genuineMatcherHead (env : Environment) (head : Name) : MetaM Bool := do
  if !matcherParentDef env head then return false
  return (← findDeclarationRanges? head).isNone

/-- Whether the parent of a `_proof_` auxiliary is apparatus of a tier-1 definition itself,
    judged by the auxiliary's own type, not by constants the parent merely uses somewhere:
    a `DecidableEq` derivation (`decEq` components and `instDecidable*` instances), a
    termination argument (type headed by `Acc`, `WellFounded` or `InvImage`, or the decreasing
    `LT.lt` proof of a well-founded parent), or the existential (resp. non-emptiness) statement
    that the parent's `Classical.choose` (resp. `Classical.choice`) actually consumes. A tactic
    proof of any other proposition in a `choose`/well-founded parent counts, as does every
    auxiliary of an ordinary parent. -/
private meta def parentIsApparatus (env : Environment) (name : Name) (auxType : Expr) : Bool :=
  let parent := match name with | .str p _ => p | _ => name
  let parentLast := match parent with | .str _ s => s | _ => ""
  if parentLast == "decEq" || parentLast.startsWith "instDecidable" then
    -- Only the instance's own decision/equality types (the `False` head is a
    -- derived disequality branch `x = y → False`): a tactic proof of any other
    -- proposition in a `DecidableEq` body is a proof in tier 1, not apparatus.
    match auxTypeHead auxType with
    | some `Decidable | some `Eq | some `Iff | some `And | some `Or | some `Not => true
    | some `False => true
    | _ => false
  else
    match auxTypeHead auxType with
    | some `Acc | some `WellFounded | some `InvImage | some `invImage => true
    | some `Exists =>
      (parentValues env name).any fun v =>
        containsHeadedApp ``Classical.choose name (v.approxDepth.toNat + 2) v
    | some `Nonempty =>
      (parentValues env name).any fun v =>
        containsHeadedApp ``Classical.choice name (v.approxDepth.toNat + 2) v
    | some `LT.lt =>
      (parentValues env name).any fun v =>
        v.getUsedConstants.toList.any (fun c => (`WellFounded).isPrefixOf c)
    | _ => false


/-- One embedded proof term: a `Prop`-typed argument (or `let` value) that is elaborated
    inline, not a reference to a constant or a bound variable. The cast machinery
    (`Eq.mpr`/`Eq.mp`/`cast`), the `GetElem` validity argument, the `Fin.mk` bound and
    `Classical.choose`/`choice` arguments are proof positions too: they count unless the
    declaration is listed in `embeddedProofAllowlist` (`Table/EmbeddedProofs.lean`) with
    its reason. Everything else stored in data position (a subtype component, a structure
    field, a `Decidable` instance built from a proof) is a proof in tier 1. -/
private meta def proofTermFinding (arg : Expr) (exempt : Bool) : MetaM (Array String) := do
  if exempt then return #[]
  let exemptShape := match arg with
    | .const .. | .fvar .. | .bvar .. | .lit .. | .sort .. | .proj .. => true
    | _ => false
  if exemptShape then return #[]
  let some ty ← tryCatchRuntimeEx (some <$> Lean.Meta.inferType arg) fun _ => pure none
    | return #[s!"proof term headed by {(arg.getAppFn.constName?.map (·.toString)).getD "?"} whose type could not be determined (fail-closed)"]
  if ← tryCatchRuntimeEx (Lean.Meta.isProp ty) fun _ => pure true then
    return #[s!"proof term of type {(ty.getAppFn.constName?.map (·.toString)).getD "?"} headed by {(arg.getAppFn.constName?.map (·.toString)).getD "?"}"]
  return #[]

private meta def embeddedProofs (env : Environment) (inDecidableInstance : Bool)
    (declName : Name) : Nat → Expr → MetaM (Array String)
  | 0, _ => pure #[]
  | fuel + 1, e => do
    match e with
    | .app _ _ =>
      let headName := e.getAppFn.constName?
      let matcherHead ← match headName with
        | some h => genuineMatcherHead env h
        | none => pure false
      let machineryHead := headName.any fun h =>
        [``Eq.mpr, ``Eq.mp, ``cast, `GetElem.getElem, `Fin.mk,
         ``Classical.choose, ``Classical.choice].contains h
      let machineryListed := headName.any fun h =>
        (embeddedProofAllowlist.filterMap fun (d, hd, _) =>
          if d == declName then some hd else none).contains h
      let exemptParent := matcherHead ||
        (machineryHead && machineryListed) ||
        (inDecidableInstance && headName.any fun h =>
          [``Decidable.isTrue, ``Decidable.isFalse].contains h)
      let mut out ← embeddedProofs env inDecidableInstance declName fuel e.getAppFn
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
          let proofAuxExempt ← match arg.getAppFn.constName? with
            | some h =>
              if (match h with | .str _ s => auxNumbered "_proof_" s | _ => false) &&
                  (env.find? h).any (fun info => parentIsApparatus env h info.type) then
                proofAuxOriginOk env h
              else pure false
            | none => pure false
          out := out ++ (← proofTermFinding arg (exemptParent || proofAuxExempt))
          out := out ++ (← embeddedProofs env inDecidableInstance declName fuel arg)
      return out
    | .lam n t b bi =>
      let inDomain ← embeddedProofs env inDecidableInstance declName fuel t
      let inBody ← Lean.Meta.withLocalDecl n bi t fun x => embeddedProofs env inDecidableInstance declName fuel (b.instantiate1 x)
      return inDomain ++ inBody
    | .forallE n t b bi =>
      let inDomain ← embeddedProofs env inDecidableInstance declName fuel t
      let inBody ← Lean.Meta.withLocalDecl n bi t fun x => embeddedProofs env inDecidableInstance declName fuel (b.instantiate1 x)
      return inDomain ++ inBody
    | .letE n t v b _ =>
      let inType ← embeddedProofs env inDecidableInstance declName fuel t
      let inValue ← embeddedProofs env inDecidableInstance declName fuel v
      let flag ← proofTermFinding v false
      let inBody ← Lean.Meta.withLocalDecl n .default t fun x => embeddedProofs env inDecidableInstance declName fuel (b.instantiate1 x)
      return inType ++ inValue ++ flag ++ inBody
    | .mdata _ b => embeddedProofs env inDecidableInstance declName fuel b
    | .proj _ _ b => embeddedProofs env inDecidableInstance declName fuel b
    | _ => pure #[]

/-- The head constants of the cast-machinery applications in `e` that carry a proof term
    in an argument: one entry per measured proof position, counted exactly as
    `embeddedProofs` judges them. The tier-1 audit compares these counts against
    `embeddedProofAllowlist` (`Table/EmbeddedProofs.lean`). -/
public meta def machineryProofHeads (env : Environment) : Nat → Expr → MetaM (Array Name)
  | 0, _ => pure #[]
  | fuel + 1, e => do
    match e with
    | .app _ _ =>
      let headName := e.getAppFn.constName?
      let machineryHead := headName.any fun h =>
        [``Eq.mpr, ``Eq.mp, ``cast, `GetElem.getElem, `Fin.mk,
         ``Classical.choose, ``Classical.choice].contains h
      let mut out ← machineryProofHeads env fuel e.getAppFn
      for arg in e.getAppArgs do
        if machineryHead && !(← proofTermFinding arg false).isEmpty then
          out := out.push (headName.getD ``Eq.mpr)
        out := out ++ (← machineryProofHeads env fuel arg)
      return out
    | .lam n t b bi =>
      let inDomain ← machineryProofHeads env fuel t
      let inBody ← Lean.Meta.withLocalDecl n bi t fun x =>
        machineryProofHeads env fuel (b.instantiate1 x)
      return inDomain ++ inBody
    | .forallE n t b bi =>
      let inDomain ← machineryProofHeads env fuel t
      let inBody ← Lean.Meta.withLocalDecl n bi t fun x =>
        machineryProofHeads env fuel (b.instantiate1 x)
      return inDomain ++ inBody
    | .letE _n t v b _ =>
      let inType ← machineryProofHeads env fuel t
      let inValue ← machineryProofHeads env fuel v
      let inBody ← Lean.Meta.withLocalDecl _n .default t fun x =>
        machineryProofHeads env fuel (b.instantiate1 x)
      return inType ++ inValue ++ inBody
    | .mdata _ b => machineryProofHeads env fuel b
    | .proj _ _ b => machineryProofHeads env fuel b
    | _ => pure #[]

/-- Every `embeddedProofAllowlist` entry must name an existing definition and cover
    exactly the machinery proof positions that definition carries today: an entry for a
    missing definition, a duplicate entry, or a budget the definition does not use up
    (a position added or removed) fails the audit. -/
private meta def embeddedAllowanceErrors (env : Environment) : MetaM (Array String) := do
  let mut errors := #[]
  let mut seen : Std.HashSet (Name × Name) := {}
  for (decl, head, budget) in embeddedProofAllowlist do
    if seen.contains (decl, head) then
      errors := errors.push s!"duplicate embedded-proof exemption for {decl} under {head}"
    seen := seen.insert (decl, head)
    match env.find? decl with
    | none =>
      errors := errors.push s!"embedded-proof exemption names {decl}, which does not exist"
    | some (.defnInfo d) =>
      let heads ← machineryProofHeads env (d.value.approxDepth.toNat + 2) d.value
      let actual := (heads.filter (· == head)).size
      if actual != budget then
        errors := errors.push
          s!"embedded-proof exemption for {decl} under {head} covers {budget} position(s) but the definition carries {actual}: re-measure the exemption (Table/EmbeddedProofs.lean)"
    | some _ =>
      errors := errors.push s!"embedded-proof exemption {decl} is not a definition"
  return errors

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
    registration, generated-looking names without source ranges whose parent, kind and type
    head verify them as generated apparatus, `verifiedGenerated`) are exempt; macro scopes
    alone never exempt. A `_proof_` auxiliary counts unless its type is apparatus of its
    parent (`parentIsApparatus`: termination argument, choice-consumed existential,
    DecidableEq derivation of the instance's own decision/equality types). A proof term in
    a cast-machinery position counts unless the declaration is allow-listed with its
    reason (`embeddedProofAllowlist`).
    This is the backstop behind the lexical `declaresProof` rule in `Package.lean`.
    `instance` and `abbrev` elaborate to definitions, so a proof-valued instance is caught. -/
public meta def tier1ProofErrors (trusted : List Name) : MetaM (Array String) := do
  let env ← getEnv
  let mut errors := ← embeddedAllowanceErrors env
  for modName in trusted do
    match env.getModuleIdx? modName with
    | none =>
      errors := errors.push s!"tier-1 module {modName} is not imported in the audit environment"
    | some index =>
      for name in env.header.moduleData[index.toNat]!.constNames do
        if ← isGeneratedEquationLemma env name then continue
        if registeredGeneratedName env name then continue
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
          let originOk ← proofAuxOriginOk env name
          if proofValued && !originOk then
            errors := errors.push s!"tier-1 module {modName} contains the proof helper {name} of a proposition (type head {(info.type.getForallBody.getAppFn.constName?.map (·.toString)).getD "?"}), which carries a source range or has no parent definition in its own module: a proof in tier 1 (its proofs live in Core/Trusted/Proofs/)"
          else if proofValued && !parentIsApparatus env name info.type then
            errors := errors.push s!"tier-1 module {modName} contains the proof helper {name} of a proposition (type head {(info.type.getForallBody.getAppFn.constName?.map (·.toString)).getD "?"}): a proof in tier 1 (its proofs live in Core/Trusted/Proofs/)"
          continue
        if (← findDeclarationRanges? name).isNone && verifiedGenerated env name info then continue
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
          let findings ← embeddedProofs env inDecidableInstance name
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
