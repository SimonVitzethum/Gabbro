module
public meta import Lean
meta import Lean.Elab.Task
public meta import Core.Waechter.AussagePins
public meta import Core.Waechter.AussagenErweitert
public meta import Core.Waechter.Binder
public meta import Core.Waechter.Decision
public meta import Core.Waechter.Pins
public meta import Core.Waechter.PinTable
public meta import Core.Waechter.Safety

public meta import Core.Waechter.CheckConfig
public meta import Core.Waechter.Table.ValueRelations
public import Core.Trusted.Properties2

open Lean Elab Command

namespace Gabbro.Core.Waechter

/-- One guard phase on its own heartbeat budget. A phase that runs out reports itself by name as a
    finding (through `fallback`); it never aborts the other phases. -/
private meta def phaseWith {α : Type} (label : String) (fallback : String → α) (x : MetaM α) : MetaM α :=
  tryCatchRuntimeEx (Core.withCurrHeartbeats x) fun e => do
    return fallback s!"guard phase {label} exceeded its heartbeat budget: {← e.toMessageData.toString}"

private meta def phase (label : String) (x : MetaM (Array String)) : MetaM (Array String) :=
  phaseWith label (fun m => #[m]) x

/-- A guard phase that is computed without the elaborator, on a thread of its own; its time goes into `times`. -/
private meta def apart {α : Type} (times : IO.Ref (Array (String × Nat))) (label : String) (x : Unit → α) :
    IO (Task (Except IO.Error α)) :=
  IO.asTask do
    let started ← IO.monoMsNow
    let result ← IO.lazyPure x
    times.modify (·.push (label, (← IO.monoMsNow) - started))
    return result

/-- A guard phase of the elaborator on a thread of its own; its time goes into `times`. -/
private meta def beside {α : Type} (times : IO.Ref (Array (String × Nat))) (label : String) (x : MetaM α) :
    MetaM (Task (MetaM α)) :=
  Meta.MetaM.asTask' do
    let started ← IO.monoMsNow
    let result ← x
    times.modify (·.push (label, (← IO.monoMsNow) - started))
    return result

private meta def pins : Array (Name × UInt64) := pinTable

/-- The safety roots of PERFECT-MODEL §2.2 that exist in `core/` today (the definitions of
    `Core.Trusted.Properties`). `InvariantsPreserved` is registered by `Safety.lean`'s draft
    check the day its definition lands. -/
private meta def safety : Array Name := #[
  `Gabbro.Core.Ref.MemorySafe,
  `Gabbro.Core.Ref.RaceFree,
  `Gabbro.Core.Ref.ToctouFree,
  `Gabbro.Core.Ref.LeakFree,
  `Gabbro.Core.Ref.CryptoHygienic]

/-- The goal statement, whose closure is treated like a named statement. -/
private meta def zielRoots : Array Name := #[`Gabbro.Core.Goal.GabbroGoal, `Gabbro.Core.Goal.GabbroLegs]

private meta def sourceBatches (items : Array Source) : Array (Array Source) := Id.run do
  let batchCount := 64
  let batchSize := max 1 ((items.size + batchCount - 1) / batchCount)
  let mut batches := #[]
  for batch in [:batchCount] do
    let start := batch * batchSize
    if start >= items.size then break
    batches := batches.push (items.extract start (start + batchSize))
  return batches

/-- The Core definitions a term uses, transitively through the values of definitions (opaque definitions
    included: an opaque helper hides its body from the kernel checker of the build, not from this audit).
    The second component reports that the audit budget ran out with work left: silently auditing part of a
    model is not auditing it. -/
private meta def coreDefinitionsOf (env : Environment) (e : Expr) : Array Name × Bool := Id.run do
  let mut seen : NameSet := {}
  let mut out := #[]
  let mut todo := e.getUsedConstants.toList
  for _ in [:1000000] do
    match todo with
    | [] => break
    | n :: rest =>
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      let inCore := match env.getModuleIdxFor? n with
        | some idx => isCoreModule env.header.modules[idx.toNat]!.module
        | none => true
      if !inCore then continue
      match env.find? n with
      | some (.defnInfo dv) =>
        out := out.push n
        todo := dv.value.getUsedConstants.toList ++ todo
      | some (.opaqueInfo ov) =>
        out := out.push n
        todo := ov.value.getUsedConstants.toList ++ todo
      | _ => pure ()
  return (out, !todo.isEmpty)

private meta def modelComputabilityErrors (env : Environment) (name : Name) (model : Expr) :
    Array String :=
  let (defs, overflow) := coreDefinitionsOf env model
  (if overflow then #[s!"{name}: the model's definition closure exceeds the audit budget; raise the budget deliberately, never audit part of a model"] else #[]) ++
  defs.filterMap fun d =>
    if isNoncomputable env d || (Compiler.getImplementedBy? env d).isSome || isExtern env d then
      some s!"{name}: the model uses {d}, which is not computed; the checker and the elaboration are computed functions"
    else none

/-- A goal theorem says `GabbroGoal M` or, for a stage of the language too small for `NonVacuous`, `GabbroLegs M`, for a
    model `M` that is a closed term, found by the shape of its type whatever its name. It has no premise: the catalogue of
    rows is the one of the trusted base, and the hardware rows and the fairness are named inside the statement
    (PERFECT-MODEL §8.6 item 6). Its model is computed: no Core definition it uses is noncomputable or replaced by other
    code (`implemented_by`, `extern`), so a checker cannot be a proposition about the runs of the program. A lemma about
    the legs of every model with some property is no goal theorem; `GabbroGoal` is never the conclusion of one. -/
private meta def goalShapeErrors (env : Environment) (decls : Array Name) : Array String :=
  decls.flatMap fun name =>
    match env.find? name with
    | some ci =>
      let body := ci.type.getForallBody
      let head := body.getAppFn.constName?
      if head == some `Gabbro.Core.Goal.GabbroGoal || head == some `Gabbro.Core.Goal.GabbroLegs then
        let model := body.getAppArgs.back?.getD (.sort .zero)
        if ci.type.isForall then
          if head == some `Gabbro.Core.Goal.GabbroLegs && model.isBVar then #[]
          else #[s!"{name} proves the goal under a premise: a goal theorem has none of its own"]
        else modelComputabilityErrors env name model
      else #[]
    | none => #[s!"goal declaration {name} was not found in the audit environment"]

/-- The binder types of a type, all binders outermost first. -/
private meta def allBinderTypes : Expr → List Expr
  | .forallE _ d b _ => d :: allBinderTypes b
  | _ => []

/-- Closed binder types headed by a constant of `Core`. -/
private meta def coreBinderFilter (tys : List Expr) : List Expr :=
  tys.filter fun d =>
    !d.hasLooseBVars && match d.getAppFn.constName? with
      | some n => (`Gabbro.Core).isPrefixOf n
      | none => false

private meta def hasDuplicateCoreType (tys : List Expr) : Bool :=
  let core := coreBinderFilter tys
  core.any (fun d => (core.filter (· == d)).length ≥ 2)

/-- Only the base machines and libAB define steps: outside `Core/Trusted`, libAB and `Core/Lang`
    (whose relations no trusted module and no goal can import, `machineModuleAllowed`) no
    declaration relates two values of one type of `Core` (a relation between states is a step
    or a run of a machine beside A and B), whatever its name (PERFECT-MODEL §8.6 item 8).
    Checked on every sort (`Prop` and `Type` alike): an inductive's own binders (implicit ones
    count: a relation over implicit parameters is a relation), the
    constructor fields of a proposition-valued inductive (a two-valued step hides its second
    value there, not in the inductive's binders; fields of `Type` inductives are data, not a
    relation, and stay free), and a proposition-valued definition's binders by the
    elaborator's proposition test. -/
private meta def stateMachineErrors (env : Environment) (decls : Array Name) : MetaM (Array String) := do
  let mut errors := #[]
  for allowed in valueRelationAllowlist do
    unless env.contains allowed do
      errors := errors.push s!"value-relation allowlist names {allowed}, which does not exist"
    match env.find? allowed with
    | some (.defnInfo d) =>
      let propResult ← Lean.Meta.forallTelescope d.type fun _ result =>
        if result.isProp then pure true
        else tryCatchRuntimeEx (Lean.Meta.isProp result) fun _ => pure false
      unless propResult && hasDuplicateCoreType (allBinderTypes d.type) do
        errors := errors.push
          (s!"value-relation exemption {allowed} is not a proposition-valued " ++
            s!"definition relating two values of one type of Core (Table/ValueRelations.lean)")
    | _ =>
      errors := errors.push s!"value-relation exemption {allowed} is not a definition"
  for name in decls do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.modules[idx.toNat]!.module
    if machineModuleAllowed mod then continue
    if valueRelationAllowlist.contains name then continue
    match env.find? name with
    | some (.inductInfo iv) =>
      if hasDuplicateCoreType (allBinderTypes iv.type) then
        errors := errors.push s!"{name} in {mod} relates two values of one type of Core: states and steps live only on A, B and libAB"
      else if (iv.type.getForallBody).isProp then
        for ctor in iv.ctors do
          let some (.ctorInfo cv) := env.find? ctor | continue
          if hasDuplicateCoreType ((allBinderTypes cv.type).drop iv.numParams) then
            errors := errors.push s!"{name} in {mod} relates two values of one type of Core through the fields of {ctor}: states and steps live only on A, B and libAB"
            break
    | some (.defnInfo d) =>
      if hasDuplicateCoreType (allBinderTypes d.type) then
        let isPropResult ← Lean.Meta.forallTelescope d.type fun _ result =>
          if result.isProp then pure true
          else tryCatchRuntimeEx (Lean.Meta.isProp result) fun _ => pure false
        if isPropResult then
          errors := errors.push s!"{name} in {mod} relates two values of one type of Core: states and steps live only on A, B and libAB"
    | _ => pure ()
  return errors

/-- Audits the source inventory and private compiled declarations at the root, so coverage
    does not depend on each module opting in. -/
elab "#check_core" : command => do
  let started ← IO.monoMsNow
  let root ← IO.FS.realPath (← getFileName)
  let (sources, layoutErrors) ← readCoreSources root
  let imported ← getEnv
  -- The audit environment excludes the package root module itself, so a declaration
  -- written in Core.lean before `#check_core` would escape the elaborated audit; the
  -- lexical root rule in `packageErrors` refuses the spelling, and this refuses any
  -- constant the root module nevertheless carries.
  let rootDeclErrors := imported.constants.fold (init := (#[] : Array String)) fun acc n _ =>
    match imported.getModuleIdxFor? n with
    | some i =>
        if imported.header.modules[i.toNat]!.module == `Core then
          acc.push s!"declaration {n} in the package root Core.lean: the root holds only imports and #check_core, so that every declaration stands in an audited module"
        else acc
    | none =>
        -- A constant without a module index was declared in the root module itself
        -- during this elaboration (imported constants all carry their module index).
        acc.push s!"declaration {n} in the package root Core.lean: the root holds only imports and #check_core, so that every declaration stands in an audited module"
  let scans := (sourceBatches sources).map fun batch =>
    Task.spawn fun _ => batch.map fun source => (source, auditSource imported source)
  let readAt := (← IO.monoMsNow) - started
  let (hygiene, reached) := packageErrors sources
  -- An orphan need not have any compiled artifact. Check the reached modules without it.
  let reachableSources := sources.filter (reached.contains ·.moduleName)
  let env ← auditEnvironment imported reachableSources
  let loadedAt := (← IO.monoMsNow) - started
  let scanned := scans.flatMap (·.get)
  let scannedAt := (← IO.monoMsNow) - started
  let mut errors := layoutErrors ++ hygiene ++ rootDeclErrors ++ (scanned.flatMap (·.2.errors)) ++
    trustedClosureErrors env trustedPureModules trustedPureModules
  let times ← IO.mkRef (#[("read at", readAt), ("loaded at", loadedAt), ("scanned at", scannedAt),
    ("sources, done at", (← IO.monoMsNow) - started)] : Array (String × Nat))
  let env := withAxiomSummaries (env.setExporting false)
  let elaboratedErrors ← liftTermElabM <| withEnv env do
    -- Every phase reads the same environment and none reads the result of another, so all of them run side by side;
    -- the findings are put together in a fixed order below. The dependency index and the names are computed once.
    let declarations := coreDeclarations env
    let declarationTask ← beside times "decision proofs" (phase "decision proofs" (proofErrors declarations))
    let stateMachineTask ← beside times "state machines" (phase "state machines" (stateMachineErrors env declarations))
    let tier1Task ← beside times "tier-1 proofs" (phase "tier-1 proofs" (tier1ProofErrors trustedPureModules))
    let importTask ← apart times "imports" fun _ => compiledImportErrors env
    let shapeTask ← apart times "goal shape" fun _ => goalShapeErrors env declarations
    let roots := pins.map (·.1) ++ safety ++ zielRoots
    let index := indexDependencies env roots
    times.modify (·.push ("names and index, done at", (← IO.monoMsNow) - started))
    let pinTask ← apart times "pins" fun _ => pinErrors env index pins
    let companionTask ← apart times "companions" fun _ => companionTypeErrors env pins
    let safetyTask ← apart times "safety" fun _ => safetyErrors env index safety
    let aussageTask ← beside times "statement pins" (phase "statement pins" (aussagePinErrors env index pins))
    let mut coveredNames : Std.HashSet Name := {}
    for (root, _) in pins do
      coveredNames := coveredNames.insert root
      for name in index.closure root do
        coveredNames := coveredNames.insert name
    let covered := coveredNames
    let binderTask ← beside times "binder" (phaseWith "binder" (fun m => (⟨#[m], #[]⟩ : BinderFindings))
      (binderFindings env (covered.contains ·)))
    let strukturTask ← beside times "Regel S (pins)"
      (phase "Regel S (pins)" (strukturPropInfos env index (pins.map (·.1))))
    let waisenTask ← beside times "Regel S (orphans)"
      (phase "Regel S (orphans)" (strukturPropWaisenInfos env (covered.contains ·)))
    let namenlosTask ← beside times "Regel N" (phaseWith "Regel N" (fun m => (#[m], #[]))
      (namenloseAussageFehlerUndInfos env index zielRoots (covered.contains ·)))
    let erlaubtTask ← beside times "Regel S (allowlist)"
      (phase "Regel S (allowlist)" (strukturPropErlaubtFehler env))
    let dependencyErrors := (← IO.ofExcept importTask.get) ++ (← IO.ofExcept pinTask.get) ++
      (← IO.ofExcept companionTask.get) ++ (← IO.ofExcept safetyTask.get) ++ (← IO.ofExcept shapeTask.get)
    let aussageErrors ← withoutModifyingState aussageTask.get
    let stateMachineErrs ← withoutModifyingState stateMachineTask.get
    let mut errors : Array String := #[]
    let binder ← withoutModifyingState binderTask.get
    errors := errors ++ binder.errors
    -- Strict binder findings (tier 1 and the correctness namespace) already stand in
    -- `binder.errors`, scan timeouts included; the remaining infos keep the information-only
    -- policy for statements outside tier 1 (`Binder.lean`), so no info is promoted here. A
    -- timeout of the whole binder phase is an error through the phase fallback above.
    unless binder.infos.isEmpty do
      logInfo m!"statement findings ({binder.infos.size}):\n{String.intercalate "\n" binder.infos.toList}"
    let strukturInfos := (← withoutModifyingState strukturTask.get) ++ (← withoutModifyingState waisenTask.get)
    let (namenlosFehler, namenlosInfos) ← withoutModifyingState namenlosTask.get
    let erlaubtFehler ← withoutModifyingState erlaubtTask.get
    errors := errors ++ namenlosFehler ++ erlaubtFehler
    -- A Regel S finding that a structure could not be scanned (heartbeat), that a field type
    -- exceeds the depth bound of the proposition test, or that a whole Regel S phase exceeded
    -- its heartbeat budget is an error, never information: an unscanned structure must not
    -- pass as a clean scan. The remaining Regel S findings stay information.
    let strukturIsError : String → Bool := fun s =>
      s.contains "could not be scanned" || s.contains "depth bound" ||
        s.contains "exceeded its heartbeat budget"
    let strukturErrors := strukturInfos.filter strukturIsError
    errors := errors ++ strukturErrors
    let strukturRest := strukturInfos.filter (fun s => !strukturIsError s)
    unless strukturRest.isEmpty do
      logInfo m!"statement structure findings ({strukturRest.size}):\n{String.intercalate "\n" strukturRest.toList}"
    let namenlosTimeouts := namenlosInfos.filter (·.contains "could not be scanned")
    errors := errors ++ namenlosTimeouts
    let namenlosRest := namenlosInfos.filter (fun s => !s.contains "could not be scanned")
    unless namenlosRest.isEmpty do
      logInfo m!"unnamed statement findings ({namenlosRest.size}):\n{String.intercalate "\n" namenlosRest.toList}"
    errors := errors ++ (← withoutModifyingState tier1Task.get)
    return dependencyErrors ++ aussageErrors ++ stateMachineErrs ++ (← withoutModifyingState declarationTask.get) ++ errors
  errors := errors ++ elaboratedErrors
  for error in errors do
    logError error
  let listed := (← times.get).toList.map fun (label, ms) => s!"{label} {ms}"
  logInfo m!"Guard phases (ms): {String.intercalate ", " listed}"
  logInfo m!"Core guards ran in {(← IO.monoMsNow) - started} ms"

end Gabbro.Core.Waechter
