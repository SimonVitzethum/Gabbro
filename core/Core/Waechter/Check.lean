module
public meta import Lean
meta import Lean.Elab.Task
public meta import Core.Waechter.AussagePins
public meta import Core.Waechter.AussagenErweitert
public meta import Core.Waechter.Binder
public meta import Core.Waechter.Closing
public meta import Core.Waechter.Decision
public meta import Core.Waechter.Pins
public meta import Core.Waechter.PinTable
public meta import Core.Waechter.Registry
public meta import Core.Waechter.Safety
public meta import Core.Waechter.Semantics

public meta import Core.Waechter.CheckConfig

open Lean Elab Command

namespace Gabbro.Core.Waechter

/-- One guard phase on its own heartbeat budget. A phase that runs out reports itself by name as an
    finding (through `fallback`: an error, information only for the information-only Regel S); it never
    aborts the other phases. -/
private meta def phaseWith {α : Type} (label : String) (fallback : String → α) (x : MetaM α) : MetaM α :=
  tryCatchRuntimeEx (Core.withCurrHeartbeats x) fun e => do
    return fallback s!"guard phase {label} exceeded its heartbeat budget: {← e.toMessageData.toString}"

private meta def phase (label : String) (x : MetaM (Array String)) : MetaM (Array String) :=
  phaseWith label (fun m => #[m]) x

private meta def pins : Array (Name × UInt64) := pinTable

private meta def safety : Array Name := #[]

/-- The checker of the language is a relation over programs defined by rules; it may not depend on the
    executions of the base machines. It enters with the model `M₀`; until then it has no names. -/
private meta def acceptance : AcceptanceSpec := {
  acceptance := #[]
  syntaxModules := #[`Core.Ast, `Core.Trusted.Token, `Core.Trusted.Decl.Lexeme]
  idealModules := #[`Core.Trusted.Ideal]
  catalogueModules := #[`Core.Katalog]
  forbiddenModules := #[`Core.Trusted.Code, `Core.Trusted.Axiomatic.Thread, `Core.Trusted.Proofs] }

private meta def wildcardRoots : Array Name := #[]
private meta def catalogueKinds : Array ClosedKinds := #[]
private meta def closing : Option ClosingSpec := none

/-- The goal statement, whose closure is treated like a named statement. -/
private meta def zielRoots : Array Name := #[`Gabbro.Core.Goal.GabbroGoal]

private meta def sourceBatches (items : Array Source) : Array (Array Source) := Id.run do
  let batchCount := 12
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

/-- A goal theorem has exactly the shape `GabbroGoal M` (found by type shape, whatever its name): the catalogue of rows is the one of the trusted base
    (`catalogue`), not chosen by the theorem, and its only premises are the hardware rows and the
    fairness of hardware and host that `GabbroGoal` names (PERFECT-MODEL §8.6 item 6). Its model is
    computed: no Core definition the model uses is noncomputable or replaced by other code
    (`implemented_by`, `extern`), so the checker and the elaboration are functions the compiler runs, and a
    checker cannot be a proposition about the runs of the program. -/
private meta def lastComponent (name : Name) : String :=
  match name with
  | .str _ s => s
  | _ => ""

/-- The eleven goal theorems of PERFECT-MODEL §2.1 beside `gabbro_goal`, with the head form
    their elaborated type must carry. A theorem under one of these names must carry exactly one
    application of its form constant, with no premise binder of its own before it (as for
    `gabbro_goal` above): a premise would weaken the goal under a trusted name. -/
private meta def expectedGoalForms : List (String × String) :=
  [("gabbro_ni", "GabbroNIForm"), ("gabbro_safety", "GabbroSafetyForm"),
   ("gabbro_faults", "GabbroFaultsForm"), ("gabbro_compose", "GabbroComposeForm"),
   ("gabbro_deterministic", "GabbroDeterministicForm"), ("gabbro_attested", "GabbroAttestedForm"),
   ("gabbro_dp", "GabbroDPForm"), ("gabbro_confined", "GabbroConfinedForm"),
   ("gabbro_portable", "GabbroPortableForm"), ("gabbro_sc", "GabbroSCForm")]

private meta def goalShapeErrors (env : Environment) (closingActive : Bool)
    (decls : Array Name) : Array String :=
  decls.flatMap fun name =>
    match env.find? name with
    | some ci =>
      if ci.type.getForallBody.getAppFn.constName? == some `Gabbro.Core.Goal.GabbroGoal then
        if (match ci.type with | .forallE .. => true | _ => false) then
          #[s!"{name} does not have the shape GabbroGoal M: a goal theorem has no premise beyond the hardware rows and the fairness of hardware and host"]
        else
          let model := ci.type.getAppArgs.back?.getD (.sort .zero)
          let (defs, overflow) := coreDefinitionsOf env model
          (if closingActive then #[] else #[s!"{name} is a goal theorem but the closing guard is inactive: activate it before a goal theorem exists (PERFECT-MODEL §6.4)"]) ++
          (if overflow then #[s!"{name}: the model's definition closure exceeds the audit budget; raise the budget deliberately, never audit part of a model"] else #[]) ++
          defs.filterMap fun d =>
            if isNoncomputable env d || (Compiler.getImplementedBy? env d).isSome || isExtern env d then
              some s!"{name}: the model uses {d}, which is not computed; the checker and the elaboration are computed functions"
            else none
      else if (expectedGoalForms.find? (·.1 == lastComponent name)).any
          (fun (_, form) => (match ci.type with | .forallE .. => true | _ => false) ||
            !((ci.type.getAppFn.constName?.map lastComponent).getD "" == form)) then
        let form := (expectedGoalForms.find? (·.1 == lastComponent name)).get!.2
        #[s!"{name} does not have the shape {form} M: a goal theorem under this name must carry exactly this form (PERFECT-MODEL §2.1)"]
      else if lastComponent name == "gabbro_safety" && safety.isEmpty then
        #[s!"gabbro_safety exists but the safety roots are empty: register the six safety properties (PERFECT-MODEL §6.3)"]
      else if lastComponent name == "gabbro_goal" then
        #[s!"{name} does not have the shape GabbroGoal M: a goal theorem has no premise beyond the hardware rows and the fairness of hardware and host"]
      else #[]
    | none => #[]

/-- The explicit binder types of a type, outermost first. -/
private meta def explicitBinderTypes : Expr → List Expr
  | .forallE _ d b bi => (if bi.isExplicit then [d] else []) ++ explicitBinderTypes b
  | _ => []

/-- Only the base machines and libAB define steps: outside `Core/Trusted` and libAB no inductive
    proposition relates two values of one type of `Core` (a relation between states is a step or a run of
    a machine beside A and B), whatever its name (PERFECT-MODEL §8.6 item 8). -/
private meta def stateMachineErrors (env : Environment) (decls : Array Name) : Array String :=
  decls.filterMap fun name =>
    match env.find? name, env.getModuleIdxFor? name with
    | some (.inductInfo iv), some idx =>
      let mod := env.header.modules[idx.toNat]!.module
      if (`Core.Trusted).isPrefixOf mod || (`Core.Katalog.Rows.LibAB).isPrefixOf mod then none
      else if !(iv.type.getForallBody).isProp then none
      else
        let tys := (explicitBinderTypes iv.type).filter fun d =>
          !d.hasLooseBVars && match d.getAppFn.constName? with
            | some n => (`Gabbro.Core).isPrefixOf n
            | none => false
        if tys.any (fun d => (tys.filter (· == d)).length ≥ 2) then
          some s!"{name} in {mod} relates two values of one type of Core: states and steps live only on A, B and libAB"
        else none
    | _, _ => none

/-- Audits the source inventory and private compiled declarations at the root, so coverage
    does not depend on each module opting in. -/
elab "#check_core" : command => do
  let started ← IO.monoMsNow
  let root ← IO.FS.realPath (← getFileName)
  let (sources, layoutErrors) ← readCoreSources root
  let imported ← getEnv
  let scans := (sourceBatches sources).map fun batch =>
    Task.spawn fun _ => batch.map fun source => (source, auditSource imported source)
  let (hygiene, reached) := packageErrors sources
  -- An orphan need not have any compiled artifact. Check the reached modules without it.
  let reachableSources := sources.filter (reached.contains ·.moduleName)
  let env ← auditEnvironment imported reachableSources
  let scanned := scans.flatMap (·.get)
  let mut errors := layoutErrors ++ hygiene ++ (scanned.flatMap (·.2.errors)) ++
    trustedClosureErrors env trustedBaseModules trustedPureModules
  let env := withAxiomSummaries (env.setExporting false)
  let elaboratedErrors ← liftTermElabM <| withEnv env do
    let declarationTask ← Meta.MetaM.asTask' (phase "decision proofs" (proofErrors (coreDeclarations env)))
    let roots := pins.map (·.1) ++ acceptance.acceptance ++ acceptance.ideal ++ safety ++ wildcardRoots ++ zielRoots
    let closingRoots := closing.toArray.flatMap fun spec => #[spec.shape, spec.frame]
    let index := indexDependencies env roots closingRoots (closing.map (·.trustedRoots) |>.getD {})
    -- The pin hashes walk the closure of every pin; run them on their own threads so that the
    -- command's heartbeat budget does not grow with the number of pins.
    let pinTask := Task.spawn fun _ => pinErrors env index pins
    let aussageTask := Task.spawn fun _ => aussagePinErrors env index pins
    let dependencyErrors := compiledImportErrors env ++ pinTask.get ++ acceptanceErrors env index acceptance
      ++ safetyErrors env index safety ++ aussageTask.get ++ goalShapeErrors env closing.isSome (coreDeclarations env) ++ stateMachineErrors env (coreDeclarations env)
    let pinNames := pins.map (·.1)
    let mut errors ← phase "registry"
      (registryErrors registry scopedEntries pinNames closing.isSome constructorSchemas)
    let auxiliary := auxiliaryEntries ++ openAuxiliaryEntries.map (fun (form, packet) => ⟨form, packet, none⟩)
    let covered : Array Name := #[]
    errors := errors ++ (← phase "auxiliary registry" (auxiliaryRegistryErrors auxiliary pinNames closing.isSome covered))
    errors := errors ++ (← phase "flow registry" (auxiliaryRegistryErrors flowEntries pinNames closing.isSome #[]))
    errors := errors ++ (← phase "semantics" (semanticsErrors index wildcardRoots catalogueKinds scanned))
    let mut coveredNames : Std.HashSet Name := {}
    for (root, _) in pins do
      coveredNames := coveredNames.insert root
      for name in index.closure root do
        coveredNames := coveredNames.insert name
    let binderTask ← Meta.MetaM.asTask' (phaseWith "binder" (fun m => (⟨#[m], #[]⟩ : BinderFindings))
      (binderFindings env (coveredNames.contains ·) closing.isSome))
    let binder ← withoutModifyingState binderTask.get
    errors := errors ++ binder.errors
    unless binder.infos.isEmpty do
      logInfo m!"statement findings ({binder.infos.size}):\n{String.intercalate "\n" binder.infos.toList}"
    -- Regel S and Regel N share one task and the already computed closures, so the heartbeat
    -- budget does not grow with the number of rules.
    let erweitertTask ← Meta.MetaM.asTask' do
      let struktur ← phase "Regel S (pins)" (strukturPropInfos env index (pins.map (·.1)))
      let waisen ← phase "Regel S (orphans)" (strukturPropWaisenInfos env (coveredNames.contains ·))
      let (namenlosFehler, namenlosInfos) ← phaseWith "Regel N" (fun m => (#[m], #[]))
        (namenloseAussageFehlerUndInfos env index zielRoots (coveredNames.contains ·))
      return (struktur ++ waisen, namenlosFehler, namenlosInfos)
    let (strukturInfos, namenlosFehler, namenlosInfos) ← withoutModifyingState erweitertTask.get
    errors := errors ++ namenlosFehler
    let strukturTimeouts := strukturInfos.filter (·.contains "could not be scanned")
    errors := errors ++ strukturTimeouts
    let strukturRest := strukturInfos.filter (fun s => !s.contains "could not be scanned")
    unless strukturRest.isEmpty do
      logInfo m!"statement structure findings ({strukturRest.size}):\n{String.intercalate "\n" strukturRest.toList}"
    unless namenlosInfos.isEmpty do
      logInfo m!"unnamed statement findings ({namenlosInfos.size}):\n{String.intercalate "\n" namenlosInfos.toList}"
    errors := errors ++ (← phase "tier-1 proofs" (tier1ProofErrors trustedBaseModules))
    if let some spec := closing then
      errors := errors ++ (← phase "closing" (closingErrors spec pins (imported.setExporting true) index))
    return dependencyErrors ++ (← withoutModifyingState declarationTask.get) ++ errors
  errors := errors ++ elaboratedErrors
  for error in errors do
    logError error
  logInfo m!"Core guards ran in {(← IO.monoMsNow) - started} ms"

end Gabbro.Core.Waechter
