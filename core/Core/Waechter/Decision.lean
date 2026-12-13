module
public meta import Lean
meta import Lean.Elab.Task
public meta import Core.Waechter.Dependencies
public meta import Core.Waechter.Table.DataDecisions

open Lean Meta

namespace Gabbro.Core.Waechter

private meta def smallNatural (term : Expr) : MetaM Bool := do
  let mut term := term
  for successors in [:257] do
    term ← whnf term
    if let some value ← getNatValue? term then
      return value + successors ≤ 256
    let .app (.const ``Nat.succ _) inner := term | return false
    term := inner
  return false

private meta def smallEquality (type lhs rhs : Expr) : MetaM Bool := do
  let env ← getEnv
  let type ← whnf type
  let some typeName := type.getAppFn.constName? | return false
  if typeName == ``Nat then
    return (← smallNatural lhs) && (← smallNatural rhs)
  let some (.inductInfo info) := env.find? typeName | return false
  unless info.numParams == 0 && info.numIndices == 0 && info.ctors.length ≤ 16 do
    return false
  unless info.ctors.all (fun ctor => match env.find? ctor with
      | some (.ctorInfo c) => c.numFields == 0
      | _ => false) do
    return false
  let lhs ← whnf lhs
  let rhs ← whnf rhs
  return lhs.constName?.any info.ctors.contains && rhs.constName?.any info.ctors.contains

private meta def smallProposition (goal : Expr) : MetaM Bool := do
  if goal.hasLooseBVars || goal.hasFVar || goal.hasMVar then return false
  let mut pending := [goal]
  let mut parts := 0
  while let p :: rest := pending do
    pending := rest
    parts := parts + 1
    if parts > 128 then return false
    let p ← whnf p
    if let .forallE _ domain body _ := p then
      if body.hasLooseBVars then return false
      pending := domain :: body :: pending
      continue
    let args := p.getAppArgs
    match p.getAppFn.constName? with
    | some name =>
      if name == ``True || name == ``False then continue
      if name == ``And || name == ``Or || name == ``Iff then
        if let #[left, right] := args then
          pending := left :: right :: pending
          continue
      if name == ``Eq then
        if let #[type, lhs, rhs] := args then
          if ← smallEquality type lhs rhs then continue
      if name == ``Nat.le then
        if let #[lhs, rhs] := args then
          if (← smallNatural lhs) && (← smallNatural rhs) then continue
      return false
    | none => return false
  return true

private meta def checkGoal (goal : Expr) : MetaM Bool := do
  let start ← IO.getNumHeartbeats
  -- Budget the reduction that reveals the propositional structure independently for each goal.
  let small ← tryCatchRuntimeEx
      (withTheReader Core.Context (fun ctx =>
        { ctx with initHeartbeats := start, maxHeartbeats := 20000 }) <| smallProposition goal)
      fun _ => pure false
  return small && (← IO.getNumHeartbeats) - start ≤ 20000

private meta def decisionGoals (body : Expr) : Array Expr := runST fun world => do
  let goals ← ST.mkRef (σ := world) (#[] : Array Expr)
  body.forEach' (ω := world) fun expr => do
    if let .app (.app (.app (.const name _) goal) _) _ := expr then
      if name == ``of_decide_eq_true then
        goals.modify (·.push goal)
    return true
  goals.get

/-- The propositions of the `Decidable.decide` data terms in a body: `decide p` as a term
    (not the tactic) creates no `of_decide_eq_true`, so the proof check above never sees it. -/
private meta def dataDecisionGoals (body : Expr) : Array Expr := runST fun world => do
  let goals ← ST.mkRef (σ := world) (#[] : Array Expr)
  body.forEach' (ω := world) fun expr => do
    if let .app (.app (.const name _) goal) _ := expr then
      if name == ``Decidable.decide then
        goals.modify (·.push goal)
    return true
  goals.get

/-- Data decisions over closed propositions must lie in the small finite fragment, like
    decision proofs; a `decide p` whose proposition mentions a bound or free variable of the
    enclosing definition is open and stays free (its cost is the caller's). The exemption
    list (`Table/DataDecisions.lean`) is per goal, not per declaration: only the measured
    goal propositions are skipped, every entry must name an existing declaration, and an
    entry that frees no closed decision of an audited declaration fails the audit. The
    existence part runs only in the full audit (`full`, the `#check_core` path): a subset
    run (`#check_decisions`) cannot judge declarations of modules it did not load. -/
private meta def dataDecisionErrors (full : Bool)
    (proofs : Array (Name × Array Expr)) : MetaM (Array String) := do
  let env ← getEnv
  let mut errors := #[]
  if full then
    let mut named : Std.HashSet Name := {}
    for (name, _) in dataDecisionAllowlist do
      if named.contains name then continue
      named := named.insert name
      unless env.contains name do
        errors := errors.push s!"data-decision exemption names {name}, which does not exist"
  let present := proofs.map (·.1)
  let mut exempted : Std.HashSet (Name × UInt64) := {}
  let mut tested : Std.HashMap Expr Bool := {}
  for (name, goals) in proofs do
    for goal in goals do
      if goal.hasLooseBVars || goal.hasFVar || goal.hasMVar then continue
      let key := (name, hash goal)
      if dataDecisionAllowlist.contains key then
        exempted := exempted.insert key
        continue
      let allowed ← match tested[goal]? with
        | some result => pure result
        | none => do
          let result ← checkGoal goal
          tested := tested.insert goal result
          pure result
      unless allowed do
        errors := errors.push s!"data decision in {name} decides a proposition outside the small finite fragment"
        break
  for key in dataDecisionAllowlist do
    if present.contains key.1 && !exempted.contains key then
      errors := errors.push
        (s!"data-decision exemption {key.1} (goal hash {key.2}) frees no closed " ++
          s!"decision in the audited declarations: drop it or re-measure it")
  return errors

private meta def decisionErrors (proofs : Array (Name × Array Expr)) : MetaM (Array String) := do
  let mut errors := #[]
  let mut tested : Std.HashMap Expr Bool := {}
  for (name, goals) in proofs do
    for goal in goals do
      let allowed ← match tested[goal]? with
        | some result => pure result
        | none => do
          let result ← checkGoal goal
          tested := tested.insert goal result
          pure result
      unless allowed do
        errors := errors.push s!"decision proof in {name} has a goal outside the small finite fragment"
        break
  return errors

/-- Checks retained decision proofs and closed data decisions (`Decidable.decide` terms over
    closed propositions in definition values) with the original per-goal reduction budget.
    Batches run in declaration order internally. If a batch refuses a goal, repeat the
    ordered check with the package-wide cache of verdicts (reductions themselves are not
    cached across batches). -/
public meta def proofErrors (names : Array Name) (full : Bool := true) : MetaM (Array String) := do
  -- Adjacent names often share a module and a proof style. Interleave the batches
  -- to spread expensive proof families while preserving relative order within each batch.
  let batchCount := 12
  let mut batches : Array (Array Name) := Array.replicate batchCount #[]
  for i in [:names.size] do
    batches := batches.modify (i % batchCount) (·.push names[i]!)
  let tasks ← (batches.filter (!·.isEmpty)).mapM fun names => MetaM.asTask' do
    let (errors, bodies) ← declarationAudit names
    let proofs := bodies.map fun (name, body) => (name, decisionGoals body)
    let env ← getEnv
    let dataProofs := names.filterMap fun n =>
      ((env.find? n).bind fun info => info.value? true).map fun body => (n, dataDecisionGoals body)
    let refused := !(← decisionErrors proofs).isEmpty || !(← dataDecisionErrors full dataProofs).isEmpty
    return (errors, proofs, dataProofs, refused)
  let mut declarationErrors := #[]
  let mut proofs := #[]
  let mut dataProofs := #[]
  let mut refused := false
  for task in tasks do
    let (errors, checked, dataChecked, failed) ← withoutModifyingState task.get
    declarationErrors := declarationErrors ++ errors
    proofs := proofs ++ checked
    dataProofs := dataProofs ++ dataChecked
    refused := refused || failed
  if refused then
    let ordered := proofs.qsort fun (left, _) (right, _) => Name.lt left right
    let orderedData := dataProofs.qsort fun (left, _) (right, _) => Name.lt left right
    return declarationErrors ++ (← decisionErrors ordered) ++ (← dataDecisionErrors full orderedData)
  return declarationErrors

end Gabbro.Core.Waechter
