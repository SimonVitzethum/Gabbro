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

/-- Per-candidate node budget for the helper-decider scan below: a candidate body larger
    than this contributes only the binder goals found within the budget. -/
private meta def helperDeciderScanBudget : Nat := 20000

/-- Total node budget for helper-decider discovery over all round candidates. -/
private meta def helperDeciderTotalBudget : Nat := 4000000

/-- Distinct candidate budget for helper-decider discovery. -/
private meta def helperDeciderCandidateBudget : Nat := 12000

/-- Transitivity depth: a helper calling a helper calling a helper calling `decide`. -/
private meta def helperDeciderDepth : Nat := 4

private meta def leadingLambdaDomains (e : Expr) : Array Expr := Id.run do
  let mut domains := #[]
  let mut cur := e
  for _ in [:64] do
    match cur with
    | .lam _ domain body _ =>
        domains := domains.push domain
        cur := body
    | .mdata _ body => cur := body
    | _ => return domains
  return domains

private meta def isSortExpr (e : Expr) : Bool := Id.run do
  let mut cur := e
  for _ in [:4] do
    match cur with
    | .sort _ => return true
    | .mdata _ body => cur := body
    | _ => return false
  return false

/-- The index of the binder variable `goal` denotes after removing metadata and head
    β-redexes, or `none` when the goal is not exactly one of the fresh binder variables. -/
private meta def binderPosition (binders : Array Expr) (goal : Expr) : Option Nat := Id.run do
  let mut e := goal
  for _ in [:16] do
    match e with
    | .mdata _ inner => e := inner
    | .mvar id =>
        for i in [:binders.size] do
          if let .mvar bid := binders[i]! then
            if bid == id then return some i
        return none
    | _ =>
        if e.isHeadBetaTarget then
          e := e.headBeta
        else
          return none
  return none

/-- Binder positions at which an instantiated candidate body decides: a direct
    `Decidable.decide` whose goal is exactly a binder variable, or an application of a
    known helper decider whose argument at a known goal position is exactly a binder
    variable. Goals are compared after head β-reduction only, so a position is recorded
    only when the body passes that binder itself (up to β) to the decision. -/
private meta def scanDeciderBody (body : Expr) (binders : Array Expr)
    (deciders : Std.HashMap Name (Array Nat)) : Array Nat × Nat := runST fun world => do
  let positions ← ST.mkRef (σ := world) (#[] : Array Nat)
  let nodes ← ST.mkRef (σ := world) 0
  let over ← ST.mkRef (σ := world) false
  body.forEach' (ω := world) fun expr => do
    if ← over.get then return false
    nodes.modify (· + 1)
    if (← nodes.get) > helperDeciderScanBudget then
      over.set true
      return false
    if expr.isApp then
      if let some cname := expr.getAppFn.constName? then
        let args := expr.getAppArgs
        if cname == ``Decidable.decide then
          if h : 0 < args.size then
            if let some i := binderPosition binders args[0] then
              positions.modify (·.push i)
        else if let some ps := deciders[cname]? then
          for q in ps do
            if h : q < args.size then
              if let some i := binderPosition binders args[q] then
                positions.modify (·.push i)
    return true
  return (← positions.get, ← nodes.get)

/-- Whether a constant's type, after its binders, is `Bool`: a data decider returns the
    decision itself. Instance combinators (result `Decidable _`) and conditionals
    (result a bound type variable) also pass binder propositions to `decide` internally,
    but their applications are instance and conditional machinery present throughout
    proof terms; at a genuine decision site the enclosing `Decidable.decide` goal is
    already collected directly. Bool-valued helpers are the data-decision shape. -/
private meta def resultIsBool (e : Expr) : Bool := Id.run do
  let mut cur := e
  for _ in [:128] do
    match cur with
    | .forallE _ _ body _ => cur := body
    | .mdata _ body => cur := body
    | _ => return cur.isConstOf ``Bool
  return false

/-- Classifies one candidate constant: the constants used in its body (for the reachable
    closure), the binder positions at which it decides (see `scanDeciderBody`), and the
    scan nodes spent. A candidate without leading binders, or without any direct decision
    or known-decider application in its body, decides at no position in this round. -/
private meta def classifyHelperCandidate (name : Name)
    (deciders : Std.HashMap Name (Array Nat)) :
    MetaM (Array Name × Array Nat × Nat) := do
  if name == ``Decidable.decide then return (#[] , #[], 0)
  let env ← getEnv
  let some info := env.find? name | return (#[] , #[], 0)
  let (body, btype) ← match info with
    | .defnInfo dinfo => pure (dinfo.value, dinfo.type)
    | _ => return (#[] , #[], 0)
  unless resultIsBool btype do return (#[] , #[], 0)
  let domains := leadingLambdaDomains body
  if domains.isEmpty then return (#[] , #[], 0)
  let heads := body.getUsedConstants
  let plausible := (body.find? fun e =>
    match e.getAppFn.constName? with
    | some nm => nm == ``Decidable.decide || deciders.contains nm
    | none => false).isSome
  unless plausible do return (heads, #[], 0)
  let binders ← (Array.range domains.size).mapM fun _ => mkFreshExprMVar none
  let start ← IO.getNumHeartbeats
  let inst ← tryCatchRuntimeEx
      (withTheReader Core.Context (fun ctx =>
        { ctx with initHeartbeats := start, maxHeartbeats := 20000 }) <| do
        let e ← instantiateLambda body binders
        pure (some e))
      fun _ => pure (none : Option Expr)
  let some inst := inst |
    return (heads, #[], 0)
  let (positions, nodes) := scanDeciderBody inst binders deciders
  let kept := positions.filter fun i =>
    i < domains.size && isSortExpr domains[i]!
  return (heads, kept, nodes)

/-- The helper deciders reachable from the audited bodies: constants whose body, after
    `instantiateLambda` with fresh variables for the leading binders, decides a binder
    variable directly or through a known helper decider, by fixpoint over at most
    `helperDeciderDepth` rounds. The closure follows the constants used in examined
    bodies (one `getUsedConstants` per candidate, cached), and every budget above bounds
    the work: candidates examined, nodes scanned per candidate and in total. A position
    is recorded only for a goal that is exactly a binder variable (up to β), so a helper
    that transforms its proposition is not a decider at that position. -/
private meta def deciderMapForBodies (bodies : Array (Name × Expr)) :
    MetaM (Std.HashMap Name (Array Nat)) := do
  let started ← IO.monoMsNow
  let mut candidates : Std.HashSet Name := {}
  for (_, body) in bodies do
    for h in body.getUsedConstants do
      candidates := candidates.insert h
  let mut deciders : Std.HashMap Name (Array Nat) := {}
  let mut headsCache : Std.HashMap Name (Array Name) := {}
  let mut totalNodes := 0
  let mut examined : Std.HashSet Name := {}
  let mut exhausted := false
  let mut active := true
  for _depth in [:helperDeciderDepth] do
    if active then
      let mut changed := false
      for name in candidates.toArray do
        unless exhausted do
          if totalNodes ≥ helperDeciderTotalBudget ||
              examined.size ≥ helperDeciderCandidateBudget then
            exhausted := true
          else
            examined := examined.insert name
            let (heads, positions, nodes) ← classifyHelperCandidate name deciders
            totalNodes := totalNodes + nodes
            match headsCache[name]? with
            | some _ => pure ()
            | none =>
                headsCache := headsCache.insert name heads
                for h in heads do
                  candidates := candidates.insert h
            let existing := deciders[name]?.getD #[]
            let fresh := positions.filter fun i => !existing.contains i
            unless fresh.isEmpty do
              deciders := deciders.insert name (existing ++ fresh)
              changed := true
      unless changed do
        active := false
  logInfo (m!"decision helpers: {deciders.size} deciders, {candidates.size} reachable " ++
    m!"constants, {examined.size} examined, {totalNodes} scan nodes, " ++
    m!"exhausted={exhausted}, {(← IO.monoMsNow) - started} ms")
  return deciders

/-- The propositions of the `Decidable.decide` data terms in a body, direct or behind a
    helper decider: `decide p` as a term (not the tactic) creates no
    `of_decide_eq_true`, so the proof check above never sees it. A helper application
    contributes its argument at the goal position of the helper. Goals are collected as
    written in this body; the caller refuses only closed goals, so an argument that
    still mentions a bound or free variable of this body stays free. -/
private meta def dataDecisionGoals (body : Expr)
    (deciders : Std.HashMap Name (Array Nat)) : Array Expr := runST fun world => do
  let goals ← ST.mkRef (σ := world) (#[] : Array Expr)
  let seen ← ST.mkRef (σ := world) ({} : Std.HashSet Expr)
  body.forEach' (ω := world) fun expr => do
    if expr.isApp then
      if let some name := expr.getAppFn.constName? then
        let args := expr.getAppArgs
        let pushGoal (goal : Expr) := do
          if (← seen.get).contains goal then pure ()
          else
            seen.modify (·.insert goal)
            goals.modify (·.push goal)
        if name == ``Decidable.decide then
          if h : 0 < args.size then
            pushGoal args[0]
        else if let some ps := deciders[name]? then
          for q in ps do
            if h : q < args.size then
              pushGoal args[q]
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
        let shown := (toString (← ppExpr goal)).take 600
        errors := errors.push
          s!"data decision in {name} decides a proposition outside the small finite fragment: {shown}"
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
    closed propositions in definition values, direct or behind a helper decider found by
    `deciderMapForBodies`) with the original per-goal reduction budget.
    Batches run in declaration order internally. If a batch refuses a goal, repeat the
    ordered check with the package-wide cache of verdicts (reductions themselves are not
    cached across batches). -/
public meta def proofErrors (names : Array Name) (full : Bool := true) : MetaM (Array String) := do
  let env0 ← getEnv
  let seedBodies := names.filterMap fun n =>
    ((env0.find? n).bind fun info => info.value? true).map fun body => (n, body)
  let deciders ← deciderMapForBodies seedBodies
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
      ((env.find? n).bind fun info => info.value? true).map fun body =>
        (n, dataDecisionGoals body deciders)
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
