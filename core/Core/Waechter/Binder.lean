module
public meta import Lean
public meta import Core.Waechter.Dependencies

open Lean Meta

namespace Gabbro.Core.Waechter

/-- A statement may be wrong in ways its proof never meets, because the false part is never used: a binder the
    body ignores (so the claim is the same for every value, or false for all of them), a free function parameter
    nothing ties to the model (a degenerate choice proves it), a pinned statement with no non-triviality lemma.
    These checks read the elaborated statement only; they decide nothing about its meaning and report what a
    reviewer should look at. A finding in the namespace of the correctness statements, or on a statement declared
    in a counted trusted module (`trustedPureModules`: tier 1 and tier 3), is an error; elsewhere it is reported as
    information, so the existing statements outside the trusted lists are measured before the rule is
    made strict there too. -/
public meta structure BinderFindings where
  errors : Array String
  infos : Array String

private meta def userNamed (n : Name) : Bool :=
  !n.isAnonymous && !n.hasMacroScopes && !(n.toString.startsWith "_")

/-- Names of data binders the author wrote and the scope never uses. A binder whose type is a proposition is a
    hypothesis and may be unused; an instance binder is resolved by the elaborator. -/
private meta def unusedBinders : Nat → Expr → MetaM (Array Name)
  | 0, _ => pure #[]
  | fuel + 1, e => do
    match e with
    | .forallE n t b bi | .lam n t b bi =>
      let inner ← withLocalDecl n bi t fun x => do
        let body := b.instantiate1 x
        let rest ← unusedBinders fuel body
        if userNamed n && bi != .instImplicit && !(← isProp t) && !body.containsFVar x.fvarId! then
          return rest.push n
        return rest
      return (← unusedBinders fuel t) ++ inner
    | .app f a => return (← unusedBinders fuel f) ++ (← unusedBinders fuel a)
    | .letE n t v b _ =>
      let inType ← unusedBinders fuel t
      let inValue ← unusedBinders fuel v
      let inner ← withLocalDecl n .default t fun x => do
        let body := b.instantiate1 x
        let rest ← unusedBinders fuel body
        if userNamed n && !(← isProp t) && !body.containsFVar x.fvarId! then
          return rest.push n
        return rest
      return inType ++ inValue ++ inner
    | .mdata _ b => unusedBinders fuel b
    | .proj _ _ b => unusedBinders fuel b
    | _ => return #[]

/-- Parameters of a statement that are functions: data supplied by the caller that no premise binds to the
    model. A statement quantified over such a parameter is proved by a degenerate choice unless a premise or the
    unit itself determines it. -/
private meta def functionParameters (type : Expr) : MetaM (Array Name) :=
  forallTelescope type fun xs _ => do
    let mut out := #[]
    for x in xs do
      let decl ← x.fvarId!.getDecl
      if userNamed decl.userName && decl.binderInfo != .instImplicit && !(← isProp decl.type) then
        if (← whnfR decl.type).isForall then
          out := out.push decl.userName
    return out

public meta def endsWithStatement (name : Name) : Bool :=
  match name with
  | .str _ s => s.endsWith "Statement" || s.endsWith "Aussage"
  | _ => false

/-- Whether a definition type is a proposition after its binders, by the elaborator's test
    (which unfolds aliases, unlike the syntactic shape test): a `…Statement` spelled through
    an alias of `Prop` is still a statement. A type too deep for the bounded test, or one the
    test cannot decide, counts as a statement (fail-closed: it is scanned and pin-checked). -/
public meta def isStatement (type : Expr) : MetaM Bool :=
  forallTelescope type fun _ result => do
    if result.isProp then return true
    if result.approxDepth.toNat > 200 then return true
    tryCatchRuntimeEx (Lean.Meta.isProp result) fun _ => return true

/-- The Core module that declares `name`, for reports that list name, file and reason. -/
public meta def moduleName (env : Environment) (name : Name) : String :=
  match env.getModuleIdxFor? name with
  | some idx => (env.header.modules[idx.toNat]!.module).toString
  | none => "unknown module"

/-- Scan one statement (`…Statement` (legacy: `…Aussage`) or an unnamed proposition used as one): unused data binders and
    free function parameters. `force` scans even deep values; every scan runs on its own heartbeat
    budget and reports instead of failing when the budget runs out. -/
public meta def statementScan (env : Environment) (name : Name) (info : DefinitionVal)
    (force : Bool) : MetaM (Array String) := do
  tryCatchRuntimeEx
    (Core.withCurrHeartbeats do
        let mut found : Array String := #[]
        let depth := info.value.approxDepth.toNat
        let modul := moduleName env name
        if force || depth ≤ 60 then
          for n in (← unusedBinders (depth + 2) info.value) do
            found := found.push s!"statement {name} in module {modul} has the unused data binder {n}"
          for n in (← functionParameters info.type) do
            found := found.push
              s!"statement {name} in module {modul} takes the free function parameter {n} that nothing binds to the model"
        else
          found := found.push s!"statement {name} in module {modul} is too deep to scan for unused binders"
        -- A binder unused in both the type and the value position (or shadowed) would print
        -- byte-identical lines; report each finding once.
        return found.toList.eraseDups.toArray)
    fun _ => return #[s!"statement {name} in module {moduleName env name} could not be scanned within the heartbeat budget"]

private meta def correctnessNamespace : Name := `Gabbro.Core.Ziel.Korrektheit

/-- Whether `name` is declared in a counted trusted module (`trustedPureModules`: tier 1 or tier 3):
    counted trusted statement texts are trusted formulations, so the strict binder and pin rules apply
    to every `…Statement`/`…Aussage` there, not only inside the goal closure. -/
private meta def inTrustedBase (env : Environment) (name : Name) : Bool :=
  match env.getModuleIdxFor? name with
  | some idx => trustedPureModules.contains env.header.modules[idx.toNat]!.module
  | none => false

/-- Scan every statement (`…Statement`, legacy `…Aussage`, returning a proposition, parameters included). Reports unused data binders
    and function parameters, and, for the correctness statements, a missing pin and the missing companions
    `X.erfuellbar` and `X.nichtTrivial`. The companions are open entries (information) until the closing guard
    (`closing`) turns them into errors, as the registry's open entries are. -/
public meta def binderFindings (env : Environment) (pinned : Name → Bool) (closing : Bool) :
    MetaM BinderFindings := do
  let mut errors : Array String := #[]
  let mut infos : Array String := #[]
  for name in coreDeclarations env do
    unless endsWithStatement name do continue
    let some (.defnInfo info) := env.find? name | continue
    unless (← isStatement info.type) do continue
    let strict := correctnessNamespace.isPrefixOf name || inTrustedBase env name
    let mut here : Array String := #[]
    here := here ++ (← statementScan env name info strict)
    unless pinned name do
      if strict then
        here := here.push s!"statement {name} is not pinned (parameterised statements are not covered by the pin check)"
    if strict then
      for companion in #[`erfuellbar, `nichtTrivial] do
        let full := name ++ companion
        let propValued ← match env.find? full with
          | some info => isStatement info.type
          | none => pure false
        unless propValued do
          let message := if env.contains full then
            s!"statement {name} has companion {full} that is not proposition-valued"
          else
            s!"statement {name} has no companion {full}"
          if closing then here := here.push message else infos := infos.push message
    if strict then errors := errors ++ here else infos := infos ++ here
  return ⟨errors, infos⟩

end Gabbro.Core.Waechter
