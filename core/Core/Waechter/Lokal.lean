module

public meta import Lean
public meta import Core.Waechter.Decision

/-
  The decision guard restricted to named modules: `#check_decisions M₁ M₂ …` runs the same check as
  `#check_core` (Decision.lean) over the declarations of exactly these modules. Agent checks run it
  on the modules they changed, so a decision outside the small finite fragment is reported before
  the lead's package build.
-/

open Lean Elab Command Meta

namespace Gabbro.Core.Waechter

/-- Runs the decision guard over the declarations of the named modules. -/
elab "#check_decisions " mods:ident* : command => do
  let env ← getEnv
  let wanted := mods.map (·.getId)
  let names := env.constants.fold (init := (#[] : Array Name)) fun acc n _ =>
    match env.getModuleIdxFor? n with
    | some i =>
        match env.header.moduleNames[i.toNat]? with
        | some m => if wanted.contains m then acc.push n else acc
        | none => acc
    | none => acc
  let known := wanted.filter fun m => env.header.moduleNames.contains m
  for m in wanted do
    unless env.header.moduleNames.contains m do
      logError m!"unknown module {m} in #check_decisions"
  let errs ← liftTermElabM (proofErrors names false)
  for e in errs do logError e
  logInfo m!"decision guard: {names.size} declarations in {known.size} of {wanted.size} modules, {errs.size} errors"

/-- Probe-only helper decider for the regression check below: `decide p` behind a bound
    proposition variable. It exists only in the temporary environment of the probe run and
    is never added to this module, so the full audit never sees it. -/
private meta def probeLit (n : Nat) : Expr :=
  .lit (.natVal n)

/-- A closed proposition outside the small finite fragment (`Nat.le` past the bound). -/
private meta def probeLargeGoal : Expr :=
  .app (.app (.const ``Nat.le []) (probeLit 1000)) (probeLit 2000)

private meta def probeLargeInstance : Expr :=
  .app (.app (.const ``Nat.decLe []) (probeLit 1000)) (probeLit 2000)

private meta def probeDecideName : Name :=
  `Gabbro.Core.Waechter.decisionProbeDecide

private meta def probeWrapName : Name :=
  `Gabbro.Core.Waechter.decisionProbeWrap

private meta def probeBigName : Name :=
  `Gabbro.Core.Waechter.decisionProbeBig

private meta def probeBigWrapName : Name :=
  `Gabbro.Core.Waechter.decisionProbeBigWrap

private meta def probeDecideType : Expr :=
  .forallE `p (.sort .zero)
    (.forallE `inst (.app (.const ``Decidable []) (.bvar 0)) (.const ``Bool []) .instImplicit)
    .implicit

private meta def probeDecideValue : Expr :=
  .lam `p (.sort .zero)
    (.lam `inst (.app (.const ``Decidable []) (.bvar 0))
      (.app (.app (.const ``Decidable.decide []) (.bvar 1)) (.bvar 0)) .instImplicit)
    .implicit

private meta def probeWrapValue : Expr :=
  .lam `q (.sort .zero)
    (.lam `inst (.app (.const ``Decidable []) (.bvar 0))
      (.app (.app (.const probeDecideName []) (.bvar 1)) (.bvar 0)) .instImplicit)
    .implicit

private meta def probeDecl (name : Name) (type value : Expr) : Declaration :=
  .defnDecl { name, levelParams := [], type, value, hints := .regular 0, safety := .safe }

private meta def probeDecideDecl : Declaration :=
  probeDecl probeDecideName probeDecideType probeDecideValue

private meta def probeWrapDecl : Declaration :=
  probeDecl probeWrapName probeDecideType probeWrapValue

private meta def probeBigDecl : Declaration :=
  probeDecl probeBigName (.const ``Bool [])
    (.app (.app (.const probeDecideName []) probeLargeGoal) probeLargeInstance)

private meta def probeBigWrapDecl : Declaration :=
  probeDecl probeBigWrapName (.const ``Bool [])
    (.app (.app (.const probeWrapName []) probeLargeGoal) probeLargeInstance)

/-- Regression probe for helper deciders (`Decision.lean`): in a temporary environment,
    the open helper `probeDecide` and its wrapper must stay free, while applying them to
    the closed large proposition must be refused as a data decision. -/
private meta def decisionHelperProbeCheck : MetaM Unit := do
  let env ← getEnv
  withEnv env do
    for decl in [probeDecideDecl, probeWrapDecl, probeBigDecl, probeBigWrapDecl] do
      addDecl decl
    let errs ← proofErrors #[probeDecideName, probeWrapName, probeBigName, probeBigWrapName] false
    let bigErr := errs.any fun e =>
      e.contains s!"data decision in {probeBigName} decides"
    let bigWrapErr := errs.any fun e =>
      e.contains s!"data decision in {probeBigWrapName} decides"
    let openErr := errs.any fun e =>
      e.contains s!"data decision in {probeDecideName} decides" ||
        e.contains s!"data decision in {probeWrapName} decides"
    unless bigErr && bigWrapErr && !openErr do
      let joined := String.intercalate "\n" errs.toList
      logError (m!"decision helper probe failed (big={bigErr}, wrapped={bigWrapErr}, " ++
        m!"open refused={openErr}): {joined}")
    logInfo (m!"decision helper probe: {errs.size} errors, direct and wrapped helper " ++
      m!"decisions refused, open helper free")

/-- Runs the helper-decider regression probe described at `decisionHelperProbeCheck`. -/
elab "#check_decision_helper_probe" : command => do
  liftTermElabM decisionHelperProbeCheck

end Gabbro.Core.Waechter

#check_decision_helper_probe
