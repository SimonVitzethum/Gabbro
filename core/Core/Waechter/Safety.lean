module

public meta import Core.Waechter.Dependencies
public import Core.Trusted.Properties2

open Lean

namespace Gabbro.Core.Waechter

/-- The six safety properties of PERFECT-MODEL §2.2 over the reference machine, under their
    built names in `core/` (`Gabbro.Core.Ref`, module `Core.Trusted.Properties`).
    `InvariantsPreserved` has no definition in `core/` yet (open model work); the draft
    check below turns its appearance into a registration error until it is a root. -/
public meta def safetyPropertyNames : Array Name := #[
  `Gabbro.Core.Ref.MemorySafe,
  `Gabbro.Core.Ref.InvariantsPreserved,
  `Gabbro.Core.Ref.RaceFree,
  `Gabbro.Core.Ref.ToctouFree,
  `Gabbro.Core.Ref.LeakFree,
  `Gabbro.Core.Ref.CryptoHygienic]

/-- The machine shares some modules with the ideal meaning. Check their declaration names
    as well as the module boundaries, including the names of private Core helpers. The six
    safety properties are defined over `Ref` only: their closure stays in `Core.Trusted`
    outside the goal modules and never reaches `I`, `Sim`, a `Refine*`, a `Simulat*` or an
    `Accept*` declaration (PERFECT-MODEL §6.3). The refinement, acceptance and simulation
    names are forbidden by prefix, not only by exact component equality, so `RefineFoo`,
    `SimulateBar` or `AcceptedFoo` cannot slip through inside `Core.Trusted`. -/
public meta def safetyErrors (env : Environment) (index : DependencyIndex) (roots : Array Name) : Array String := Id.run do
  let allowed := #[`Core.Trusted]
  let forbidden := #[`I, `Sim, `Refines, `Refine, `Accepted, `Accept]
  let forbiddenPrefixes := ["Refines", "Refine", "Accepted", "Accept", "Simulat"]
  let simComponent : Name → Bool := fun c =>
    let s := c.toString
    s.startsWith "Sim" && match (s.drop 3).toString.toList with
      | ch :: _ => ch.isUpper || ('0' ≤ ch && ch ≤ '9')
      | [] => false
  let forbiddenName := fun (name : Name) =>
    name.components.any fun c =>
      forbidden.contains c || forbiddenPrefixes.any (c.toString.startsWith ·) ||
        simComponent c
  let mut errors := #[]
  for name in safetyPropertyNames do
    if (env.find? name).isSome && !roots.contains name then
      errors := errors.push s!"safety property {name} exists but is not a safety root: register the safety properties (PERFECT-MODEL §6.3)"
  for root in roots do
    unless isCoreConstant env root && (env.find? root).isSome do
      errors := errors.push s!"missing safety dependency root {root}"
    for name in index.closure root do
      if let some i := env.getModuleIdxFor? name then
        let mod := env.header.modules[i.toNat]!.module
        if !allowed.any (·.isPrefixOf mod) || (`Core.Trusted.Goal).isPrefixOf mod || forbiddenName name then
          errors := errors.push s!"safety dependency {root} -> {name} in {mod} is forbidden"
  return errors

end Gabbro.Core.Waechter
