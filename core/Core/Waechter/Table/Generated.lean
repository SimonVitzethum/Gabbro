module
public meta import Lean
public meta import Core.Waechter.Table.EqnLemma

open Lean

namespace Gabbro.Core.Waechter

/-- Typed evidence that a range-less declaration is Lean-generated apparatus of a tier-1
    definition, not a user declaration hiding behind a generated-looking name: the parent
    declaration the name hangs from exists with the kind Lean generates it under
    (injectivity/size specifications over a constructor, matchers and unfold helpers over
    a definition in the same module, `brecOn`/`below` over an inductive), the elaborated
    type carries the generated head, and the name carries no macro scopes — except the
    `match_on_same_ctor` matcher auxiliaries Lean generates with hygiene scopes over a
    definition in the same module (measured: four in tier 1). Range-lessness itself is
    checked by the caller. The parent is also looked up under its user-visible name, since
    matcher auxiliaries of private definitions hang from the private spelling. -/
public meta def verifiedGenerated (env : Environment) (name : Name) (info : ConstantInfo) : Bool :=
  let last := match name with | .str _ s => s | _ => ""
  let parent := match name with | .str p _ => p | _ => name
  let parentInfo := (env.find? parent).or (env.find? (privateToUserName parent))
  let parentModule := (env.getModuleIdxFor? parent).or (env.getModuleIdxFor? (privateToUserName parent))
  let sameModuleParent :=
    match env.getModuleIdxFor? name, parentModule with
    | some a, some b => a == b
    | _, _ => false
  let typeHead := info.type.getForallBody.getAppFn.constName?
  let isDefn := match info with | .defnInfo _ => true | _ => false
  let parentIsCtor := match parentInfo with | some (.ctorInfo _) => true | _ => false
  let parentIsInduct := match parentInfo with | some (.inductInfo _) => true | _ => false
  let parentIsDefn := match parentInfo with | some (.defnInfo _) => true | _ => false
  let parentLast := match parent with | .str _ s => s | _ => ""
  if (name.eraseMacroScopes.components).contains `match_on_same_ctor then
    isDefn && parentIsDefn && sameModuleParent
  else if name.hasMacroScopes then
    false
  else if last == "injEq" then
    parentIsCtor && typeHead == some `Eq
  else if last == "inj" then
    parentIsCtor && [some `Eq, some `And, some `Iff].contains typeHead
  else if last == "sizeOf_spec" then
    (parentIsCtor || parentIsInduct) && typeHead == some `Eq
  else if last == "ofNat_ctorIdx" then
    parentIsInduct && typeHead == some `Eq
  else if auxNumbered "match_" last then
    isDefn && parentIsDefn && sameModuleParent
  else if auxNumbered "_sparseCasesOn_" last then
    isDefn && (parentIsDefn || parentIsInduct) && sameModuleParent
  else if last == "_arg_pusher" then
    isDefn && parentIsDefn
  else if ["_unfold", "_sunfold", "_unsafe_rec", "_f"].contains last then
    isDefn && parentIsDefn
  else if last == "_flat_ctor" then
    isDefn && (parentIsCtor || parentIsInduct)
  else if last == "brecOn" || last == "below" then
    isDefn && parentIsInduct
  else if last == "eq" then
    (parentIsInduct || parentLast == "brecOn" || parentLast == "below") && typeHead == some `Eq
  else
    false

end Gabbro.Core.Waechter
