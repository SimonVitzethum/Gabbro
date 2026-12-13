module
public meta import Lean

open Lean

namespace Gabbro.Core.Waechter

/-- Tier-1 declarations allowed proof terms in cast-machinery positions
    (`Eq.mpr`/`Eq.mp`/`cast`, `GetElem.getElem`, `Fin.mk`, `Classical.choose`/`choice`),
    one entry per measured head constant with the exact number of such proof positions
    the definition carries today (`Dependencies.lean`, `embeddedProofs` and
    `machineryProofHeads`). An exemption for a missing definition, a duplicate entry, or a
    budget the definition does not use up exactly fails the audit, so an added machinery
    proof position in a listed definition is refused until the exemption is re-measured.
    Entries (measured over the tier-1 modules):
    - `Execution.eraseSize` (1 `Classical.choose` position):
      `Classical.choose (Classical.choose_spec hs)` — the existential is the hypothesis
      variable of the definition's own `if`.
    - `endViewSegS` (2 `Classical.choose` positions): `Classical.choose h` /
      `Classical.choose h.2` — the existential is a hypothesis of the definition itself.
    `Code.joinAt` and `sJoinAt` carry no machinery proof position (their `choose`
    argument is the hypothesis variable itself, exempt by shape) and need no entry. -/
public meta def embeddedProofAllowlist : Array (Name × Name × Nat) := #[
  (`Gabbro.Core.Axiomatic.Execution.eraseSize, ``Classical.choose, 1),
  (`Gabbro.Core.S.endViewSegS, ``Classical.choose, 2)]

/-- One embedded proof term: a `Prop`-typed argument (or `let` value) that is elaborated
    inline, not a reference to a constant or a bound variable. The cast machinery
    (`Eq.mpr`/`Eq.mp`/`cast`), the `GetElem` validity argument, the `Fin.mk` bound and
    `Classical.choose`/`choice` arguments are proof positions too: they count unless the
    declaration is listed in `embeddedProofAllowlist` (`Table/EmbeddedProofs.lean`) with
    its reason. Everything else stored in data position (a subtype component, a structure
    field, a `Decidable` instance built from a proof) is a proof in tier 1. -/
public meta def proofTermFinding (arg : Expr) (exempt : Bool) : MetaM (Array String) := do
  if exempt then return #[]
  let exemptShape := match arg with
    | .const .. | .fvar .. | .bvar .. | .lit .. | .sort .. | .proj .. => true
    | _ => false
  if exemptShape then return #[]
  let some ty ← tryCatchRuntimeEx (some <$> Lean.Meta.inferType arg) fun _ => pure none
    | return #[s!"proof term headed by {(arg.getAppFn.constName?.map (·.toString)).getD "?"} " ++
        s!"whose type could not be determined (fail-closed)"]
  if ← tryCatchRuntimeEx (Lean.Meta.isProp ty) fun _ => pure true then
    return #[s!"proof term of type {(ty.getAppFn.constName?.map (·.toString)).getD "?"} " ++
      s!"headed by {(arg.getAppFn.constName?.map (·.toString)).getD "?"}"]
  return #[]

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
public meta def embeddedAllowanceErrors (env : Environment) : MetaM (Array String) := do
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
          (s!"embedded-proof exemption for {decl} under {head} covers {budget} " ++
            s!"position(s) but the definition carries {actual}: re-measure it")
    | some _ =>
      errors := errors.push s!"embedded-proof exemption {decl} is not a definition"
  return errors

end Gabbro.Core.Waechter
