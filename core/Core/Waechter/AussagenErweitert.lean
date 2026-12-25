module
public meta import Lean
public meta import Core.Waechter.Dependencies
public meta import Core.Waechter.Binder
public meta import Core.Waechter.StrukturPropErlaubt

open Lean Meta

namespace Gabbro.Core.Waechter

/-- True when `type` ends in `Prop` after stripping binders (shape only, no unfolding). -/
private meta def endetInProp : Expr → Bool
  | .forallE _ _ b _ => endetInProp b
  | e => e.isProp

/-- True when `type` contains a function into `Prop` anywhere: a Prop-valued field itself, a function
    field returning `Prop`, or a container of predicates such as `List (Zustand → Prop)`. -/
private meta def enthaeltPropFunktion : Expr → Bool
  | .forallE _ d b _ => endetInProp b || enthaeltPropFunktion d || enthaeltPropFunktion b
  | .lam _ d b _ => enthaeltPropFunktion d || enthaeltPropFunktion b
  | .letE _ t v b _ => enthaeltPropFunktion t || enthaeltPropFunktion v || enthaeltPropFunktion b
  | .app f a => enthaeltPropFunktion f || enthaeltPropFunktion a
  | .mdata _ b => enthaeltPropFunktion b
  | .proj _ _ b => enthaeltPropFunktion b
  | _ => false

/-- A definition type that is `Prop` or a family into `Prop` (shape only, like the binder guard). -/
private meta def istAussagenTypSyn : Expr → Bool
  | .forallE _ _ b _ => istAussagenTypSyn b
  | e => e.isProp

/-- Proposition test with bounded cost: the syntactic shape first (no heartbeat cost), then
    the elaborator test only for types within the depth bound — equation-stated fields such as
    `lesen none = none` hide there. The test is an option: `none` when it cannot decide within its
    bound (type deeper than 200, or the elaborator test fails). Callers turn `none` into a
    finding; a too-deep type is never silently treated as a non-proposition. -/
private meta def istPropTyp (type : Expr) : MetaM (Option Bool) := do
  if istAussagenTypSyn type then return some true
  if type.approxDepth.toNat > 200 then return none
  -- Each test runs on its own heartbeat budget: the verdict must not depend on how much of the
  -- command's budget the phases before it spent, which grows with the package.
  Core.withCurrHeartbeats <| tryCatchRuntimeEx (some <$> isProp type) fun _ => return none

/-- Runs `check` over consecutive parts of `items`, side by side, and gives the results in the order of the parts. -/
private meta def inParts {α β : Type} (items : Array α) (check : Array α → MetaM β) : MetaM (Array β) := do
  let size := items.size / 64 + 1
  let mut tasks := #[]
  for part in [:64] do
    let these := items.extract (part * size) ((part + 1) * size)
    unless these.isEmpty do tasks := tasks.push (← Meta.MetaM.asTask' (check these))
  tasks.mapM fun task => withoutModifyingState task.get

/-- Every constant any Core proof (`theorem`) refers to. A Prop-valued field or an unnamed
    proposition that a proof mentions carries statement content, even when no pin or goal closure
    reaches it: the proof is what uses it as a statement. One pure pass, like the declaration audit. -/
private meta def beweisVerwendung (env : Environment) : Std.HashSet Name := Id.run do
  let mut used : Std.HashSet Name := {}
  for name in coreDeclarations env do
    match env.find? name with
    | some cinfo@(.thmInfo _) =>
      for dep in cinfo.getUsedConstantsAsSet.toArray do
        used := used.insert dep
    | _ => pure ()
  return used

/-- The `(field, type)` pairs of a structure, from its single constructor, without its parameters. -/
private meta def strukturFeldTypen (env : Environment) (s : Name) :
    MetaM (Array (Name × Expr)) := do
  let some (.inductInfo ival) := env.find? s
    | throwError "not an inductive type"
  unless ival.ctors.length == 1 do throwError "not a single-constructor type"
  let some (.ctorInfo cval) := env.find? ival.ctors[0]!
    | throwError "missing constructor"
  forallTelescope cval.type fun xs _ => do
    let mut out := #[]
    for i in [ival.numParams:xs.size] do
      let decl ← xs[i]!.fvarId!.getDecl
      out := out.push (decl.userName, decl.type)
    return out

/-- The fields of a structure with the verdict of the proposition test on each, taken inside the
    constructor's telescope so that a field type mentioning the parameters or earlier fields is tested in a
    context that binds them. -/
private meta def strukturFeldUrteile (env : Environment) (s : Name) :
    MetaM (Array (Name × Option Bool)) := do
  let some (.inductInfo ival) := env.find? s
    | throwError "not an inductive type"
  unless ival.ctors.length == 1 do throwError "not a single-constructor type"
  let some (.ctorInfo cval) := env.find? ival.ctors[0]!
    | throwError "missing constructor"
  forallTelescope cval.type fun xs _ => do
    let mut out := #[]
    for i in [ival.numParams:xs.size] do
      let decl ← xs[i]!.fvarId!.getDecl
      let t := decl.type
      let urteil ← if enthaeltPropFunktion t then pure (some true) else istPropTyp t
      out := out.push (decl.userName, urteil)
    return out

/-- Scan one structure for Prop-valued fields, with its own heartbeat budget. `grund` names why
    the structure is in scope. -/
private meta def strukturScan (env : Environment) (erlaubt : Std.HashSet (Name × Name))
    (s : Name) (grund : String) : MetaM (Array String) := do
  tryCatchRuntimeEx
    (Core.withCurrHeartbeats do
        let mut found : Array String := #[]
        for (f, propWertig) in (← strukturFeldUrteile env s) do
          match propWertig with
          | none =>
            found := found.push
              s!"Regel S: structure {s} in module {moduleName env s} has the field {f} whose type exceeds the depth bound of the proposition test{grund}"
          | some true =>
            if !erlaubt.contains (s, f) then
              found := found.push
                s!"Regel S: structure {s} in module {moduleName env s} has the Prop-valued field {f} with no recorded model binding{grund}"
          | some false => pure ()
        return found)
    fun _ => return #[s!"Regel S: structure {s} in module {moduleName env s} could not be scanned within the heartbeat budget"]

/-- Regel S: every structure in the closure of the pin roots whose fields are Prop-valued or functions
    into `Prop` is reported as information (name, module, reason), unless the field is allow-listed.
    Whether a Prop field is bound to a model definition is a review judgement recorded in
    `strukturPropErlaubt`; the guard lists every candidate so the review measures first. -/
public meta def strukturPropInfos (env : Environment) (index : DependencyIndex)
    (pinRoots : Array Name) : MetaM (Array String) := do
  let mut union : Std.HashSet Name := {}
  for root in pinRoots do
    for name in index.closure root do
      union := union.insert name
  let mut erlaubt : Std.HashSet (Name × Name) := {}
  for entry in strukturPropErlaubt do
    erlaubt := erlaubt.insert entry
  let mut infos := #[]
  for s in union.toArray.qsort Name.lt do
    unless Lean.isStructure env s do continue
    infos := infos ++ (← strukturScan env erlaubt s "")
  return infos

/-- Regel S, orphan clause: a structure outside every pin closure whose fields are Prop-valued still
    carries statement content when a proof refers to it (measured examples: `UnitMitInvarianten`,
    whose predicates no pin closure reaches, and the `EffektSicht` records). It is reported with the
    same shape and reason, marked as outside the closures. -/
public meta def strukturPropWaisenInfos (env : Environment) (abgedeckt : Name → Bool) :
    MetaM (Array String) := do
  let verwendung := beweisVerwendung env
  let mut erlaubt : Std.HashSet (Name × Name) := {}
  for entry in strukturPropErlaubt do
    erlaubt := erlaubt.insert entry
  let mut infos := #[]
  for s in coreDeclarations env do
    if abgedeckt s || !verwendung.contains s then continue
    unless Lean.isStructure env s do continue
    infos := infos ++ (← strukturScan env erlaubt s " (outside every pin closure, used by a proof)")
  return infos

/-- Every allowlist entry must resolve to a structure of `core/` with that field today:
    a stale entry from another package, or for a structure not yet written, approves a
    future field nobody reviewed. -/
public meta def strukturPropErlaubtFehler (env : Environment) : MetaM (Array String) := do
  let mut errors := #[]
  let mut seen : Std.HashSet (Name × Name) := {}
  for (s, f) in strukturPropErlaubt do
    if seen.contains (s, f) then
      errors := errors.push s!"Regel S allowlist: duplicate entry ({s}, {f})"
    seen := seen.insert (s, f)
    unless Lean.isStructure env s do
      errors := errors.push s!"Regel S allowlist: {s} is not a structure in core; drop the stale entry for field {f}"
      continue
    let fields? ← tryCatchRuntimeEx (some <$> strukturFeldTypen env s) fun _ => pure none
    match fields? with
    | none =>
      errors := errors.push s!"Regel S allowlist: the fields of {s} could not be read; field {f} is not approved"
    | some fields =>
      unless fields.any (·.1 == f) do
        errors := errors.push s!"Regel S allowlist: structure {s} has no field {f} in core; drop the stale entry"
  return errors

/-- Regel N: every `def … : Prop` or Prop-valued family in the closure of the goal statements that
    does not end in `Aussage` is treated like a statement — pin coverage and the binder scan — independent of
    its name. The same holds outside the goal closure for a definition that is used as a statement:
    one with `…erfuellbar`, `…nichtTrivial` or `…beweis` companions, or one a proof refers to (at task
    time `PegelNISatz` was such a case: reached by no closure, its proof still used it as a statement;
    since renamed to the pinned `PegelNIAussage`).

    The verdict is split: an unnamed statement in the goal closure that no pin closure covers is an
    ERROR here (in practice the `GabbroGoal` pin hash already turns such an edit red; this rule is
    the named reason, not the hash) — while the binder scan and all findings outside the goal closure
    stay information; no existing statement is changed. -/
public meta def namenloseAussageFehlerUndInfos (env : Environment) (index : DependencyIndex)
    (zielRoots : Array Name) (pinned : Name → Bool) : MetaM (Array String × Array String) := do
  let mut ziel : Std.HashSet Name := {}
  for root in zielRoots do
    for name in index.closure root do
      ziel := ziel.insert name
  let verwendung := beweisVerwendung env
  let mut imZiel : Array Name := #[]
  let mut undecidedGoal : Array Name := #[]
  let mut undecidedOutside : Array Name := #[]
  for name in ziel.toArray.qsort Name.lt do
    if endsWithStatement name then continue
    let some (.defnInfo info) := env.find? name | continue
    match ← istPropTyp info.type with
    | some true => imZiel := imZiel.push name
    | some false => continue
    | none => undecidedGoal := undecidedGoal.push name
  let zielNamen := ziel
  let mut waisen : Array (Name × String) := #[]
  let judged ← inParts (coreDeclarations env) fun part => do
      let mut undecided : Array Name := #[]
      let mut found : Array (Name × String) := #[]
      for name in part do
        if zielNamen.contains name || endsWithStatement name then continue
        let some (.defnInfo info) := env.find? name | continue
        match ← istPropTyp info.type with
        | some true => pure ()
        | some false => continue
        | none => undecided := undecided.push name; continue
        let begleiter := env.contains (name ++ `erfuellbar) || env.contains (name ++ `nichtTrivial) ||
          env.contains (name ++ `beweis)
        let beweis := verwendung.contains name
        if begleiter && beweis then
          found := found.push (name, "has statement companions and is referenced by a proof")
        else if begleiter then
          found := found.push (name, "has statement companions")
        else if beweis then
          found := found.push (name, "is referenced by a proof")
        else continue
      return (undecided, found)
  for (undecided, found) in judged do
    undecidedOutside := undecidedOutside ++ undecided
    waisen := waisen ++ found
  let mut fehler := #[]
  let mut infos := #[]
  for name in undecidedGoal do
    fehler := fehler.push
      s!"Regel N: definition {name} in module {moduleName env name} is in the goal closure but its type could not be scanned within the depth bound for the proposition test: a too-deep type is a finding, never a silent non-proposition"
  for name in undecidedOutside do
    infos := infos.push
      s!"Regel N: definition {name} in module {moduleName env name} has a type that could not be scanned within the depth bound for the proposition test: a too-deep type is a finding, never a silent non-proposition"
  for name in imZiel do
    unless pinned name do
      fehler := fehler.push
        s!"Regel N: unnamed statement {name} in module {moduleName env name} is used in the goal closure but is not pinned"
    let some (.defnInfo info) := env.find? name | continue
    infos := infos ++ (← statementScan env name info true)
  let scanned ← inParts (waisen.qsort fun a b => a.1.lt b.1) fun part => do
      let mut infos : Array String := #[]
      for (name, grund) in part do
        unless pinned name do
          infos := infos.push
            s!"Regel N: unnamed statement {name} in module {moduleName env name} is used as a statement outside the goal closure ({grund}) but is not pinned"
        let some (.defnInfo info) := env.find? name | continue
        infos := infos ++ (← statementScan env name info true)
      return infos
  for found in scanned do
    infos := infos ++ found
  return (fehler, infos)

end Gabbro.Core.Waechter
