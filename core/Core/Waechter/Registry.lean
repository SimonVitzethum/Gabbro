module
public meta import Lean
public meta import Core.Waechter.Dependencies

open Lean Meta

namespace Gabbro.Core.Waechter

public inductive RegistryOrigin where
  | surface
  | core

public inductive OriginStatements : RegistryOrigin → Type where
  | surface (parse elaboration occurrence : Prop) : OriginStatements .surface
  | core (origin : Prop) : OriginStatements .core

public inductive OriginProofs : {origin : RegistryOrigin} → OriginStatements origin → Type where
  | surface {P E O : Prop} (parse : P) (elaboration : E) (occurrence : O) :
      OriginProofs (.surface P E O)
  | core {P : Prop} (origin : P) : OriginProofs (.core P)

public structure RegistryStatements (_constructor : Name) (origin : RegistryOrigin) where
  realization : OriginStatements origin
  acceptanceRule : Prop
  idealRule : Prop
  unitsAndCommutation : Prop
  implementationRule : Prop
  preservation : Prop
  jointlySatisfiable : Prop

public structure RegistrySchema (constructor : Name) where
  origin : RegistryOrigin
  statements : RegistryStatements constructor origin

public structure RegistryEntry (constructor : Name) (schema : RegistrySchema constructor) where
  realization : OriginProofs schema.statements.realization
  acceptanceRule : schema.statements.acceptanceRule
  idealRule : schema.statements.idealRule
  unitsAndCommutation : schema.statements.unitsAndCommutation
  implementationRule : schema.statements.implementationRule
  preservation : schema.statements.preservation
  jointlySatisfiable : schema.statements.jointlySatisfiable

/-- Evidence for the complete pinned packet of a constructor or an auxiliary form. -/
public structure RegistryPacketProof (_form : Name) (packet : Prop) : Prop where
  proof : packet

/-- A scoped constructor must carry the standard schema and every pinned packet obligation. -/
public structure RegistryPacketEntry (constructor : Name) (schema : RegistrySchema constructor)
    (packet : Prop) where
  entry : RegistryEntry constructor schema
  packetProof : packet

public meta structure RegistryPacket where
  form : Name
  statement : Name
  proof : Option Name := none

public meta structure RegistryFamily where
  inductiveName : Name
  schema : Name
  entries : Array (Name × Name)
  openEntries : Array (Name × Name) := #[]

private meta def packetErrors (row : RegistryPacket) (pinNames : Array Name)
    (closing : Bool) (expected : Expr) : MetaM (Array String) := do
  let env ← getEnv
  let valid := match env.find? row.statement with
    | some (.defnInfo info) =>
      isCoreConstant env row.statement && pinNames.contains row.statement && info.type.isProp
    | _ => false
  unless valid do
    return #[s!"registry form {row.form} lacks a pinned proposition {row.statement}"]
  if let some proof := row.proof then
    if let some info := env.find? proof then
      if isCoreConstant env proof && (← isDefEq info.type expected) then
        return #[]
    return #[s!"registry entry {proof} lacks the required typed proofs for {row.form} ({row.statement})"]
  if closing then
    return #[s!"open registry form {row.form} still requires proofs for {row.statement}"]
  logInfo m!"open registry form {row.form} requires proofs for {row.statement}"
  return #[]

/-- Auxiliary forms carry their own pinned propositions. For configured inductives
    the guard can also compare their rows with the actual constructors. -/
public meta def auxiliaryRegistryErrors (rows : Array RegistryPacket) (pinNames : Array Name)
    (closing : Bool) (families : Array Name) : MetaM (Array String) := do
  let env ← getEnv
  let mut errors := #[]
  let mut supplied : NameSet := {}
  for row in rows do
    if supplied.contains row.form then
      errors := errors.push s!"duplicate auxiliary registry entry for {row.form}"
    else
      supplied := supplied.insert row.form
      unless isCoreConstant env row.form do
        errors := errors.push s!"unknown auxiliary registry form {row.form}"
      let expected := mkApp2 (mkConst ``RegistryPacketProof) (toExpr row.form) (mkConst row.statement)
      errors := errors ++ (← packetErrors row pinNames closing expected)
  for family in families do
    let some (.inductInfo info) := env.find? family |
      errors := errors.push s!"expected an inductive for auxiliary registry family {family}"
      continue
    unless isCoreConstant env family do
      errors := errors.push s!"auxiliary registry family {family} is outside Core"
    for ctor in info.ctors do
      unless supplied.contains ctor do
        errors := errors.push s!"missing auxiliary registry entry for {ctor}"
  return errors

private meta def validSchema (env : Environment) (name : Name) : MetaM Bool := do
  let expected := mkForall `constructor .default (mkConst ``Name)
    (mkApp (mkConst ``RegistrySchema) (mkBVar 0))
  match env.find? name with
  | some schema => if isCoreConstant env name then isDefEq schema.type expected else pure false
  | none => pure false

/-- Whether `e` reduces (default transparency) to the constant `True`. -/
private meta def isTrueExpr (e : Expr) : MetaM Bool := do
  let w ← whnf e
  return w.getAppFn.constName? == some `True

/-- Whether `True` occurs in `e` at a position from which it deletes the surrounding obligation:
    under a disjunction (either side proves the whole, `Or.inr trivial`), or in the body of a
    `∀`/`∃` (a body that is, or contains at a deleting position, `True` proves the quantified
    statement regardless of the rest). A `True` under `∧` or `↔` deletes nothing (`P ∧ True` is
    `P`, and its proof still owes `P`), so it is not reported. `fuel` bounds the search depth
    (schema statements are shallow); exhaustion reports nothing rather than looping. -/
private meta def hasDeletingTrue : Nat → Bool → Expr → MetaM Bool
  | 0, _, _ => pure false
  | fuel + 1, deleting, e => do
    let w ← whnf e
    match w with
    | .forallE _ domain body _ =>
      return (← hasDeletingTrue fuel false domain) || (← hasDeletingTrue fuel true body)
    | .lam _ _ body _ =>
      return ← hasDeletingTrue fuel deleting body
    | _ =>
      match w.getAppFn.constName? with
      | some `True => return deleting
      | some ``Or =>
        let mut found := false
        for arg in w.getAppArgs do
          if ← hasDeletingTrue fuel true arg then found := true
        return found
      | some ``Exists =>
        let args := w.getAppArgs.toList
        let mut found := false
        for arg in args.dropLast do
          if ← hasDeletingTrue fuel false arg then found := true
        match args.getLast? with
        | some last =>
          if ← hasDeletingTrue fuel true last then found := true
        | none => pure ()
        return found
      | some ``And | some ``Iff | some ``Not =>
        let mut found := false
        for arg in w.getAppArgs do
          if ← hasDeletingTrue fuel deleting arg then found := true
        return found
      | _ => return false

/-- The fields of a registry schema value that are the constant `True`, or carry `True` under a
    deleting junctor: a schema field must state the obligation it names, so a field weakened to
    `True` (with its entry rewritten to match) is refused here, beside the pin on the schema
    itself. The schema applied to the constructor is reduced and its statement fields read off;
    a schema value that does not reduce to the structure constructors simply yields no `True`
    finding, and the pin on the schema covers its text. -/
private meta def schemaTrueFieldErrors (env : Environment) (schema : Name)
    (ctor : Name) : MetaM (Array String) := do
  let some (.defnInfo _) := env.find? schema | return #[]
  let w ← whnf (mkApp (mkConst schema) (toExpr ctor))
  let mut errors := #[]
  for arg in w.getAppArgs do
    let st ← whnf arg
    if st.getAppFn.constName? == some ``RegistryStatements then
      let fields := st.getAppArgs
      let names := #[`acceptanceRule, `idealRule, `unitsAndCommutation,
        `implementationRule, `preservation, `jointlySatisfiable]
      let propsStart := if fields.size >= 9 then 3 else 2
      for (field, value) in names.zip (fields.drop propsStart) do
        if (← isTrueExpr value) || (← hasDeletingTrue 64 false value) then
          errors := errors.push
            (s!"registry schema {schema} for {ctor} has the field {field} as True or with " ++
              "True under a deleting junctor (∨/∀/∃): " ++
              "a schema field must state its obligation, never True")
      match fields[propsStart - 1]? with
      | some value =>
        let rw ← whnf value
        for sub in rw.getAppArgs do
          if (← isTrueExpr sub) || (← hasDeletingTrue 64 false sub) then
            errors := errors.push
              (s!"registry schema {schema} for {ctor} has a True component in its " ++
                "realization field: a schema field must state its obligation, never True")
      | none => pure ()
  return errors

/-- Compares configured families with Lean's actual constructor lists. Each constructor must have one
    typed Core entry. Constructor-specific schemas extend a pinned family schema while retaining it
    for the other constructors. The schema selects source or internal origin. This guard checks coverage
    and typing. The intended meaning and non-degeneracy of the propositions require review and pins. -/
public meta def registryErrors (families : Array RegistryFamily) (packetEntries : Array RegistryPacket)
    (pinNames : Array Name) (closing : Bool)
    (constructorSchemas : Array (Name × Name) := #[]) : MetaM (Array String) := do
  let env ← getEnv
  let mut errors := #[]
  let mut overrides : Std.HashMap Name Name := {}
  for (constructor, schema) in constructorSchemas do
    if overrides.contains constructor then
      errors := errors.push s!"duplicate registry schema for {constructor}"
    else
      let schemaOK ← validSchema env schema
      if pinNames.contains schema && schemaOK then
        overrides := overrides.insert constructor schema
      else
        errors := errors.push s!"invalid pinned registry schema {schema} for {constructor}"
  let mut registered : NameSet := {}
  let mut constructors : NameSet := {}
  for family in families do
    if registered.contains family.inductiveName then
      errors := errors.push s!"duplicate registry family {family.inductiveName}"
    registered := registered.insert family.inductiveName
    let some (.inductInfo info) := env.find? family.inductiveName |
      errors := errors.push s!"expected an inductive for registry family {family.inductiveName}"
      continue
    for ctor in info.ctors do
      constructors := constructors.insert ctor
    unless isCoreConstant env info.name do
      errors := errors.push s!"registry family {info.name} is outside Core"
    let schemaOK ← validSchema env family.schema
    unless schemaOK do
      errors := errors.push s!"invalid registry schema function {family.schema}"
    unless pinNames.contains family.schema do
      errors := errors.push
        (s!"registry family schema {family.schema} for {info.name} is not pinned: " ++
          "pin every family schema like a schema override")
    unless pinNames.contains `Gabbro.Core.Waechter.registryPinRoot do
      errors := errors.push
        (s!"registry entries of {info.name} are not covered by a pinned collective root: " ++
          "pin `Gabbro.Core.Waechter.registryPinRoot")
    let schemaFor := fun constructor => (overrides[constructor]?).getD family.schema
    for ctor in info.ctors do
      errors := errors ++ (← schemaTrueFieldErrors env (schemaFor ctor) ctor)
    let mut supplied : NameSet := {}
    for (ctor, entry) in family.entries do
      if !info.ctors.contains ctor then
        errors := errors.push s!"unknown registry constructor {ctor} for {info.name}"
        continue
      if supplied.contains ctor then
        errors := errors.push s!"duplicate registry entry for {ctor}"
      supplied := supplied.insert ctor
      let some value := env.find? entry |
        errors := errors.push s!"registry entry declaration {entry} is missing"
        continue
      let index := toExpr ctor
      let expected := mkApp2 (mkConst ``RegistryEntry) index (mkApp (mkConst (schemaFor ctor)) index)
      if !isCoreConstant env entry || !schemaOK || !(← isDefEq value.type expected) then
        errors := errors.push s!"registry entry {entry} lacks the required typed proofs for {ctor}"
    let packetRows := (packetEntries.filter fun row => info.ctors.contains row.form) ++
      family.openEntries.map (fun (form, packet) => ⟨form, packet, none⟩)
    for row in packetRows do
      let ctor := row.form
      if !info.ctors.contains ctor then
        errors := errors.push s!"unknown registry constructor {ctor} for {info.name}"
        continue
      if supplied.contains ctor then
        errors := errors.push s!"duplicate registry entry for {ctor}"
      supplied := supplied.insert ctor
      if schemaOK then
        let index := toExpr ctor
        let expected := mkApp3 (mkConst ``RegistryPacketEntry) index (mkApp (mkConst (schemaFor ctor)) index)
          (mkConst row.statement)
        errors := errors ++ (← packetErrors row pinNames closing expected)
    for ctor in info.ctors do
      unless supplied.contains ctor do
        errors := errors.push s!"missing registry entry for {ctor}"
  for row in packetEntries do
    unless constructors.contains row.form do
      errors := errors.push s!"unknown packet registry constructor {row.form}"
  for (constructor, _) in constructorSchemas do
    unless constructors.contains constructor do
      errors := errors.push s!"unknown registry constructor for schema override {constructor}"
  return errors

end Gabbro.Core.Waechter
