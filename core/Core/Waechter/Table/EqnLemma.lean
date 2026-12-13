module
public meta import Lean

open Lean

namespace Gabbro.Core.Waechter

/-- Lean's auxiliary-declaration naming (`CoreM.mkAuxDeclName`): `<infix>_<n>[_<m>]`, the
    numeric components appended by `Name.appendIndexAfter`. -/
public meta def auxNumbered (pfx p : String) : Bool :=
  p.startsWith pfx && ((p.drop pfx.length).toString.splitOn "_").all String.isNat

/-- Whether Lean itself knows `name` as a generated equation lemma. Shape alone is not
    registration (a user can declare `base.eq_1` before `base`, where Lean's reserved-name
    predicate is still false): the name must be the theorem Lean generates for a safe parent
    definition (the whole `eq_1 … eq_n` sequence present as theorems, or a registered matcher
    equation of a core matcher), its type must be an equality over that parent, it must follow
    the parent in its module, and (checked by `isGeneratedEquationLemma`) it carries no source
    range. -/
public meta def eqnLikeSuffix (s : String) : Bool :=
  s == "eq_def" || s == "eq_unfold" || (s.startsWith "eq_" && (s.drop 3).isNat)

/-- Name equality up to the private prefix. A matcher equation lemma is generated lazily, in
    whichever module first asks for the matcher's equations, and Lean names it under that
    module's private prefix (`mkPrivateName` of the generating module), while the matcher it
    speaks about keeps the name (and prefix) of its defining module. The audit environment
    and a plain-import environment need not reproduce the generating spelling, so private
    prefixes never discriminate; the remaining conditions (equality over the parent, the
    whole sequence, order, no source range) are what a forgery cannot satisfy together. -/
public meta def sameNameUpToPrivate (a b : Name) : Bool :=
  a == b || privateToUserName a == privateToUserName b

/-- The head constant of the left-hand side of the equality a type states, after stripping
    every binder (overlap hypotheses of a matcher equation are binders too, so they do not
    hide the equality). -/
public meta def equationLhsHead (type : Expr) : Option Name :=
  let body := type.getForallBody
  let lhs? := match body.getAppFn.constName?, body.getAppArgs with
    | some `Eq, #[_, lhs, _] => some lhs
    | some `HEq, #[_, lhs, _, _] => some lhs
    | _, _ => none
  lhs?.bind (·.getAppFn.constName?)

public meta def equationTypeOver (type : Expr) (parents : List Name) : Bool :=
  (equationLhsHead type).any fun head =>
    parents.any (sameNameUpToPrivate head)

/-- The spellings Lean may store an equation lemma under for one parent: the plain name
    and the exposed/private name of `mkEqLikeNameFor`. -/
public meta def eqnNameVariants (env : Environment) (parent : Name) (suffix : String) :
    List Name :=
  [Name.str parent suffix, Lean.Meta.mkEqLikeNameFor env parent suffix]

public meta def eqnSequenceOk (env : Environment) (parents : List Name) (suffix : String)
    (matcher : Bool) : Bool :=
  if suffix == "eq_def" || suffix == "eq_unfold" then !matcher
  else if !(suffix.startsWith "eq_" && (suffix.drop 3).isNat) then false
  else
    match (suffix.drop 3).toNat? with
    | none => false
    | some n => (List.range' 1 n).all fun i =>
      parents.any fun parent =>
        (eqnNameVariants env parent s!"eq_{i}").any fun cand =>
          (env.find? cand).any (· matches .thmInfo _)

public meta def eqnAfterParent (env : Environment) (name parent : Name) : Bool :=
  match env.getModuleIdxFor? name with
  | none => true
  | some idx =>
    let consts := env.header.moduleData[idx.toNat]!.constNames
    match consts.findIdx? (· == parent) with
    | none => true
    | some pi => (consts.findIdx? (· == name)).any (· > pi)

/-- Structural evidence that `lhsHead` is the matcher of a definition, from the constant
    table alone: the audit environment loads no environment extensions, so `isMatcherCore`
    (the matcher-info extension) is false there for every matcher, and a plain-import
    environment may lack the private entries. A genuine matcher is a definition named
    `<fn>.match_<k>`, and its function `<fn>` is a definition in the same module. -/
public meta def matcherParentDef (env : Environment) (lhsHead : Name) : Bool :=
  match lhsHead with
  | .str gp last =>
    auxNumbered "match_" last &&
    (env.find? lhsHead).any (· matches .defnInfo _) &&
    (match env.getModuleIdxFor? lhsHead with
    | none => (env.find? gp).any (· matches .defnInfo _)
    | some idx =>
      env.header.moduleData[idx.toNat]!.constNames.any fun c =>
        sameNameUpToPrivate c gp && (env.find? c).any (· matches .defnInfo _))
  | _ => false

public meta def equationLemmaShape (env : Environment) (name : Name) : Bool :=
  match env.find? name, name with
  | some (.thmInfo ci), .str p suffix =>
    let parents := [p, privateToUserName p]
    let lhsHead := equationLhsHead ci.type
    let matcherCase :=
      (parents.any (Lean.Meta.isMatcherCore env ·) ||
        lhsHead.any (Lean.Meta.isMatcherCore env ·) ||
        lhsHead.any (matcherParentDef env ·)) &&
      (Lean.Meta.Match.isMatchEqnTheorem env name ||
        eqnSequenceOk env parents suffix true) &&
      parents.any (eqnAfterParent env name)
    let plainCase := parents.any fun parent =>
      (env.setExporting false).isSafeDefinition parent &&
        (eqnNameVariants env parent suffix).any (· == name) &&
        eqnSequenceOk env parents suffix false && eqnAfterParent env name parent
    eqnLikeSuffix suffix && equationTypeOver ci.type parents && (matcherCase || plainCase)
  | _, _ => false

/-- A generated equation lemma of the audit environment: Lean-registered shape (above) and
    no source range of its own. A forged equation-shaped theorem carries the range of the
    line that wrote it. -/
public meta def isGeneratedEquationLemma {m : Type → Type} [Monad m] [MonadEnv m]
    [MonadLiftT BaseIO m] (env : Environment) (name : Name) : m Bool := do
  if !equationLemmaShape env name then return false
  return (← findDeclarationRanges? name).isNone

end Gabbro.Core.Waechter
