module

public import Core.Base.Registry
public import Core.Ast.Tree.Root
public import Core.Ast.Tree.Statement

@[expose] public section

namespace Gabbro.Core.Base

open Gabbro.Core.Ast

/-- The structured core constructs. `Body` is the block family of the enclosing `BStmt`, so a
    branch or loop body is a structured tree, never a jump target. `result` is the enclosing
    function's result type, as in `Stmt`. -/
inductive BCore (Body : Option (Ty .value) → Scope → Type)
    (result : Option (Ty .value)) : Scope → Scope → Type where
  /-- Bind an immutable local from a pure expression (`Stmt.letValue`, `Befehl.binden`). -/
  | letImmutable (name : Identifier) (ordinary : ordinaryLocal name) (value : Expr scope ty) :
      BCore Body result scope (⟨name, ty, false, false, false⟩ :: scope)
  /-- Bind a mutable local with a written type (`Stmt.letMutable`, `Befehl.bindeWert`). -/
  | letMutable (name : Identifier) (ordinary : ordinaryLocal name) (written : WrittenType)
      (valid : written.valid scope) (value : Expr scope ty) (fits : Fits ty written.type) :
      BCore Body result scope (written.binding name true false :: scope)
  /-- Bind a mutable local with the initializer's exact inferred type (`Stmt.letMutableValue`). -/
  | letMutableValue (name : Identifier) (ordinary : ordinaryLocal name) (value : Expr scope ty) :
      BCore Body result scope (⟨name, ty, true, false, false⟩ :: scope)
  /-- Assign a fitting value to a writable integer local (`Stmt.assignVar`, `Befehl.zuweisen`). -/
  | assign (ref : Local scope (.int lo hi)) (visible : ref.visible)
      (writable : ref.binding.mutable = true) (value : Expr scope (.int valueLo valueHi))
      (fits : Fits (.int valueLo valueHi) (.int lo hi)) : BCore Body result scope scope
  /-- Update exactly one field of a writable record local (`Stmt.assignField`). -/
  | assignField (ref : Local scope (recordValueType record labels types)) (visible : ref.visible)
      (writable : ref.binding.mutable = true) (field : Identifier) (index : Fin types.length)
      (written : RecordFieldAt labels field index.val) (value : Expr scope source)
      (fits : Fits source (types.get index)) : BCore Body result scope scope
  /-- Run exactly one of two structured branches (`Stmt.ite`, `Befehl.springeWenn`). -/
  | ite (condition : Expr scope .bool) (yes no : Body result scope) : BCore Body result scope scope
  /-- Dispatch on the selected variant tag with exhaustive arms (`Stmt.variantMatch`). -/
  | variantMatch (value : Expr scope (variantValueType name labels payloads))
      (arms : VariantArms result scope false labels payloads) : BCore Body result scope scope
  /-- Dispatch on an index option with a structured `some` and `none` branch
      (`Carrier.Option.optionMatchForm`, `Befehl.optionIstBesetzt`). -/
  | optionMatch (value : Expr scope (indexOptionType count))
      (binder : Identifier) (ordinary : ordinaryLocal binder)
      (someBranch : Body result (⟨binder, indexType count, false, false, false⟩ :: scope))
      (noneBranch : Body result scope) : BCore Body result scope scope
  /-- Repeat a structured body while its condition holds, with a finite descent measure
      evaluated at the loop head (`Stmt.whileBounded`, `Befehl.pruefeMass`, `Befehl.whileTest`). -/
  | whileMeasure (condition : Expr scope .bool) (measure : Measure scope)
      (body : Body result scope) : BCore Body result scope scope
  /-- Iterate a body over a static integer range with a body-local index and a measure
      (`Stmt.forRange`, `Befehl.forAnfang`, `Befehl.forTest`). -/
  | forRange (name : Identifier) (ordinary : ordinaryLocal name)
      (lo : Expr scope (.int low lowHi)) (hi : Expr scope (.int highLo high))
      (staticLo : lo.static) (staticHi : hi.static)
      (body : Body result (rangeBinding name (min low high) (max high low) :: scope)) :
      BCore Body result scope scope
  /-- An unbounded structured service loop with an explicit exit label (`Stmt.forever`).
      That the loop is endless is the language's meaning, not an environment promise. -/
  | forever (label : Identifier) (body : Body result scope) : BCore Body result scope scope
  /-- Call a named function with typed arguments (`Stmt.directCall`, `Befehl.rufe`). -/
  | callDirect (callee : DirectCall scope) : BCore Body result scope scope
  /-- Call through a checked function value: the integer handle names a function selected by
      the checker, never an unchecked address (`Befehl.rufe` with an indirect target). -/
  | callIndirect (target : Expr scope (.int lo hi)) (arguments : List (TypedExpr scope)) :
      BCore Body result scope scope
  /-- Return a value fitting the declared function result (`Stmt.ret`, `Befehl.zurueck`). -/
  | returnValue (declared : result = some expected) (value : Expr scope ty)
      (fits : Fits ty expected) : BCore Body result scope scope
  /-- Return without a value, including the void option form (`Stmt.retVoid`, `Stmt.retOption`,
      `Befehl.rueckVoid`). -/
  | returnVoid (declared : result = none) : BCore Body result scope scope
  /-- Abandon the named enclosing loop or label without a value. -/
  | break (label : Identifier) : BCore Body result scope scope
  /-- Bind a positional product with a checked tuple pattern (`Stmt.tupleBind`). -/
  | letTuple (pattern : TuplePattern) (annotation : Option WrittenType)
      (checked : pattern.valid scope annotation (first :: second :: types))
      (value : Expr scope (tupleType (first :: second :: types))) :
      BCore Body result scope (pattern.bindings (first :: second :: types) ++ scope)
  /-- Bind an index option from its checked initializer (`Stmt.letOption`). -/
  | letOption (mutable : Bool) (name : Identifier) (ordinary : ordinaryLocal name)
      (carrier : Identifier) (resolved : scope.carrierCount carrier = some count)
      (value : OptionInitializer scope count) :
      BCore Body result scope (⟨name, indexOptionType count, mutable, false, false⟩ :: scope)

namespace BCore

/-- The register name of a core construct. -/
def entryName : BCore Body result before after → BName
  | .letImmutable .. => .letImmutable
  | .letMutable .. => .letMutable
  | .letMutableValue .. => .letMutableValue
  | .assign .. => .assign
  | .assignField .. => .assignField
  | .ite .. => .ite
  | .variantMatch .. => .variantMatch
  | .optionMatch .. => .optionMatch
  | .whileMeasure .. => .whileMeasure
  | .forRange .. => .forRange
  | .forever .. => .forever
  | .callDirect .. => .callDirect
  | .callIndirect .. => .callIndirect
  | .returnValue .. => .returnValue
  | .returnVoid .. => .returnVoid
  | .break .. => .break
  | .letTuple .. => .letTuple
  | .letOption .. => .letOption

end BCore

end Gabbro.Core.Base
