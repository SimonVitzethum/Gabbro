module

public import Core.Sicherheit.Base.Impl.Config
public import Core.Ast.Variant.Values

@[expose] public section

namespace Gabbro.Core.Base.Impl

open Gabbro.Core.Ast
open Gabbro.Core.Ast.Semantik

/-- The non-negative value of a loop measure at the current environment. The measure's lower bound
    is proved non-negative by its own witness, so `toNat` is exact. -/
def measureValue {scope : Scope} (env : Umgebung scope) (measure : Measure scope) : Nat :=
  (measure.expression.wert env).wert.toNat

mutual

/-- Whether any division node of an expression has a zero runtime divisor. `Expr.div` carries a
    static `Divisor` witness, so this is false for every checked expression. -/
def exprDividesByZero {scope : Scope} {ty : Ty .value} (env : Umgebung scope) :
    Expr scope ty → Bool
  | .div left right _ => (right.wert env).wert == 0 ||
      exprDividesByZero env left || exprDividesByZero env right
  | .binary _ left right => exprDividesByZero env left || exprDividesByZero env right
  | .neg operand | .not operand => exprDividesByZero env operand
  | .compare _ left right | .logic _ left right =>
      exprDividesByZero env left || exprDividesByZero env right
  | .arrayValue items _ _ => itemsDividesByZero env items
  | .arrayIndex base index _ _ => exprDividesByZero env base || exprDividesByZero env index
  | .tupleValue first second tail => exprDividesByZero env first || exprDividesByZero env second ||
      itemsDividesByZero env tail
  | .tupleField base _ => exprDividesByZero env base
  | .recordValue _ args _ _ => labeledDividesByZero env args
  | .recordField base _ _ _ => exprDividesByZero env base
  | .variantValue _ _ _ _ _ _ payload => caseDividesByZero env payload
  | .textConcat left right | .substring left _ right =>
      exprDividesByZero env left || exprDividesByZero env right
  | .textIndex base offset => exprDividesByZero env base || exprDividesByZero env offset
  | .textLength base => exprDividesByZero env base
  | _ => false

/-- Divisor scan for expression sequences. -/
def itemsDividesByZero {scope : Scope} {types : List (Ty .value)} (env : Umgebung scope) :
    ExprItems scope types → Bool
  | .empty => false
  | .next head tail => exprDividesByZero env head || itemsDividesByZero env tail

/-- Divisor scan for labelled argument sequences. -/
def labeledDividesByZero {scope : Scope} {labels : List Identifier}
    {types : List (Ty .value)} (env : Umgebung scope) : LabeledItems scope labels types → Bool
  | .empty => false
  | .next _ head tail => exprDividesByZero env head || labeledDividesByZero env tail

/-- Divisor scan for a variant payload. -/
def caseDividesByZero {scope : Scope} {ty : Option (Ty .value)} (env : Umgebung scope) :
    CasePayload scope ty → Bool
  | .nullary _ => false
  | .value expression => exprDividesByZero env expression

end

/-- A dynamic value paired with its type witness. -/
abbrev Slot := Sigma fun ty : Ty .value => Wert ty

/-- Prepend typed slots to an environment; the first binding is the newest. Returns `none` when a
    slot's type witness does not match its binding. -/
def prependSlots {scope : Scope} (env : Umgebung scope) (slots : List Slot)
    (bindings : List Binding) : Option (Umgebung (bindings ++ scope)) :=
  match bindings, slots with
  | [], [] => some env
  | binding :: rest, value :: values => do
      let inner ← prependSlots env values rest
      if h : binding.type = value.1 then
        some (Umgebung.erweitere inner binding (cast (congrArg Wert h.symm) value.2))
      else none
  | _, _ => none
termination_by bindings.length

/-- The named tuple components in scope order (newest first). -/
def tupleNamedSlots (pattern : TuplePattern) (types : List (Ty .value))
    (value : Wert (tupleType types)) : List Slot :=
  ((List.ofFn fun i : Fin types.length =>
    match pattern.names[i.val]? with
    | some (some _) => some (⟨types.get i, tupleGet types i value⟩ : Slot)
    | _ => none)).filterMap id |>.reverse

/-- Bind the arguments of a call in parameter-list order; the last parameter is the newest local. -/
def bindArgs {scope : Scope} (env : Umgebung scope) (args : List (TypedExpr scope))
    (parameters : List Binding) : Option (Umgebung (parameters.reverse ++ scope)) :=
  let slots := (args.map (fun argument => (⟨argument.1, argument.2.wert env⟩ : Slot))).reverse
  prependSlots env slots parameters.reverse

/-- The braced body's executable block packed with its binder prefix. -/
def BracedData (result : Option (Ty .value)) (scope : Scope) : Type :=
  Σ after : Scope, BBlock result scope after × List Binding

/-- Decompose a braced body into its executable block and binder prefix. -/
def bracedData {result : Option (Ty .value)} {scope : Scope}
    (body : BBraced result scope) : BracedData result scope :=
  match body with
  | .braces block => ⟨_, block, BBlock.bindings block⟩

/-- The scope identity of a braced body's binder prefix. -/
theorem bracedData_identity {result : Option (Ty .value)} {scope : Scope}
    (body : BBraced result scope) :
    (bracedData body).1 = (bracedData body).2.2 ++ scope := by
  cases body with
  | braces block => exact BBlock.bindings_append block

/-- Select the arm at a given tag index; the wildcard arm consumes all remaining cases. -/
def selectArm {result : Option (Ty .value)} {scope : Scope} {allow : Bool}
    {labels : List Identifier} {payloads : List (Option (Ty .value))}
    (arms : VariantArms result scope allow labels payloads) (index : Nat) :
    Option (Σ after : Scope, BBlock result scope after × List Binding) :=
  match arms with
  | .done => none
  | .nullary _ _ body rest =>
      if index = 0 then some (bracedData body) else selectArm rest (index - 1)
  | .payload _ _ _ body rest =>
      if index = 0 then some (bracedData body) else selectArm rest (index - 1)
  | .wildcard body _ _ => some (bracedData body)

end Gabbro.Core.Base.Impl
