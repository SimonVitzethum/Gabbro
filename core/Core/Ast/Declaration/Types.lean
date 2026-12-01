module

public import Core.Ast.Aggregate.Carrier.Effects.Resolution
public import Core.Katalog.FirmwareNamen

@[expose] public section

namespace Gabbro.Core.Ast

/-- The return spelling determines the body's return index. -/
def writtenResult (result : Option WrittenType) : Option (Ty .value) := result.map WrittenType.type

structure RecordMember where
  name : Identifier
  written : WrittenType

def recordLabels (fields : List RecordMember) : List Identifier := fields.map RecordMember.name

def recordTypes (fields : List RecordMember) : List (Ty .value) :=
  fields.map (fun field => field.written.type)

def recordBinding (name : Identifier) (fields : List RecordMember) : Binding :=
  ⟨name, recordSchemaType name.val (recordLabels fields) (recordTypes fields), false, true, false⟩

def carrierBinding (name : Identifier) (count : Nat) (fields : List RecordMember) (exported : Bool) : Binding :=
  ⟨name, .carrierSchema count ((recordLabels fields).map Subtype.val)
    (tupleType (recordTypes fields)) exported, false, true, false⟩

/-- The count is available while the declared slot fields themselves are read. -/
def carrierFieldScope (before : Scope) (name : Identifier) (count : Nat) : Scope :=
  carrierBinding name count [] false :: before

structure TableDeclaration (before : Scope) where
  exported : Bool
  name : Identifier
  count : Nat
  fields : List RecordMember
  valid : ∀ field ∈ fields, field.written.valid (carrierFieldScope before name count)
  distinct : ((recordLabels fields).map Subtype.val).Nodup

def TableDeclaration.binding (table : TableDeclaration before) : Binding :=
  carrierBinding table.name table.count table.fields table.exported

structure VariantMember where
  label : Identifier
  payload : Option WrittenType

def variantLabels (cases : List VariantMember) : List Identifier := cases.map VariantMember.label

def variantPayloads (cases : List VariantMember) : List (Option (Ty .value)) :=
  cases.map (fun member => member.payload.map WrittenType.type)

def variantBinding (name : Identifier) (cases : List VariantMember) : Binding :=
  ⟨name, variantSchemaType name.val (variantLabels cases) (variantPayloads cases), false, true, false⟩

def VariantMember.valid (member : VariantMember) (scope : Scope) : Prop :=
  ordinaryLocal member.label ∧ member.label.val ≠ ['_'] ∧ ∀ type ∈ member.payload.toList, type.valid scope

/-- The induction principle closing a function's `drops` and loop measures:
    `nat` is the single lower-bounded integer measure, `lex` a lexicographic tuple
    and `strukturell` structural descent. Only `nat` has measure constructors in the
    model; the checker refuses the other two with the missing VC machinery. -/
inductive InduktionsPrinzip where
  | nat
  | lex
  | strukturell
  deriving DecidableEq, Repr

/-- A retained name is an ordinary local that is not a clause keyword. -/
def keepsName (name : Identifier) : Prop :=
  ordinaryLocal name ∧ name.val ∉ ["needs".toList, "gives".toList, "keeps".toList,
    "induc".toList, "decreases".toList, "effects".toList]

/-- The function contract clauses (surface `SKlausel` forms `needs`, `gives`,
    `keeps` and `induc`): `braucht` is the `requires` precondition over the
    parameter scope, checked at every call site; `gibt` is the `ensures`
    postcondition over the same scope, relating entry to return; `haelt` names
    the retained values; `folge` selects the induction principle closing
    `drops` (the existing `decreases` measure) and loop measures. -/
structure FnVertrag (scope : Scope) (parameters : List (Parameter scope)) where
  braucht : Option (Expr (functionScope scope parameters) .bool)
  gibt : Option (Expr (functionScope scope parameters) .bool)
  haelt : List {name : Identifier // keepsName name}
  folge : InduktionsPrinzip

/-- The empty contract: no clauses, `nat` principle. -/
def FnVertrag.leer (parameters : List (Parameter scope)) : FnVertrag scope parameters :=
  ⟨none, none, [], .nat⟩

/-- The header and body shared by the two function declaration forms. -/
structure Surface.FunctionArgs (scope : Scope) where
  name : Identifier
  ordinary : directName name
  parameters : List (Parameter scope)
  result : Option WrittenType
  valid : ∀ t ∈ result.toList, WrittenType.valid scope t
  measure : Option (Measure (functionScope scope parameters))
  body : BracedBlock (writtenResult result) (functionScope scope parameters)
  distinct : (parameters.map (fun p => p.name.val)).Nodup
  returns : result.isSome = true → body.returns = true
  effects : Option (EffectClause scope parameters) := none
  vertrag : FnVertrag scope parameters := FnVertrag.leer parameters

/-- The first async profile has no recursive async functions. -/
abbrev Surface.AsyncFunctionArgs (scope : Scope) :=
  {args : FunctionArgs scope // args.measure = none}

/-- Constant values can enter the declaration scope. Function signatures are resolved
    across the whole unit, allowing forward calls and checked recursive cycles. -/
inductive Decl : Scope → Scope → Type where
  | constant (name : Identifier) (ordinary : ordinaryLocal name) (written : WrittenType)
      (valid : written.valid before) (value : Expr before type) (staticValue : value.static) (fits : Fits type written.type) :
      Decl before (written.binding name false true :: before)
  | function (name : Identifier) (ordinary : directName name) (parameters : List (Parameter before))
      (result : Option WrittenType) (valid : ∀ t ∈ result.toList, WrittenType.valid before t)
      (decreases : Option (Measure (functionScope before parameters)))
      (body : BracedBlock (writtenResult result) (functionScope before parameters))
      (distinct : (parameters.map (fun p => p.name.val)).Nodup)
      (returns : result.isSome = true → body.returns = true)
      (effects : Option (EffectClause before parameters))
      (vertrag : FnVertrag before parameters := FnVertrag.leer parameters) :
      Decl before before
  /-- The ordinary record declaration installs its nominal schema in the declaration scope. -/
  | record (exported : Bool) (name : Identifier) (fields : List RecordMember)
      (valid : ∀ member ∈ fields, member.written.valid before)
      (distinct : ((recordLabels fields).map Subtype.val).Nodup) :
      Decl before (recordBinding name fields :: before)
  /-- The declared tag order determines the closed sum and its exhaustive matches. -/
  | tagged (exported : Bool) (name : Identifier) (first : VariantMember) (tail : List VariantMember)
      (valid : ∀ member ∈ first :: tail, member.valid before)
      (distinct : ((variantLabels (first :: tail)).map Subtype.val).Nodup) :
      Decl before (variantBinding name (first :: tail) :: before)
  | table (item : TableDeclaration before) : Decl before (item.binding :: before)
  | effectGroup (item : EffectGroupDeclaration before) : Decl before (item.binding :: before)

  /-- A firmware interface whose contract comes from the selected catalogue.
      The optional source annotation classifies observations of its endpoint. -/
  | environment (name : Identifier) (abi : Katalog.DienstAbi) (row : Katalog.FirmwareZeile)
      (secret : Bool := false) :
      Decl before before
  /-- Register the poll entry of a cold function. Calling it constructs
      a future with the captured parameters, and polling starts the body. -/
  | asyncFunction (args : Surface.AsyncFunctionArgs before) : Decl before before

def Surface.FunctionArgs.declaration (a : Surface.FunctionArgs scope) : Decl scope scope :=
  .function a.name a.ordinary a.parameters a.result a.valid a.measure a.body a.distinct a.returns a.effects
    a.vertrag

def Decl.functionArgs : Decl before after → Option (Surface.FunctionArgs before)
  | .function name ordinary parameters result valid measure body distinct returns effects vertrag =>
    some ⟨name, ordinary, parameters, result, valid, measure, body, distinct, returns, effects, vertrag⟩
  | .constant .. | .record .. | .tagged .. | .table .. | .effectGroup .. | .environment ..
  | .asyncFunction .. => none

def Decl.geheimerEndpunkt : Decl before after → Option Katalog.Endpunkt
  | .environment _ _ row true => some row.endpunkt
  | _ => none

/-- A source unit is an ordered sequence of declarations, initially in the empty scope. -/
inductive UnitBody : Scope → Scope → Type where
  | done : UnitBody scope scope
  | step : Decl before middle → UnitBody middle after → UnitBody before after

abbrev Unit := (after : Scope) × UnitBody [] after

abbrev Statement (result : Option (Ty .value)) (before : Scope) :=
  (after : Scope) × Stmt result before after

abbrev Statements (result : Option (Ty .value)) (before : Scope) :=
  (after : Scope) × Block result before after

end Gabbro.Core.Ast
