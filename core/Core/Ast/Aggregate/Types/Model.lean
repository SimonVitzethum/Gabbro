module

public import Core.Text.Lexeme
public import Core.Ast.LowLevel.AddressSpace
public import Core.Ast.TextValue.Bytes

@[expose] public section

namespace Gabbro.Core.Ast

open Gabbro.Core.Text

/-- A written name. Contextual keyword exclusions belong to the production that binds it. -/
def Identifier := { name : RawText // ∃ c rest, name = c :: rest ∧
  isNameStart c ∧ ∀ a ∈ rest, isNamePart a }

def ordinaryAtomWord (word : RawText) : Prop :=
  word ≠ "true".toList ∧ word ≠ "false".toList ∧ word ≠ "lenof".toList ∧
    word ≠ "Some".toList ∧ word ≠ "None".toList

def ordinaryLocal (name : Identifier) : Prop := ordinaryAtomWord name.val

inductive CarrierAccess where
  | read
  | write
  deriving DecidableEq

/-- The position from the end of a declaration scope is stable when later declarations extend it. -/
structure CarrierEffect where
  declaration : Nat
  carrier : RawText
  access : CarrierAccess
  deriving DecidableEq

/-- Kinds separate value types from other type-level forms as they are introduced. -/
inductive Kind where
  | value

/-- Pointer rights written at the type: read, write, or both. Execute rights
    and owner marks are refused at the surface (no `x`, no `own`); they belong
    to the parallel owner-mark branch. -/
inductive PtrRecht where
  | r
  | w
  | rw
  deriving DecidableEq, Repr

/-- The surface spelling of pointer rights. Only `r`, `w` and `rw` exist;
    `x` and `own@…` are refused (no grammar arm admits them). -/
def PtrRecht.spelling : PtrRecht → List Char
  | .r => ['r']
  | .w => ['w']
  | .rw => ['r', 'w']

def PtrRecht.token (recht : PtrRecht) : Token := .word recht.spelling

theorem PtrRecht.spelling_injective : Function.Injective PtrRecht.spelling := by
  intro a b same
  cases a <;> cases b <;> first | rfl | (cases same)

inductive Ty : Kind → Type where
  /-- Integers with inclusive, architecture-independent bounds. -/
  | int (lo hi : Int) : Ty .value
  | bool : Ty .value
  | array (element : Ty .value) (count : Nat) : Ty .value
  | productEnd : Ty .value
  | product (head tail : Ty .value) : Ty .value
  | record (name : List Char) (labels : List (List Char)) (layout : Ty .value) : Ty .value
  | recordSchema (name : List Char) (labels : List (List Char)) (layout : Ty .value) : Ty .value
  | sumEnd : Ty .value
  | sum (head tail : Ty .value) : Ty .value
  | variant (name : List Char) (labels : List (List Char)) (hasPayload : List Bool) (layout : Ty .value) : Ty .value
  | variantSchema (name : List Char) (labels : List (List Char)) (hasPayload : List Bool) (layout : Ty .value) : Ty .value
  | text (capacity : Nat) : Ty .value
  | carrierSchema (count : Nat) (labels : List (List Char)) (layout : Ty .value) (exported : Bool) : Ty .value
  | effectGroupSchema (effects : List CarrierEffect) : Ty .value
  | address (space : LowLevel.AddressSpace) : Ty .value
  | ownedRegion : Ty .value
  | regionView (element : Ty .value) : Ty .value
  /-- A checked capability: an address in `space` with `recht` to a `referent`.
      There is no integer-to-pointer conversion; producers name a live table. -/
  | ptr (space : LowLevel.AddressSpace) (recht : PtrRecht) (referent : Ty .value) : Ty .value
  deriving DecidableEq

/-- A positional product has a right-associated, explicitly terminated representation. -/
def tupleType : List (Ty .value) → Ty .value
  | [] => .productEnd
  | head :: tail => .product head (tupleType tail)

/-- The principal element type of a homogeneous literal. Integer elements use their interval hull. -/
def arrayJoin : Ty .value → Ty .value → Option (Ty .value)
  | .int lo hi, .int lower upper => some (.int (min lo lower) (max hi upper))
  | a, b => if a = b then some a else none

def arrayElement : List (Ty .value) → Option (Ty .value)
  | [] => some .productEnd
  | [type] => some type
  | head :: next :: tail => (arrayElement (next :: tail)).bind (arrayJoin head)

structure Binding where
  name : Identifier
  type : Ty .value
  mutable : Bool
  constant : Bool
  secret : Bool := false

abbrev Scope := List Binding

/-- The nearest declaration of a written carrier name fixes its index bound. -/
def Scope.carrierCount (scope : Scope) (name : Identifier) : Option Nat :=
  match scope.find? (fun binding => binding.name.val == name.val) with
  | some binding =>
    match binding.type with
    | .carrierSchema count .. => some count
    | .int .. | .bool | .array .. | .productEnd | .product .. | .record .. | .recordSchema ..
    | .sumEnd | .sum .. | .variant .. | .variantSchema .. | .text .. | .effectGroupSchema ..
    | .address .. | .ownedRegion | .regionView .. | .ptr .. => none
  | none => none

/-- Finite carriers of equal count share the same checked numerical index type. -/
def indexType (count : Nat) : Ty .value := .int 0 ((count : Int) - 1)

/-- The nearest carrier declaration also fixes its row layout: the count with
    the schema layout. A pointer to the carrier denotes this layout. -/
def Scope.carrierLayout (scope : Scope) (name : Identifier) : Option (Nat × Ty .value) :=
  match scope.find? (fun binding => binding.name.val == name.val) with
  | some binding =>
    match binding.type with
    | .carrierSchema count _ layout _ => some (count, layout)
    | .int .. | .bool | .array .. | .productEnd | .product .. | .record .. | .recordSchema ..
    | .sumEnd | .sum .. | .variant .. | .variantSchema .. | .text .. | .effectGroupSchema ..
    | .address .. | .ownedRegion | .regionView .. | .ptr .. => none
  | none => none

/-- The row layout agrees with the index bound from the same declaration. -/
theorem Scope.carrierLayout_count (scope : Scope) (name : Identifier) (count : Nat) (layout : Ty .value)
    (found : scope.carrierLayout name = some (count, layout)) :
    scope.carrierCount name = some count := by
  unfold Scope.carrierLayout at found
  unfold Scope.carrierCount at ⊢
  generalize scope.find? (fun binding => binding.name.val == name.val) = q at found ⊢
  cases q with
  | none => cases found
  | some binding =>
    obtain ⟨_, btype, _, _⟩ := binding
    cases btype with
    | carrierSchema => cases found; rfl
    | _ => cases found

/-- Newest binder first. Uses carry a typed de Bruijn index; resolution of a written
    name must select the nearest binding under the applicable scope rules. -/
inductive Local : Scope → Ty .value → Type where
  | here : Local (binding :: outer) binding.type
  | there : Local outer type → Local (binding :: outer) type

def Local.binding : Local scope type → Binding
  | @here binding _ => binding
  | .there ref => ref.binding

def Local.index : Local scope type → Nat
  | .here => 0
  | .there ref => ref.index + 1

/-- A written occurrence resolves to the nearest binding with that spelling. -/
def Local.nameVisible : Local scope type → Prop
  | .here => True
  | @there _ _ binding ref => binding.name.val ≠ ref.binding.name.val ∧ ref.nameVisible

def Ty.valueBinding : Ty .value → Prop
  | .recordSchema .. | .variantSchema .. | .carrierSchema .. | .effectGroupSchema .. => False
  | .ownedRegion | .regionView _ => False
  | _ => True

def Local.visible (ref : Local scope type) : Prop :=
  type.valueBinding ∧ ref.nameVisible

/-- A declared carrier resolved for pointer formation: the name with its
    count, labels, row layout and export flag from the nearest binding.
    The runtime slot storage this denotes is open (no carrier memory yet). -/
structure CarrierRef (scope : Scope) (count : Nat) (labels : List (List Char))
    (layout : Ty .value) (exported : Bool) where
  name : Identifier
  ordinary : ordinaryLocal name
  schema : Local scope (.carrierSchema count labels layout exported)
  visible : schema.nameVisible
  spelled : schema.binding.name.val = name.val

def recordValueType (name : List Char) (labels : List Identifier) (types : List (Ty .value)) :
    Ty .value :=
  .record name (labels.map Subtype.val) (tupleType types)

def recordSchemaType (name : List Char) (labels : List Identifier) (types : List (Ty .value)) :
    Ty .value :=
  .recordSchema name (labels.map Subtype.val) (tupleType types)

/-- Resolving a field at a program point requires an unambiguous declared label. -/
def RecordFieldAt (labels : List Identifier) (field : Identifier) (index : Nat) : Prop :=
  (labels.map Subtype.val).Nodup ∧ labels[index]? = some field

structure RecordRef (scope : Scope) (labels : List Identifier) (types : List (Ty .value)) where
  name : Identifier
  ordinary : ordinaryLocal name
  schema : Local scope (recordSchemaType name.val labels types)
  visible : schema.nameVisible
  spelled : schema.binding.name.val = name.val
  shape : labels.length = types.length
  distinct : (labels.map Subtype.val).Nodup

/-- Actuals can be supplied in source order. Each declared field selects one distinct actual. -/
structure RecordArguments (labels : List Identifier) (types : List (Ty .value))
    (actualLabels : List Identifier) (actualTypes : List (Ty .value)) where
  arity : types.length = actualTypes.length
  distinct : (actualLabels.map Subtype.val).Nodup
  slot : Fin types.length → Fin actualTypes.length
  label : ∀ i, labels[i.val]? = actualLabels[(slot i).val]?

def variantLayout : List (Option (Ty .value)) → Ty .value
  | [] => .sumEnd
  | head :: tail => .sum (head.getD .productEnd) (variantLayout tail)

/-- The two cases of the carrier index option use the ordinary tagged layout.
    The empty identity is reserved for generated types and cannot name a declaration. -/
def indexOptionType (count : Nat) : Ty .value :=
  .variant [] ["Some".toList, "None".toList] [true, false]
    (variantLayout [some (indexType count), none])

def indexSomeName : Identifier :=
  ⟨"Some".toList, 'S', ['o', 'm', 'e'], rfl, .inl (.inr (.inl (by decide))), by
    intro c member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> exact .inl (.inl (.inl (by decide)))⟩

def indexNoneName : Identifier :=
  ⟨"None".toList, 'N', ['o', 'n', 'e'], rfl, .inl (.inr (.inl (by decide))), by
    intro c member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> exact .inl (.inl (.inl (by decide)))⟩

def indexIsSomeName : Identifier :=
  ⟨"is_some".toList, 'i', ['s', '_', 's', 'o', 'm', 'e'], rfl, .inl (.inl (by decide)), by
    intro c member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact .inl (.inl (.inl (by decide))) | exact .inl (.inr rfl)⟩

def indexOptionLabels : List Identifier := [indexSomeName, indexNoneName]

def indexOptionPayloads (count : Nat) : List (Option (Ty .value)) := [some (indexType count), none]

def variantValueType (name : List Char) (labels : List Identifier) (payloads : List (Option (Ty .value))) : Ty .value :=
  .variant name (labels.map Subtype.val) (payloads.map Option.isSome) (variantLayout payloads)

def variantSchemaType (name : List Char) (labels : List Identifier) (payloads : List (Option (Ty .value))) : Ty .value :=
  .variantSchema name (labels.map Subtype.val) (payloads.map Option.isSome) (variantLayout payloads)

def Ty.variantLabels : Ty .value → List (List Char)
  | .variantSchema _ labels _ _ => labels
  | _ => []

def availableCase (scope : Scope) (label : Identifier) : Prop :=
  ((scope.flatMap fun binding => binding.type.variantLabels).count label.val = 1) ∧
    ∀ binding ∈ scope, binding.name.val ≠ label.val

structure VariantRef (scope : Scope) (labels : List Identifier) (payloads : List (Option (Ty .value))) where
  name : Identifier
  schema : Local scope (variantSchemaType name.val labels payloads)
  visible : schema.nameVisible
  spelled : schema.binding.name.val = name.val
  shape : labels.length = payloads.length
  distinct : (labels.map Subtype.val).Nodup

end Gabbro.Core.Ast
