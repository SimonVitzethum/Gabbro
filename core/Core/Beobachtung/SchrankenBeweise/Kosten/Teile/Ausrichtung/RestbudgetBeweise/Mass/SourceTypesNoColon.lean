/-
  File:      core/Core/Beobachtung/SchrankenBeweise/Kosten/Teile/Ausrichtung/RestbudgetBeweise/Mass/SourceTypesNoColon.lean
  Subject:   Source-shaped types carry no generated private variant tag, including
             the layouts of declared variants and records.
-/
module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.Mass.KeinColonWert

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik
open Gabbro.Core.Text

/-- A source-shaped type: no generated private tag, and no generated private tag
    hidden in a declared layout. -/
def SourceTy : Ty .value → Prop
  | .variant name _ _ layout => (∀ suffix, name ≠ ':' :: suffix) ∧ SourceTy layout
  | .variantSchema name _ _ layout => (∀ suffix, name ≠ ':' :: suffix) ∧ SourceTy layout
  | .array element _ => SourceTy element
  | .product head tail => SourceTy head ∧ SourceTy tail
  | .record _ _ layout => SourceTy layout
  | .recordSchema _ _ layout => SourceTy layout
  | .sum head tail => SourceTy head ∧ SourceTy tail
  | .regionView element => SourceTy element
  | .ptr _ _ referent => SourceTy referent
  | .carrierSchema _ _ layout _ => SourceTy layout
  | _ => True

theorem SourceTy.keinColon {ty : Ty .value} (source : SourceTy ty) : KeinColonTy ty := by
  cases ty with
  | int lo hi => simp only [SourceTy, KeinColonTy]
  | bool => simp only [SourceTy, KeinColonTy]
  | array element count =>
      simp only [SourceTy, KeinColonTy] at source ⊢
      exact SourceTy.keinColon source
  | productEnd => simp only [SourceTy, KeinColonTy]
  | product head tail =>
      simp only [SourceTy, KeinColonTy] at source ⊢
      exact ⟨SourceTy.keinColon source.1, SourceTy.keinColon source.2⟩
  | record name labels layout =>
      simp only [SourceTy, KeinColonTy] at source ⊢
      exact SourceTy.keinColon source
  | recordSchema name labels layout =>
      simp only [SourceTy, KeinColonTy] at source ⊢
  | sumEnd => simp only [SourceTy, KeinColonTy]
  | sum head tail =>
      simp only [SourceTy, KeinColonTy] at source ⊢
      exact ⟨SourceTy.keinColon source.1, SourceTy.keinColon source.2⟩
  | variant name labels hasPayload layout =>
      simp only [SourceTy, KeinColonTy] at source ⊢
      exact source.1
  | variantSchema name labels hasPayload layout =>
      simp only [SourceTy, KeinColonTy] at source ⊢
      exact source.1
  | text capacity => simp only [SourceTy, KeinColonTy]
  | carrierSchema count labels layout exported =>
      simp only [SourceTy, KeinColonTy] at source ⊢
  | effectGroupSchema effects => simp only [SourceTy, KeinColonTy]
  | address space => simp only [SourceTy, KeinColonTy]
  | ownedRegion => simp only [SourceTy, KeinColonTy]
  | regionView element =>
      simp only [SourceTy, KeinColonTy] at source ⊢
      exact SourceTy.keinColon source
  | ptr space recht referent =>
      simp only [SourceTy, KeinColonTy] at source ⊢
      exact SourceTy.keinColon source
termination_by sizeOf ty

/-- All bindings of a source scope are source-shaped. -/
def ScopeSourceTy (scope : Scope) : Prop :=
  ∀ binding ∈ scope, SourceTy binding.type

theorem ScopeSourceTy.append {left right : Scope}
    (leftClean : ScopeSourceTy left) (rightClean : ScopeSourceTy right) :
    ScopeSourceTy (left ++ right) := by
  intro binding member
  rw [List.mem_append] at member
  rcases member with member | member
  · exact leftClean binding member
  · exact rightClean binding member

private theorem colon_not_nameStart : ¬ isNameStart ':' := by
  intro start
  rcases start with (⟨lo, _⟩ | ⟨lo, _⟩ | inList) | underscore
  · have bound : 97 ≤ 58 := by
      have boundNat : ('a'.toNat) ≤ (':'.toNat) := charLE.mp lo
      simpa only [Char.reduceToNat] using boundNat
    omega
  · have bound : 65 ≤ 58 := by
      have boundNat : ('A'.toNat) ≤ (':'.toNat) := charLE.mp lo
      simpa only [Char.reduceToNat] using boundNat
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at inList
    rcases inList with eq | eq | eq | eq | eq | eq | eq
    all_goals simp only [Char.reduceEq] at eq
  · simp only [Char.reduceEq] at underscore

/-- A source identifier cannot begin with the generated private tag marker. -/
theorem identifierKeinColon (name : Identifier) : ∀ suffix, name.val ≠ ':' :: suffix := by
  obtain ⟨first, rest, spelling, starts, _⟩ := name.property
  intro suffix equal
  have joined : first :: rest = ':' :: suffix := spelling.symm.trans equal
  have headEq : first = ':' := (List.cons.inj joined).1
  exact colon_not_nameStart (headEq ▸ starts)

private theorem tupleTypesSourceTy {types : List (Ty .value)}
    (clean : ∀ ty ∈ types, SourceTy ty) : SourceTy (tupleType types) := by
  induction types with
  | nil =>
      simp only [tupleType, SourceTy]
  | cons head tail ih =>
      simp only [tupleType, SourceTy]
      exact ⟨clean head (List.mem_cons_self : head ∈ head :: tail),
        ih (by intro ty member; exact clean ty (List.mem_cons_of_mem head member))⟩

private theorem tupleListSourceTy {types : List (Ty .value)}
    (source : SourceTy (tupleType types)) : ∀ ty ∈ types, SourceTy ty := by
  induction types with
  | nil => intro ty member; cases member
  | cons head tail ih =>
      simp only [tupleType, SourceTy] at source
      intro ty member
      simp only [List.mem_cons] at member
      rcases member with equal | member
      · subst ty
        exact source.1
      · exact ih source.2 ty member

private theorem arrayJoinSourceTy {a b element : Ty .value}
    (sourceA : SourceTy a) (sourceB : SourceTy b)
    (joined : arrayJoin a b = some element) : SourceTy element := by
  by_cases equal : a = b
  · subst b
    cases a with
    | int lo hi =>
        simp only [arrayJoin] at joined
        cases joined
        simp only [SourceTy]
    | _ =>
        simp only [arrayJoin, if_pos rfl] at joined
        cases joined
        exact sourceA
  · cases a <;> cases b
    · simp only [arrayJoin] at joined
      cases joined
      simp only [SourceTy]
    all_goals
      first
      | exact False.elim (equal rfl)
      | simp only [arrayJoin, equal, reduceCtorEq, if_false] at joined

private theorem arrayElementSourceTy {types : List (Ty .value)}
    (clean : ∀ ty ∈ types, SourceTy ty) {element : Ty .value}
    (principal : arrayElement types = some element) : SourceTy element := by
  induction types generalizing element with
  | nil =>
      simp only [arrayElement] at principal
      cases principal
      simp only [SourceTy]
  | cons first tail ih =>
      cases tail with
      | nil =>
          simp only [arrayElement] at principal
          cases principal
          exact clean first (List.mem_cons_self : first ∈ [first])
      | cons next more =>
          simp only [arrayElement] at principal
          cases middle : arrayElement (next :: more) with
          | none =>
              simp only [middle, Option.bind_none] at principal
              cases principal
          | some mid =>
              simp only [middle, Option.bind_some] at principal
              have midSource : SourceTy mid := ih
                (by intro ty member; exact clean ty (List.mem_cons_of_mem first member)) middle
              cases joined : arrayJoin first mid with
              | none =>
                  simp only [joined] at principal
                  cases principal
              | some result =>
                  simp only [joined] at principal
                  cases principal
                  exact arrayJoinSourceTy
                    (clean first (List.mem_cons_self : first ∈ first :: next :: more)) midSource joined

mutual

theorem writtenTypeSourceTy (tree : WrittenType) : SourceTy tree.type := by
  cases tree with
  | bool => simp only [WrittenType.type, SourceTy]
  | integer signed width interval => simp only [WrittenType.type, SourceTy]
  | array element count =>
      simpa only [WrittenType.type, SourceTy] using writtenTypeSourceTy element
  | tuple first second rest =>
      simp only [WrittenType.type]
      apply tupleTypesSourceTy
      intro ty member
      simp only [List.mem_cons] at member
      rcases member with equal | equal | member
      · subst ty; exact writtenTypeSourceTy first
      · subst ty; exact writtenTypeSourceTy second
      · exact writtenTypesSourceTyList rest ty member
  | text capacity => simp only [WrittenType.type, SourceTy]
  | index carrier count => simp only [WrittenType.type, indexType, SourceTy]
  | indexOption carrier count =>
      simp only [WrittenType.type, indexOptionType, SourceTy]
      constructor
      · intro suffix same
        cases same
      · simp only [variantLayout, indexType, SourceTy, Option.getD_some, Option.getD_none]
        exact ⟨trivial, trivial, trivial⟩
  | address space => simp only [WrittenType.type, SourceTy]
  | ownedRegion => simp only [WrittenType.type, SourceTy]
  | ptr space recht referent =>
      simpa only [WrittenType.type, SourceTy] using writtenTypeSourceTy referent
  | classified secret base =>
      simpa only [WrittenType.type] using writtenTypeSourceTy base
  | wrap inner => simpa only [WrittenType.type] using writtenTypeSourceTy inner
  | embed base field hi lo scale => simpa only [WrittenType.type] using writtenTypeSourceTy field
  | raw spelling denotation => simpa only [WrittenType.type] using writtenTypeSourceTy denotation
  | entryVoid params => simp only [WrittenType.type, SourceTy]
  | entryResult params result => simpa only [WrittenType.type] using writtenTypeSourceTy result
  | dyn spec effects closed => simpa only [WrittenType.type] using writtenTypeSourceTy closed

private theorem writtenTypesSourceTyList (tree : WrittenTypes) :
    ∀ ty ∈ tree.types, SourceTy ty := by
  cases tree with
  | empty => intro ty member; cases member
  | next head tail =>
      intro ty member
      simp only [WrittenTypes.types, List.mem_cons] at member
      rcases member with equal | member
      · subst ty; exact writtenTypeSourceTy head
      · exact writtenTypesSourceTyList tail ty member
termination_by structural tree
end

private theorem localSourceTy : ∀ {scope : Scope} {type : Ty .value},
    ScopeSourceTy scope → Local scope type → SourceTy type
  | _, _, clean, .here => clean _ (List.mem_cons_self)
  | _, _, clean, .there ref =>
      localSourceTy (by intro b member; exact clean b (List.mem_cons_of_mem _ member)) ref

mutual

theorem exprSourceTy {scope : Scope} (clean : ScopeSourceTy scope) {type : Ty .value}
    (tree : Expr scope type) : SourceTy type :=
  match tree with
  | .lit value => by simp only [SourceTy]
  | .binary op left right => by simp only [Arith.result, SourceTy]
  | .trueLit => by simp only [SourceTy]
  | .falseLit => by simp only [SourceTy]
  | Expr.variable ref _ _ => localSourceTy clean ref
  | .negativeLit magnitude => by simp only [SourceTy]
  | .neg operand => by simp only [SourceTy]
  | .not operand => by simp only [SourceTy]
  | .div left right nonzero => by simp only [quotientType, SourceTy]
  | .compare op left right => by simp only [SourceTy]
  | .logic op left right => by simp only [SourceTy]
  | .arrayValue (element := element) items principal _ =>
      by simpa only [SourceTy] using
        arrayElementSourceTy (exprItemsSourceTy clean items) (element := element) principal
  | .arrayIndex (element := element) (count := count) base _ _ _ =>
      by
        have source : SourceTy (Ty.array element count) :=
          exprSourceTy (type := Ty.array element count) clean base
        simpa only [SourceTy] using source
  | .tupleValue first second rest =>
      tupleTypesSourceTy (by
        intro ty member
        simp only [List.mem_cons] at member
        rcases member with equal | equal | member
        · subst ty; exact exprSourceTy (type := _) clean first
        · subst ty; exact exprSourceTy (type := _) clean second
        · exact exprItemsSourceTy clean rest ty member)
  | .tupleField base index =>
      tupleListSourceTy (exprSourceTy (type := _) clean base) _ (List.getElem_mem index.isLt)
  | .recordValue ref _ _ _ =>
      by simpa only [recordValueType, recordSchemaType, SourceTy] using localSourceTy clean ref.schema
  | .recordField base _ index _ =>
      tupleListSourceTy (by
        have source := exprSourceTy (type := _) clean base
        simpa only [recordValueType, SourceTy] using source) _ (List.getElem_mem index.isLt)
  | .variantValue ref _ _ _ _ _ _ =>
      by simpa only [variantValueType, variantSchemaType, SourceTy] using localSourceTy clean ref.schema
  | .textLiteral decoded => by simp only [SourceTy]
  | .textConcat left right => by simp only [SourceTy]
  | .textIndex base offset => by simp only [SourceTy]
  | .substring base first last => by simp only [SourceTy]
  | .textLength base => by simp only [SourceTy]
  | .optionIsSome ref visible ordinary => by simp only [SourceTy]

theorem exprItemsSourceTy {scope : Scope} {types : List (Ty .value)} (clean : ScopeSourceTy scope)
    (tree : ExprItems scope types) : ∀ ty ∈ types, SourceTy ty :=
  match tree with
  | .empty => by intro ty member; cases member
  | .next head tail =>
      by
        intro ty member
        simp only [List.mem_cons] at member
        rcases member with equal | member
        · subst ty; exact exprSourceTy (type := _) clean head
        · exact exprItemsSourceTy clean tail ty member
termination_by structural tree
end

end Gabbro.Core.Beobachtung
