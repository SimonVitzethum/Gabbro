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

theorem SourceTy.keinColon : ∀ {ty : Ty .value}, SourceTy ty → KeinColonTy ty
  | .variant _ _ _ _, ⟨nameClean, _⟩ => nameClean
  | .variantSchema _ _ _ _, ⟨nameClean, _⟩ => nameClean
  | .array element _, source => SourceTy.keinColon source
  | .product head tail, ⟨headSource, tailSource⟩ =>
      ⟨SourceTy.keinColon headSource, SourceTy.keinColon tailSource⟩
  | .record _ _ _, source => SourceTy.keinColon source
  | .recordSchema _ _ _, source => SourceTy.keinColon source
  | .sum _ _, ⟨leftSource, rightSource⟩ =>
      ⟨SourceTy.keinColon leftSource, SourceTy.keinColon rightSource⟩
  | .regionView _, source => SourceTy.keinColon source
  | .ptr _ _ _, source => SourceTy.keinColon source
  | .carrierSchema _ _ _ _, source => SourceTy.keinColon source
  | _ => trivial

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

private theorem colon_not_nameStart : ¬ isNameStart ':' := by decide

private theorem colon_not_namePart : ¬ isNamePart ':' := by decide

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
      change SourceTy head ∧ SourceTy (tupleType tail)
      exact ⟨clean head (List.mem_cons_self : head ∈ head :: tail),
        ih (by intro ty member; exact clean ty (List.mem_cons_of_mem head member))⟩

private theorem tupleListSourceTy {types : List (Ty .value)}
    (source : SourceTy (tupleType types)) : ∀ ty ∈ types, SourceTy ty := by
  induction types with
  | nil => intro ty member; cases member
  | cons head tail ih =>
      change SourceTy head ∧ SourceTy (tupleType tail) at source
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
  · cases a with
    | int lo hi =>
        cases b with
        | int low high =>
            simp only [arrayJoin] at joined
            cases joined
            simp only [SourceTy]
        | _ => simp only [arrayJoin, equal, reduceCtorEq, if_false] at joined
    | _ =>
        cases b with
        | int low high => simp only [arrayJoin, equal, reduceCtorEq, if_false] at joined
        | _ => simp only [arrayJoin, equal, reduceCtorEq, if_false] at joined

private theorem arrayElementSourceTy {types : List (Ty .value)}
    (clean : ∀ ty ∈ types, SourceTy ty) {element : Ty .value}
    (principal : arrayElement types = some element) : SourceTy element := by
  induction types with
  | nil =>
      simp only [arrayElement] at principal
      cases principal
      simp only [SourceTy]
  | cons head tail ih =>
      cases tail with
      | nil =>
          simp only [arrayElement] at principal
          cases principal
          exact clean head (List.mem_cons_self : head ∈ [head])
      | cons next more =>
          simp only [arrayElement] at principal
          cases middle : arrayElement (next :: more) with
          | none => simp only [middle, Option.bind_none] at principal
          | some mid =>
              simp only [middle, Option.bind_some] at principal
              have midSource : SourceTy mid := ih
                (by intro ty member; exact clean ty (List.mem_cons_of_mem head member)) middle
              cases joined : arrayJoin head mid with
              | none => simp only [joined] at principal
              | some result =>
                  simp only [joined] at principal
                  cases principal
                  exact arrayJoinSourceTy
                    (clean head (List.mem_cons_self : head ∈ head :: next :: more)) midSource joined

mutual

theorem writtenTypeSourceTy (tree : WrittenType) : SourceTy tree.type := by
  cases tree with
  | bool => simp only [WrittenType.type, SourceTy]
  | integer signed width interval => simp only [WrittenType.type, SourceTy]
  | array element count =>
      simp only [WrittenType.type]
      exact writtenTypeSourceTy element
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
      · simp only [variantLayout, indexType, SourceTy]
  | address space => simp only [WrittenType.type, SourceTy]
  | ownedRegion => simp only [WrittenType.type, SourceTy]
  | ptr space recht referent =>
      simp only [WrittenType.type]
      exact writtenTypeSourceTy referent
  | classified secret base =>
      simp only [WrittenType.type]
      exact writtenTypeSourceTy base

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

theorem exprSourceTy {scope : Scope} (clean : ScopeSourceTy scope) :
    ∀ {type : Ty .value}, Expr scope type → SourceTy type
  | .lit _ => by simp only [SourceTy]
  | .binary _ _ _ => by simp only [Arith.result, SourceTy]
  | .trueLit => by simp only [SourceTy]
  | .falseLit => by simp only [SourceTy]
  | .variable ref _ _ => localSourceTy clean ref
  | .negativeLit _ => by simp only [SourceTy]
  | .neg _ => by simp only [SourceTy]
  | .not _ => by simp only [SourceTy]
  | .div _ _ _ => by simp only [quotientType, SourceTy]
  | .compare _ _ _ => by simp only [SourceTy]
  | .logic _ _ _ => by simp only [SourceTy]
  | .arrayValue items principal _ =>
      arrayElementSourceTy (exprItemsSourceTy clean items) principal
  | .arrayIndex base _ _ _ => exprSourceTy clean base
  | .tupleValue first second rest =>
      tupleTypesSourceTy (by
        intro ty member
        simp only [List.mem_cons] at member
        rcases member with equal | equal | member
        · subst ty; exact exprSourceTy clean first
        · subst ty; exact exprSourceTy clean second
        · exact exprItemsSourceTy clean rest ty member)
  | .tupleField base index =>
      tupleListSourceTy (exprSourceTy clean base) _ (List.getElem_mem index.isLt)
  | .recordValue ref _ _ _ => localSourceTy clean ref.schema
  | .recordField base _ index _ =>
      tupleListSourceTy (exprSourceTy clean base) _ (List.getElem_mem index.isLt)
  | .variantValue ref _ _ _ _ _ _ => localSourceTy clean ref.schema
  | .textLiteral _ => by simp only [SourceTy]
  | .textConcat _ _ => by simp only [SourceTy]
  | .textIndex _ _ => by simp only [SourceTy]
  | .substring _ _ _ => by simp only [SourceTy]
  | .textLength _ => by simp only [SourceTy]
  | .optionIsSome _ _ _ => by simp only [SourceTy]

private theorem exprItemsSourceTy {scope types} (clean : ScopeSourceTy scope)
    (tree : ExprItems scope types) : ∀ ty ∈ types, SourceTy ty := by
  cases tree with
  | empty => intro ty member; cases member
  | next head tail =>
      intro ty member
      simp only [List.mem_cons] at member
      rcases member with equal | member
      · subst ty; exact exprSourceTy clean head
      · exact exprItemsSourceTy clean tail ty member

private theorem labeledItemsSourceTy {scope labels types} (clean : ScopeSourceTy scope)
    (tree : LabeledItems scope labels types) : ∀ ty ∈ types, SourceTy ty := by
  cases tree with
  | empty => intro ty member; cases member
  | next _ head tail =>
      intro ty member
      simp only [List.mem_cons] at member
      rcases member with equal | member
      · subst ty; exact exprSourceTy clean head
      · exact labeledItemsSourceTy clean tail ty member

private theorem casePayloadSourceTy {scope payload} (clean : ScopeSourceTy scope)
    (tree : CasePayload scope payload) :
    ∀ ty ∈ payload.toList, SourceTy ty := by
  cases tree with
  | nullary _ => intro ty member; cases member
  | value expression =>
      intro ty member
      simp only [List.mem_singleton] at member
      subst ty
      exact exprSourceTy clean expression
termination_by structural tree
end

end Gabbro.Core.Beobachtung
