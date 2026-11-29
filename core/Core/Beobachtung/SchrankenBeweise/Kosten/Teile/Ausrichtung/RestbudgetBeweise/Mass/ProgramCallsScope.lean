/-
  File:      core/Core/Beobachtung/SchrankenBeweise/Kosten/Teile/Ausrichtung/RestbudgetBeweise/Mass/ProgramCallsScope.lean
  Subject:   Source-shaped binding types propagate through the lexical scopes built by
             statements, blocks and declarations, so every source call site has a clean
             scope. No definition, model or pinned statement changes.
-/
module

public import Core.Beobachtung.SchrankenBeweise.Kosten.Teile.Ausrichtung.RestbudgetBeweise.Mass.CallArgumentsNoColon

@[expose] public section

namespace Gabbro.Core.Beobachtung

open Katalog Maschine Annahme
open Gabbro.Core.Ast Gabbro.Core.Ast.Semantik

theorem consSourceScope {binding : Binding} {scope : Scope}
    (source : SourceTy binding.type) (clean : ScopeSourceTy scope) :
    ScopeSourceTy (binding :: scope) := by
  intro b member
  simp only [List.mem_cons] at member
  rcases member with equal | member
  · subst b
    exact source
  · exact clean b member

theorem sourceTyTuple {types : List (Ty .value)}
    (clean : ∀ ty ∈ types, SourceTy ty) : SourceTy (tupleType types) := by
  induction types with
  | nil => simp only [tupleType, SourceTy]
  | cons head tail ih =>
      simp only [tupleType, SourceTy]
      exact ⟨clean head (List.mem_cons_self : head ∈ head :: tail),
        ih (by intro ty member; exact clean ty (List.mem_cons_of_mem head member))⟩

theorem sourceTyListTuple {types : List (Ty .value)}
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

theorem sourceTyRecordTypes (fields : List RecordMember) :
    ∀ ty ∈ recordTypes fields, SourceTy ty := by
  induction fields with
  | nil => intro ty member; cases member
  | cons field rest ih =>
      intro ty member
      simp only [recordTypes, List.map_cons, List.mem_cons] at member
      rcases member with equal | member
      · subst ty
        exact writtenTypeSourceTy field.written
      · exact ih ty member

theorem sourceTyVariantPayloads (cases : List VariantMember) :
    OptionPayloadsSourceTy (variantPayloads cases) := by
  induction cases with
  | nil => simp only [variantPayloads, List.map_nil, OptionPayloadsSourceTy]
  | cons c rest ih =>
      cases payload : c.payload with
      | none =>
          simp only [variantPayloads, List.map_cons, payload, Option.map_none, OptionPayloadsSourceTy]
          exact ih
      | some written =>
          simp only [variantPayloads, List.map_cons, payload, Option.map_some, OptionPayloadsSourceTy]
          exact ⟨writtenTypeSourceTy written, ih⟩

theorem functionSourceScope {outer} (clean : ScopeSourceTy outer)
    (parameters : List (Parameter outer)) : ScopeSourceTy (functionScope outer parameters) := by
  induction parameters generalizing outer with
  | nil =>
      simp only [functionScope, List.map_nil, List.reverse_nil, List.nil_append]
      exact clean
  | cons p ps ih =>
      have pSource : SourceTy (Parameter.binding p).type := by
        simpa only [Parameter.binding, WrittenType.binding] using writtenTypeSourceTy p.written
      have headClean : ScopeSourceTy (Parameter.binding p :: outer) := consSourceScope pSource clean
      have tailClean := ih headClean
      simpa only [functionScope, List.map_cons, List.reverse_cons, List.append_assoc] using tailClean

theorem declSourceScope {before after} (clean : ScopeSourceTy before) (tree : Decl before after) :
    ScopeSourceTy after := by
  cases tree with
  | constant name ordinary written valid value static fits =>
      have src : SourceTy (WrittenType.binding written name false true).type := by
        simpa only [WrittenType.binding] using writtenTypeSourceTy written
      exact consSourceScope src clean
  | function name ordinary parameters result valid decreases body distinct returns effects =>
      simpa only using clean
  | record exported name fields valid distinct =>
      apply consSourceScope
      · simpa only [recordBinding, recordSchemaType, SourceTy] using
          sourceTyTuple (sourceTyRecordTypes fields)
      · exact clean
  | tagged exported name first tail valid distinct =>
      apply consSourceScope
      · simp only [variantBinding, variantSchemaType, SourceTy]
        exact ⟨identifierKeinColon name,
          variantLayoutSourceTy (sourceTyVariantPayloads (first :: tail))⟩
      · exact clean
  | table item =>
      apply consSourceScope
      · simp only [TableDeclaration.binding, carrierBinding, SourceTy]
        exact sourceTyTuple (sourceTyRecordTypes item.fields)
      · exact clean
  | effectGroup item =>
      apply consSourceScope
      · simp only [EffectGroupDeclaration.binding, effectGroupBinding, SourceTy]
      · exact clean
  | environment name abi row secret => simpa only using clean
  | asyncFunction args => simpa only using clean

theorem zipBindingsSource (names : List (Option Identifier)) (types : List (Ty .value))
    (source : ∀ ty ∈ types, SourceTy ty) :
    ∀ b ∈ (names.zip types).filterMap
        (fun (name, ty) => name.map fun id => (⟨id, ty, false, false, false⟩ : Binding)),
      SourceTy b.type := by
  induction names with
  | nil => intro b mem; cases mem
  | cons name names ih =>
      cases types with
      | nil => intro b mem; cases mem
      | cons ty rest =>
          cases name with
          | none =>
              intro b mem
              simp only [List.zip_cons_cons, Option.map_none, List.filterMap_cons] at mem
              exact ih (by intro t mt; exact source t (List.mem_cons_of_mem ty mt)) b mem
          | some id =>
              intro b mem
              simp only [List.zip_cons_cons, Option.map_some, List.filterMap_cons] at mem
              rcases mem with equal | mem
              · cases equal
                exact source ty (List.mem_cons_self : ty ∈ ty :: rest)
              · exact ih (by intro t mt; exact source t (List.mem_cons_of_mem ty mt)) b mem

theorem tupleBindingsSource {pattern : TuplePattern} {types : List (Ty .value)}
    (source : ∀ ty ∈ types, SourceTy ty) :
    ∀ b ∈ pattern.bindings types, SourceTy b.type := by
  intro b mem
  simpa only [TuplePattern.bindings, List.mem_reverse] using
    (zipBindingsSource pattern.names types source b mem)

theorem stmtSourceScope {result before after} (clean : ScopeSourceTy before)
    (tree : Stmt result before after) : ScopeSourceTy after := by
  cases tree with
  | letValue name ordinary value =>
      exact consSourceScope (by simpa only using exprSourceTy clean value) clean
  | assignVar ref visible writable value fits => exact clean
  | ret declared value fits => exact clean
  | ite condition yes no => exact clean
  | retVoid declared => exact clean
  | letMutable name ordinary written valid value fits =>
      have src : SourceTy (WrittenType.binding written name true false).type := by
        simpa only [WrittenType.binding] using writtenTypeSourceTy written
      exact consSourceScope src clean
  | directCall call => exact clean
  | bindDirect name ordinary written valid call =>
      have src : SourceTy (WrittenType.binding written name false false).type := by
        simpa only [WrittenType.binding] using writtenTypeSourceTy written
      exact consSourceScope src clean
  | whileBounded condition bound static nonnegative overflow body => exact clean
  | forRange name ordinary lo hi static overflow body => exact clean
  | tupleBind pattern annotation checked value =>
      have src : ∀ ty ∈ first :: second :: types, SourceTy ty := by
        have h := exprSourceTy clean value
        simpa only [tupleType, SourceTy] using sourceTyListTuple h
      exact ScopeSourceTy.append (tupleBindingsSource src) clean
  | assignField ref visible writable field index written value fits => exact clean
  | letMutableValue name ordinary value =>
      exact consSourceScope (by simpa only using exprSourceTy clean value) clean
  | variantMatch value arms => exact clean
  | letOption mutable name ordinary carrier resolved value =>
      apply consSourceScope
      · simp only [WrittenType.binding, indexOptionType, SourceTy]
        constructor
        · intro suffix same
          cases same
        · simp only [variantLayout, indexType, SourceTy, Option.getD_some, Option.getD_none]
          exact ⟨trivial, trivial, trivial⟩
      · exact clean
  | retOption declared value => exact clean
  | letRegion name ordinary region visible receiverOrdinary initializer =>
      apply consSourceScope
      · cases initializer with
        | address => simp only [RegionInitializer.type, SourceTy]
        | view written valid =>
            simpa only [RegionInitializer.type, SourceTy] using writtenTypeSourceTy written
      · exact clean
  | forever label body => exact clean
  | access form =>
      cases form with
      | load name ordinary written valid region visible receiverOrdinary index mode =>
          have src : SourceTy (WrittenType.binding written name false false).type := by
            simpa only [WrittenType.binding] using writtenTypeSourceTy written
          exact consSourceScope src clean
      | store region visible receiverOrdinary index value mode => exact clean
      | swap name ordinary written valid region visible receiverOrdinary index value mode =>
          have src : SourceTy (WrittenType.binding written name false false).type := by
            simpa only [WrittenType.binding] using writtenTypeSourceTy written
          exact consSourceScope src clean
      | vergleicheTausche name ordinary written valid region visible receiverOrdinary
          index expected neu mode =>
          have src : SourceTy (WrittenType.binding written name false false).type := by
            simpa only [WrittenType.binding] using writtenTypeSourceTy written
          exact consSourceScope src clean
      | holeUndAddiere name ordinary written valid region visible receiverOrdinary
          index betrag mode =>
          have src : SourceTy (WrittenType.binding written name false false).type := by
            simpa only [WrittenType.binding] using writtenTypeSourceTy written
          exact consSourceScope src clean
      | erwarte name ordinary written valid region visible receiverOrdinary index marker mode =>
          have src : SourceTy (WrittenType.binding written name false false).type := by
            simpa only [WrittenType.binding] using writtenTypeSourceTy written
          exact consSourceScope src clean
      | veroeffentliche region visible receiverOrdinary index value mode => exact clean
  | emit channel value visible => exact clean
  | release channel value visible projection domain => exact clean
  | narrowElse source visible publicSource lower upper ordered failure =>
      exact consSourceScope (by simp only [narrowBinding, SourceTy]) clean

theorem blockSourceScope {result before after} (clean : ScopeSourceTy before)
    (tree : Block result before after) : ScopeSourceTy after := by
  induction tree with
  | done => exact clean
  | step first rest ih => exact ih (stmtSourceScope clean first)

end Gabbro.Core.Beobachtung
