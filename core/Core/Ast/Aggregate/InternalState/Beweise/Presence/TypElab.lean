/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Presence/TypElab.lean
  Subject:   Elaboration-side premises of the running type-location invariant:
             the declaration-order typing of the installed global store. This file
             only adds new proof material; no definition, model or pinned statement
             is changed here.
-/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Layout.GlobaleLage
public import Core.Ast.Aggregate.InternalState.Beweise.Presence.TypRuf
import Init.Omega

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

/-- The type of the global binding a declaration contributes to the scope, as a
    list so that a non-global declaration contributes none. One entry per global
    declaration, in the order in which the elaborated command prepends to `globale`. -/
def typGlobaleDeklTyp : ∀ {before after : Scope}, Decl before after → List (Ty .value)
  | _, _, .constant _ _ written _ _ _ _ => [written.type]
  | _, _, .record _ name fields _ _ => [(recordBinding name fields).type]
  | _, _, .tagged _ name first tail _ _ => [(variantBinding name (first :: tail)).type]
  | _, _, .table item => [item.binding.type]
  | _, _, .effectGroup item => [item.binding.type]
  | _, _, _ => []

/-- The global binding types contributed by a whole unit-body prefix, in the
    order in which the emitted commands prepend to `globale`. A later declaration
    is prepended after an earlier one, so the later binding type comes last in this
    list, matching the front-to-back order of the final scope's new bindings. -/
def typGlobaleBodyTyp : ∀ {before after : Scope}, UnitBody before after → List (Ty .value)
  | _, _, .done => []
  | _, _, .step first rest => typGlobaleBodyTyp rest ++ typGlobaleDeklTyp first

/-- Every unit-body prefix extends its scope by a list of newly prepended bindings. -/
theorem typUnitBody_added : ∀ {before after : Scope} (body : UnitBody before after),
    ∃ added : Scope, after = added ++ before ∧ added.length = zaehleGlobaleDekl body := by
  intro before after body
  induction body with
  | done =>
      exact ⟨[], by simp only [zaehleGlobaleDekl, List.nil_append, Nat.zero_add]⟩
  | step first rest ih =>
      rcases ih with ⟨added, hafter, hlen⟩
      cases first with
      | constant name ordinary written valid value staticValue fits =>
          refine ⟨added ++ [written.binding name false true], ?_, ?_⟩
          · rw [hafter]
            simp only [List.append_assoc, List.cons_append, List.singleton_append, List.append_cons]
          · simp only [zaehleGlobaleDekl, globaleDeklZahl, List.length_cons, Nat.zero_add,
              Nat.add_assoc, hlen]
      | record exported name fields valid distinct =>
          refine ⟨added ++ [recordBinding name fields], ?_, ?_⟩
          · rw [hafter]
            simp only [List.append_assoc, List.cons_append, List.singleton_append, List.append_cons]
          · simp only [zaehleGlobaleDekl, globaleDeklZahl, List.length_cons, Nat.zero_add,
              Nat.add_assoc, hlen]
      | tagged exported name firstCase tail valid distinct =>
          refine ⟨added ++ [variantBinding name (firstCase :: tail)], ?_, ?_⟩
          · rw [hafter]
            simp only [List.append_assoc, List.cons_append, List.singleton_append, List.append_cons]
          · simp only [zaehleGlobaleDekl, globaleDeklZahl, List.length_cons, Nat.zero_add,
              Nat.add_assoc, hlen]
      | table item =>
          refine ⟨added ++ [item.binding], ?_, ?_⟩
          · rw [hafter]
            simp only [List.append_assoc, List.cons_append, List.singleton_append, List.append_cons]
          · simp only [zaehleGlobaleDekl, globaleDeklZahl, List.length_cons, Nat.zero_add,
              Nat.add_assoc, hlen]
      | effectGroup item =>
          refine ⟨added ++ [item.binding], ?_, ?_⟩
          · rw [hafter]
            simp only [List.append_assoc, List.cons_append, List.singleton_append, List.append_cons]
          · simp only [zaehleGlobaleDekl, globaleDeklZahl, List.length_cons, Nat.zero_add,
              Nat.add_assoc, hlen]
      | function name ordinary parameters result valid decreases body distinct returns effects =>
          exact ⟨added, hafter, by
            simp only [zaehleGlobaleDekl, globaleDeklZahl, Nat.zero_add, hlen]⟩
      | environment name abi row secret =>
          exact ⟨added, hafter, by
            simp only [zaehleGlobaleDekl, globaleDeklZahl, Nat.zero_add, hlen]⟩
      | asyncFunction args =>
          exact ⟨added, hafter, by
            simp only [zaehleGlobaleDekl, globaleDeklZahl, Nat.zero_add, hlen]⟩

/-- The global binding types emitted by a unit prefix are exactly the types of the
    bindings that the prefix prepends to the declaration scope. -/
theorem typGlobaleBodyTyp_ist : ∀ {before after : Scope} (body : UnitBody before after)
    (added : Scope), after = added ++ before →
    typGlobaleBodyTyp body = added.map Binding.type := by
  intro before after body
  induction body with
  | done =>
      intro added h
      have hlen : added.length = 0 := by
        have eq := congrArg List.length h
        simp only [List.length_append, List.length_nil, Nat.add_zero] at eq
        omega
      have nilAdded : added = [] := List.eq_nil_of_length_eq_zero hlen
      subst added
      simp only [typGlobaleBodyTyp, List.map_nil]
  | step first rest ih =>
      intro added h
      rcases typUnitBody_added rest with ⟨addedRest, hafter, _⟩
      have eqAdd : addedRest = added := by
        apply List.append_cancel_right (b := before)
        rw [hafter, h]
      subst addedRest
      rw [← hafter]
      simp only [typGlobaleBodyTyp]
      rw [ih added hafter]
      cases first with
      | constant name ordinary written valid value staticValue fits =>
          simp only [typGlobaleDeklTyp, WrittenType.binding]
      | record exported name fields valid distinct =>
          simp only [typGlobaleDeklTyp]
      | tagged exported name firstCase tail valid distinct =>
          simp only [typGlobaleDeklTyp]
      | table item =>
          simp only [typGlobaleDeklTyp]
      | effectGroup item =>
          simp only [typGlobaleDeklTyp]
      | function name ordinary parameters result valid decreases body distinct returns effects =>
          simp only [typGlobaleDeklTyp, List.append_nil]
      | environment name abi row secret =>
          simp only [typGlobaleDeklTyp, List.append_nil]
      | asyncFunction args =>
          simp only [typGlobaleDeklTyp, List.append_nil]

/-- Duty (part 2, static): the list of global binding types contributed by a unit
    prefix equals the types of the bindings that prefix prepends to the scope. -/
def typGlobaleEintragAussage : Prop :=
  ∀ {before after : Scope} (body : UnitBody before after),
    typGlobaleBodyTyp body =
      (after.take (after.length - before.length)).map Binding.type

theorem typGlobaleEintrag : typGlobaleEintragAussage := by
  intro before after body
  rcases typUnitBody_added body with ⟨added, hafter, hlen⟩
  rw [typGlobaleBodyTyp_ist body added hafter]
  rw [hafter]
  have takeLen : (added ++ before).take ((added ++ before).length - before.length) = added := by
    rw [List.length_append]
    rw [show added.length + before.length - before.length = added.length by omega]
    exact List.take_left _ _
  rw [takeLen]

end Gabbro.Core.Ast.InternalState
