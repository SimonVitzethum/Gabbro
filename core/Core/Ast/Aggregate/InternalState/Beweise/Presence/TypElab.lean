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
public import Core.Ast.Semantik.Runtime.ValueCoercion
public import Core.Ast.Aggregate.InternalState.SourceFacts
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
    ∃ added : Scope, after = added ++ before := by
  intro before after body
  induction body with
  | done =>
      exact ⟨[], by simp only [List.nil_append]⟩
  | step first rest ih =>
      rcases ih with ⟨added, hafter⟩
      cases first with
      | constant name ordinary written valid value staticValue fits =>
          refine ⟨added ++ [written.binding name false true], ?_⟩
          rw [hafter]
          rw [List.append_assoc, List.singleton_append]
      | record exported name fields valid distinct =>
          refine ⟨added ++ [recordBinding name fields], ?_⟩
          rw [hafter]
          rw [List.append_assoc, List.singleton_append]
      | tagged exported name firstCase tail valid distinct =>
          refine ⟨added ++ [variantBinding name (firstCase :: tail)], ?_⟩
          rw [hafter]
          rw [List.append_assoc, List.singleton_append]
      | table item =>
          refine ⟨added ++ [item.binding], ?_⟩
          rw [hafter]
          rw [List.append_assoc, List.singleton_append]
      | effectGroup item =>
          refine ⟨added ++ [item.binding], ?_⟩
          rw [hafter]
          rw [List.append_assoc, List.singleton_append]
      | function name ordinary parameters result valid decreases body distinct returns effects _ =>
          exact ⟨added, hafter⟩
      | environment name abi row secret =>
          exact ⟨added, hafter⟩
      | asyncFunction args =>
          exact ⟨added, hafter⟩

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
      rcases typUnitBody_added rest with ⟨addedRest, hafter⟩
      cases first with
      | constant name ordinary written valid value staticValue fits =>
          have eqAdd : added = addedRest ++ [written.binding name false true] := by
            apply List.append_cancel_right
            rw [← h, hafter]
            rw [List.append_assoc, List.singleton_append]
          subst added
          simp only [typGlobaleBodyTyp]
          rw [ih addedRest hafter]
          simp only [typGlobaleDeklTyp, List.map_append, List.map_cons, List.map_nil,
            WrittenType.binding, List.append_nil]
      | record exported name fields valid distinct =>
          have eqAdd : added = addedRest ++ [recordBinding name fields] := by
            apply List.append_cancel_right
            rw [← h, hafter]
            rw [List.append_assoc, List.singleton_append]
          subst added
          simp only [typGlobaleBodyTyp]
          rw [ih addedRest hafter]
          simp only [typGlobaleDeklTyp, List.map_append, List.map_cons, List.map_nil, List.append_nil]
      | tagged exported name firstCase tail valid distinct =>
          have eqAdd : added = addedRest ++ [variantBinding name (firstCase :: tail)] := by
            apply List.append_cancel_right
            rw [← h, hafter]
            rw [List.append_assoc, List.singleton_append]
          subst added
          simp only [typGlobaleBodyTyp]
          rw [ih addedRest hafter]
          simp only [typGlobaleDeklTyp, List.map_append, List.map_cons, List.map_nil, List.append_nil]
      | table item =>
          have eqAdd : added = addedRest ++ [item.binding] := by
            apply List.append_cancel_right
            rw [← h, hafter]
            rw [List.append_assoc, List.singleton_append]
          subst added
          simp only [typGlobaleBodyTyp]
          rw [ih addedRest hafter]
          simp only [typGlobaleDeklTyp, List.map_append, List.map_cons, List.map_nil, List.append_nil]
      | effectGroup item =>
          have eqAdd : added = addedRest ++ [item.binding] := by
            apply List.append_cancel_right
            rw [← h, hafter]
            rw [List.append_assoc, List.singleton_append]
          subst added
          simp only [typGlobaleBodyTyp]
          rw [ih addedRest hafter]
          simp only [typGlobaleDeklTyp, List.map_append, List.map_cons, List.map_nil, List.append_nil]
      | function name ordinary parameters result valid decreases body distinct returns effects _ =>
          have eqAdd : added = addedRest := by
            apply List.append_cancel_right
            rw [← h, hafter]
          subst added
          simp only [typGlobaleBodyTyp]
          rw [ih addedRest hafter]
          simp only [typGlobaleDeklTyp, List.append_nil]
      | environment name abi row secret =>
          have eqAdd : added = addedRest := by
            apply List.append_cancel_right
            rw [← h, hafter]
          subst added
          simp only [typGlobaleBodyTyp]
          rw [ih addedRest hafter]
          simp only [typGlobaleDeklTyp, List.append_nil]
      | asyncFunction args =>
          have eqAdd : added = addedRest := by
            apply List.append_cancel_right
            rw [← h, hafter]
          subst added
          simp only [typGlobaleBodyTyp]
          rw [ih addedRest hafter]
          simp only [typGlobaleDeklTyp, List.append_nil]

/-- Duty (part 2, static): the list of global binding types contributed by a unit
    prefix equals the types of the bindings that prefix prepends to the scope. -/
def typGlobaleEintragAussage : Prop :=
  ∀ {before after : Scope} (body : UnitBody before after),
    typGlobaleBodyTyp body =
      (after.take (after.length - before.length)).map Binding.type

theorem typGlobaleEintrag : typGlobaleEintragAussage := by
  intro before after body
  rcases typUnitBody_added body with ⟨added, hafter⟩
  rw [typGlobaleBodyTyp_ist body added hafter]
  rw [hafter]
  have takeLen : (added ++ before).take ((added ++ before).length - before.length) = added := by
    rw [List.length_append]
    rw [show added.length + before.length - before.length = added.length by omega]
    exact List.take_left
  rw [takeLen]

/-- The type of the global entry that a schema declaration command installs, and
    none for every other command (constant declarations are covered by
    `typ_bindeWert_globale` because their value comes from a temporary). -/
def typBefehlGlobaleTyp : Befehl → Option (Ty .value)
  | .definiereRecord name labels types => some (recordSchemaType name labels types)
  | .definiereVariante name labels cases => some (variantSchemaType name labels cases)
  | .definiereTraeger count labels layout exported => some (.carrierSchema count labels layout exported)
  | .definiereEffektgruppe effects => some (.effectGroupSchema effects)
  | _ => none

/-- A value that already has the requested type survives `wertIn` unchanged. -/
theorem typ_wertIn_self (ty : Ty .value) (w : Wert ty) :
    wertIn ty (⟨ty, w⟩ : Dynamisch) = some ⟨ty, w⟩ := by
  simp only [wertIn, wertAls_selbst, Option.map_some]

/-- A constant declaration's global command installs a value of the declared type
    when its source temporary carries such a value. -/
theorem typ_bindeWert_globale (frame : Rahmen) (src : Nat) (ty : Ty .value) (w : Wert ty)
    (live : Nat → Bool) (htemp : frame.temp src = some ⟨ty, w⟩) :
    ((Befehl.bindeWert src ty true).auswerten frame live).globale =
      some ⟨ty, w⟩ :: frame.globale := by
  simp only [Befehl.auswerten, htemp, Option.bind_some, typ_wertIn_self, if_true]

/-- A schema declaration's command installs a value of exactly the schema type
    that the corresponding scope binding carries. -/
theorem typ_schema_globale (b : Befehl) (ty : Ty .value)
    (h : typBefehlGlobaleTyp b = some ty) (frame : Rahmen) (live : Nat → Bool) :
    ∃ w : Wert ty, (b.auswerten frame live).globale.head? = some (some ⟨ty, w⟩) := by
  cases b with
  | bindeWert src written global =>
      simp only [typBefehlGlobaleTyp, reduceCtorEq] at h
  | definiereRecord name labels types =>
      simp only [typBefehlGlobaleTyp, Option.some.injEq] at h
      subst ty
      exact ⟨PUnit.unit, by simp only [Befehl.auswerten, Rahmen.installSchema, List.head?_cons]⟩
  | definiereVariante name labels cases =>
      simp only [typBefehlGlobaleTyp, Option.some.injEq] at h
      subst ty
      exact ⟨PUnit.unit, by simp only [Befehl.auswerten, Rahmen.installSchema, List.head?_cons]⟩
  | definiereTraeger count labels layout exported =>
      simp only [typBefehlGlobaleTyp, Option.some.injEq] at h
      subst ty
      exact ⟨PUnit.unit, by simp only [Befehl.auswerten, Rahmen.installSchema, List.head?_cons]⟩
  | definiereEffektgruppe effects =>
      simp only [typBefehlGlobaleTyp, Option.some.injEq] at h
      subst ty
      exact ⟨PUnit.unit, by simp only [Befehl.auswerten, Rahmen.installSchema, List.head?_cons]⟩
  | _ => simp only [typBefehlGlobaleTyp, reduceCtorEq] at h

/-- At any position of a checked fragment that requires numeric facts, the row is
    present and all its facts pass their own numeric check. This is the code-index
    form of `rowAtCheckedHead`, independent of a runtime head. -/
theorem typRowAtCheckedCode {p : Fragment} {facts : Nat → Option (List NumericFact)}
    (checked : checkNumericFragment p facts = true) {i : Nat} {b : Befehl}
    (mem : p.code[i]? = some b) (required : requiresNumericFacts b = true) :
    ∃ row, facts i = some row ∧ row.all NumericFact.check = true := by
  have located : (b, i) ∈ p.code.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.mpr mem
  unfold checkNumericFragment checkNumericCode at checked
  have accepted := List.all_eq_true.mp checked (b, i) located
  change (if requiresNumericFacts b then
      (facts i).any (fun row => !row.isEmpty && row.all NumericFact.check)
    else true) = true at accepted
  simp only [required, if_true] at accepted
  cases hfacts : facts i with
  | none =>
      simp only [hfacts, Option.any_none, Bool.false_eq_true] at accepted
  | some row =>
      rw [hfacts] at accepted
      change (!row.isEmpty && row.all NumericFact.check) = true at accepted
      rw [Bool.and_eq_true_eq_eq_true_and_eq_true] at accepted
      exact ⟨row, rfl, accepted.2⟩

/-- Part (3), numeric-head form: a source unit whose numeric facts check emits a
    present, fully checked `.index`/`.span` row at every guarded instruction
    position. By `guardedNumericFactAgreement` this row's Boolean check is exactly
    the checker guard for the static operand intervals. -/
def typQuellNumerikKopfAussage : Prop :=
  ∀ (tree : Ast.Unit), checkSourceNumericFacts tree = true →
    ∀ (i : Nat) (b : Befehl), (fragment .unit tree).code[i]? = some b →
      requiresNumericFacts b = true →
      ∃ row, sourceNumericFacts tree i = some row ∧ row.all NumericFact.check = true

theorem typQuellNumerikKopf : typQuellNumerikKopfAussage := by
  intro tree checked i b mem required
  have rows : checkNumericFragment (fragment .unit tree) (sourceNumericFacts tree) = true :=
    (Bool.and_eq_true_iff.mp checked).2
  exact typRowAtCheckedCode rows mem required

end Gabbro.Core.Ast.InternalState
