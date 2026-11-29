/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Presence/TypLageStart.lean
  Subject:   Launch analysis for the running type-location invariant (brief step 0).
             The strong form `∃ env, frame.traegt env` fails at a source start as soon as
             a binding has no initial value; the strongest form that holds is that every
             local is either typed with its static type or empty with an initial-value-free
             type. No definition, model or pinned statement changes.
 -/
module

public import Core.Ast.Aggregate.InternalState.Beweise.Presence.ExpressionOperands

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

/-- A frame is type-located in a scope when each local is either present with exactly
    its static type, or still empty and of a type that has no initial value. This is the
    strongest per-local form that holds at a source start. -/
def TypLage (scope : Scope) (frame : Rahmen) : Prop :=
  ∀ {type} (ref : Local scope type),
    (∃ value : Wert type, frame.lokale[ref.index]? = some (some ⟨type, value⟩)) ∨
    (frame.lokale[ref.index]? = some none ∧ anfangswert type = none)

/-- The slot of a resolved local in the start frame carries the binding's initial value. -/
theorem start_lokale_at {scope : Scope} {type : Ty .value} (ref : Local scope type) :
    (Rahmen.start scope).lokale[ref.index]? = some (anfangswert type) := by
  induction scope with
  | nil => cases ref
  | cons binding outer ih =>
      cases ref with
      | here => rfl
      | there ref =>
          change (anfangswert binding.type :: List.map (fun b => anfangswert b.type) outer)[ref.index + 1]? =
            some (anfangswert type)
          rw [List.getElem?_cons_succ]
          exact ih ref

/-- A local is resolved in the start frame exactly by its initial value. -/
theorem start_traegt_iff (scope : Scope) (env : Umgebung scope) :
    (Rahmen.start scope).traegt env ↔
      ∀ {type} (ref : Local scope type), anfangswert type = some ⟨type, env ref⟩ := by
  constructor
  · intro carried type ref
    have first := start_lokale_at (scope := scope) ref
    have second := carried ref
    exact Option.some.inj (first.symm.trans second)
  · intro initial type ref
    rw [start_lokale_at (scope := scope) ref]
    exact congrArg some (initial ref)

theorem local_binding_type : ∀ {scope : Scope} {type : Ty .value} (ref : Local scope type),
    ref.binding.type = type
  | _, _, .here => rfl
  | _, _, .there ref => local_binding_type ref

/-- Every scope membership resolves to a typed local. -/
theorem local_of_mem {scope : Scope} {binding : Binding} (member : binding ∈ scope) :
    ∃ (type : Ty .value) (ref : Local scope type), ref.binding = binding := by
  induction scope with
  | nil => cases member
  | cons _ _ _ =>
      rename_i head tail ih
      rw [List.mem_cons] at member
      rcases member with same | tailmem
      · subst same
        exact ⟨Binding.type head, .here, rfl⟩
      · obtain ⟨type, ref, resolved⟩ := ih tailmem
        exact ⟨type, .there ref, resolved⟩

/-- A declared binding with no initial value rules out the strong start form. -/
theorem start_traegt_unmoeglich (scope : Scope) {binding : Binding} (member : binding ∈ scope)
    (empty : anfangswert binding.type = none) :
    ¬ ∃ env : Umgebung scope, (Rahmen.start scope).traegt env := by
  obtain ⟨type, ref, resolved⟩ := local_of_mem member
  subst resolved
  rintro ⟨env, carried⟩
  have initial := (start_traegt_iff scope env).mp carried ref
  have empty' : anfangswert type = none := by
    rw [← local_binding_type ref]
    exact empty
  rw [empty'] at initial
  cases initial

/-- The chosen weak form holds at every source start. -/
theorem TypLage.start (scope : Scope) : TypLage scope (Rahmen.start scope) := by
  intro type ref
  rw [start_lokale_at (scope := scope) ref]
  cases type with
  | bool => exact Or.inl ⟨false, rfl⟩
  | int lo hi =>
      by_cases ordered : lo ≤ hi
      · exact Or.inl ⟨⟨lo, Int.le_refl _, ordered⟩, by simp only [anfangswert, dif_pos ordered]⟩
      · exact Or.inr ⟨by simp only [anfangswert, dif_neg ordered], by
          simp only [anfangswert, dif_neg ordered]⟩
  | recordSchema _ _ _ => exact Or.inl ⟨PUnit.unit, rfl⟩
  | variantSchema _ _ _ _ => exact Or.inl ⟨PUnit.unit, rfl⟩
  | carrierSchema _ _ _ _ => exact Or.inl ⟨PUnit.unit, rfl⟩
  | effectGroupSchema _ => exact Or.inl ⟨PUnit.unit, rfl⟩
  | _ => exact Or.inr ⟨rfl, rfl⟩

end Gabbro.Core.Ast.InternalState
