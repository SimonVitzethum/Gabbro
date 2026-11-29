/-
  File:      core/Core/Ast/Aggregate/InternalState/Beweise/Layout/ScopeSpans.lean
  Subject:   Composition lemmas for the typed source scopes emitted by elaboration:
             spans stay inside their fragment, an appended fragment wins at its own
             positions, and an enclosing scope is the fallback of its inner scopes.
-/
module

public import Core.Ast.Semantik.Elaborierung

@[expose] public section

namespace Gabbro.Core.Ast.InternalState

open Semantik Maschine Katalog

/-- Every emitted span ends inside the fragment's instruction range. -/
def ScopesBounded (p : Fragment) : Prop :=
  ∀ row ∈ p.quellScopes, row.2.1 ≤ p.code.length

theorem scopesBounded_leer : ScopesBounded Fragment.leer := by
  intro row member
  cases member

theorem scopesBounded_einzel (b : Befehl) : ScopesBounded (Fragment.einzel b) := by
  intro row member
  cases member

theorem scopesBounded_anhaengen {a b : Fragment}
    (ha : ScopesBounded a) (hb : ScopesBounded b) : ScopesBounded (a.anhaengen b) := by
  intro row member
  simp only [Fragment.anhaengen, List.mem_append] at member
  rcases member with member | member
  · rw [Fragment.anhaengen, List.length_append]
    exact Nat.le_trans (ha row member) (Nat.le_add_right _ _)
  · obtain ⟨inner, innerMember, rfl⟩ := List.mem_map.mp member
    have bound := hb inner innerMember
    rw [Fragment.anhaengen, List.length_append]
    exact Nat.add_le_add_left bound _

theorem scopesBounded_mitScope (p : Fragment) (scope : Scope) (hp : ScopesBounded p) :
    ScopesBounded (p.mitScope scope) := by
  intro row member
  simp only [Fragment.mitScope, List.mem_append] at member
  rcases member with member | member
  · exact hp row member
  · rw [List.mem_singleton.mp member]
    exact Nat.le_refl _

theorem scopesBounded_mitGrenzen (p : Fragment) (before after : Scope) (hp : ScopesBounded p) :
    ScopesBounded (p.mitGrenzen before after) := by
  unfold Fragment.mitGrenzen
  exact scopesBounded_mitScope p before hp

/-- At a position of the right fragment, the appended fragment's innermost scope wins:
    the left fragment's spans all end before that position. -/
theorem quellScopeAt_anhaengen_rechts {a b : Fragment} (ha : ScopesBounded a)
    {i : Nat} (hi : i < b.code.length) :
    (a.anhaengen b).quellScopeAt (a.code.length + i) = b.quellScopeAt i := by
  let atRight := fun (row : Nat × Nat × Scope) =>
    decide (row.1 ≤ a.code.length + i) && decide (a.code.length + i < row.2.1)
  have leftNone : a.quellScopes.find? atRight = none := by
    apply List.find?_eq_none.mpr
    intro row member
    have bound := ha row member
    have outside : ¬ a.code.length + i < row.2.1 := by omega
    simp only [atRight, outside, decide_false, Bool.and_false, Bool.false_eq_true,
      not_false_eq_true]
  let shifted := fun (row : Nat × Nat × Scope) =>
    (a.code.length + row.1, a.code.length + row.2.1, row.2.2)
  have matchShift : atRight ∘ shifted = fun (row : Nat × Nat × Scope) =>
      decide (row.1 ≤ i) && decide (i < row.2.1) := by
    funext row
    simp only [Function.comp_apply, atRight, shifted]
    by_cases opens : row.1 ≤ i
    · have shiftedOpens : a.code.length + row.1 ≤ a.code.length + i := by omega
      by_cases closes : i < row.2.1
      · have shiftedCloses : a.code.length + i < a.code.length + row.2.1 := by omega
        simp only [opens, closes, shiftedOpens, shiftedCloses, decide_true,
          Bool.and_true]
      · have shiftedCloses : ¬ a.code.length + i < a.code.length + row.2.1 := by omega
        simp only [opens, closes, shiftedOpens, shiftedCloses, decide_true,
          decide_false, Bool.and_false]
    · have shiftedOpens : ¬ a.code.length + row.1 ≤ a.code.length + i := by omega
      simp only [opens, shiftedOpens, decide_true, decide_false, Bool.false_and]
  unfold Fragment.quellScopeAt
  simp only [Fragment.anhaengen, List.length_append, List.find?_append]
  change ((a.quellScopes.find? atRight).or
    ((b.quellScopes.map shifted).find? atRight)).map (fun row => row.2.2) = _
  rw [leftNone, Option.none_or, List.find?_map, matchShift]
  rw [Option.map_map]
  have compose : (fun row : Nat × Nat × Scope => row.2.2) ∘ shifted =
      fun row : Nat × Nat × Scope => row.2.2 := by
    funext row
    rfl
  rw [compose]

/-- At a position of the left fragment, its own scopes win: appended spans start
    at the boundary and cannot reach backwards. -/
theorem quellScopeAt_anhaengen_links {a b : Fragment} (hb : ScopesBounded b)
    {i : Nat} (hi : i < a.code.length) :
    (a.anhaengen b).quellScopeAt i = a.quellScopeAt i := by
  let atLeft := fun (row : Nat × Nat × Scope) =>
    decide (row.1 ≤ i) && decide (i < row.2.1)
  let shifted := fun (row : Nat × Nat × Scope) =>
    (a.code.length + row.1, a.code.length + row.2.1, row.2.2)
  have rightNone : (b.quellScopes.map shifted).find? atLeft = none := by
    apply List.find?_eq_none.mpr
    intro row member
    obtain ⟨inner, innerMember, rfl⟩ := List.mem_map.mp member
    have bound := hb inner innerMember
    have outside : ¬ a.code.length + inner.1 ≤ i := by omega
    simp only [atLeft, shifted, outside, decide_false, Bool.false_and,
      Bool.false_eq_true, not_false_eq_true]
  unfold Fragment.quellScopeAt
  simp only [Fragment.anhaengen, List.find?_append]
  change ((a.quellScopes.find? atLeft).or
    ((b.quellScopes.map shifted).find? atLeft)).map (fun row => row.2.2) = _
  rw [rightNone, Option.or_none]

/-- An enclosing scope is consulted only when no inner scope covers the position. -/
theorem quellScopeAt_mitScope {p : Fragment} {scope : Scope} {i : Nat}
    (hi : i < p.code.length) :
    (p.mitScope scope).quellScopeAt i = (p.quellScopeAt i).or (some scope) := by
  unfold Fragment.quellScopeAt Fragment.mitScope
  simp only [List.find?_append]
  cases found : p.quellScopes.find?
      (fun row : Nat × Nat × Scope => row.1 ≤ i && i < row.2.1) with
  | some row =>
      rfl
  | none =>
      simp only [found, Option.none_or]
      have h0 : decide (0 ≤ i) = true := decide_eq_true_eq.mpr (Nat.zero_le i)
      have h1 : decide (i < p.code.length) = true := decide_eq_true_eq.mpr hi
      have cover : decide (0 ≤ i) && decide (i < p.code.length) = true := by
        calc
          decide (0 ≤ i) && decide (i < p.code.length) = true && true :=
            congrArg₂ Bool.and h0 h1
          _ = true := rfl
      change (match decide (0 ≤ i) && decide (i < p.code.length) with
        | true => some (0, p.code.length, scope)
        | false => (none : Option (Nat × Nat × Scope))).map (fun x : Nat × Nat × Scope => x.2.2) = some scope
      rw [cover]
      rfl

/-- A position of a fragment with no inner scope takes the enclosing scope. -/
theorem quellScopeAt_mitScope_of_none {p : Fragment} {scope : Scope} {i : Nat}
    (hi : i < p.code.length) (noneAt : p.quellScopeAt i = none) :
    (p.mitScope scope).quellScopeAt i = some scope := by
  rw [quellScopeAt_mitScope hi, noneAt, Option.none_or]

end Gabbro.Core.Ast.InternalState
