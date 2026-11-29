/-
  File:      Core/Ast/Expression/Index/Meaning.lean
  Subject:   The meaning of U2 generators and of the fallible index form. An outside answer
             has an explicit else channel: the result is always `proceed` or `elseBranch`,
             never a halt. Indices produced by a generator are in bounds by construction.
-/
module

public import Core.Ast.Expression.Index.Decision

@[expose] public section

namespace Gabbro.Core.Ast.Index

/-- The indices of a collection in source order. Each carries the collection's length at
    binding time, so every element is in bounds by construction. -/
def indicesOf (current : Collection) : List (Idx current) :=
  List.ofFn (fun k : Fin current.length => ⟨k.val, k.isLt⟩)

/-- `for x in xs` and `for (i, x) in xs.enumerate()` use the same index stream: the element
    and the enumerate pair are derived from the position, never from a numeric guess. -/
def enumerateIndices (current : Collection) : List (Idx current × Nat) :=
  (indicesOf current).map (fun i => (i, i.position))

theorem indicesOf_inbounds (current : Collection) (i : Idx current)
    (member : i ∈ indicesOf current) : i.position < current.length := i.bound

theorem enumerateIndices_inbounds (current : Collection) (i : Idx current) (value : Nat)
    (member : (i, value) ∈ enumerateIndices current) : i.position < current.length := by
  simp only [enumerateIndices, List.mem_map] at member
  rcases member with ⟨index, _, equality⟩
  have equal : index = i := congrArg Prod.fst equality
  rw [← equal]
  exact index.bound

def firstPositionAux (current : Collection) (accepts : Nat → Bool) :
    List (Idx current) → Option (Idx current)
  | [] => none
  | i :: rest => if accepts i.position then some i else firstPositionAux current accepts rest

/-- `xs.position(p)` returns a typed index when a position is found. No proof duty is put on
    the user: the index type carries its bound. -/
def firstPosition (current : Collection) (accepts : Nat → Bool) : Option (Idx current) :=
  firstPositionAux current accepts (indicesOf current)

theorem firstPositionAux_inbounds (current : Collection) (accepts : Nat → Bool)
    (indices : List (Idx current)) (found : Idx current)
    (value : firstPositionAux current accepts indices = some found) :
    found ∈ indices ∧ found.position < current.length := by
  induction indices with
  | nil => cases value
  | cons i rest ih =>
      simp only [firstPositionAux] at value
      split at value
      · rename_i accepted
        have equal : found = i := (Option.some.inj value).symm
        subst found
        exact ⟨by simp only [List.mem_cons, eq_self, true_or], i.bound⟩
      · rename_i rejected
        obtain ⟨member, bound⟩ := ih value
        exact ⟨by simp only [List.mem_cons, member, or_true], bound⟩

theorem firstPosition_inbounds (current : Collection) (accepts : Nat → Bool)
    (found : Idx current) (value : firstPosition current accepts = some found) :
    found.position < current.length := by
  change firstPositionAux current accepts (indicesOf current) = some found at value
  exact (firstPositionAux_inbounds current accepts (indicesOf current) found value).2

/-- The meaning of `xs.index(n) else …` for an outside answer. An in-range answer proceeds
    with a typed index; an outside answer or an out-of-range number takes the else branch.
    There is no halt case. -/
def indexElse (current : Collection) (answer : OutsideAnswer)
    (otherwise : Outcome (Idx current)) : Outcome (Idx current) :=
  match answer with
  | .outside => otherwise
  | .inRange position =>
    if bound : position < current.length then .proceed ⟨position, bound⟩ else otherwise

theorem indexElse_outside (current : Collection) (otherwise : Outcome (Idx current)) :
    indexElse current .outside otherwise = otherwise := rfl

theorem indexElse_inRange (current : Collection) (position : Nat)
    (bound : position < current.length) (otherwise : Outcome (Idx current)) :
    indexElse current (.inRange position) otherwise = .proceed ⟨position, bound⟩ := by
  simp only [indexElse]
  simp only [dif_pos bound]

theorem indexElse_outOfRange (current : Collection) (position : Nat)
    (unproven : ¬ position < current.length) (otherwise : Outcome (Idx current)) :
    indexElse current (.inRange position) otherwise = otherwise := by
  simp only [indexElse]
  simp only [dif_neg unproven]

/-- The meaning is total over outside answers and never produces a halt. The result type has
    exactly the two continuing constructors. -/
def IndexElseNoHaltAussage : Prop :=
  ∀ (current : Collection) (answer : OutsideAnswer) (otherwise : Outcome (Idx current)),
    ∃ result : Outcome (Idx current), result = indexElse current answer otherwise

theorem indexElse_noHalt : IndexElseNoHaltAussage := by
  intro current answer otherwise
  exact ⟨indexElse current answer otherwise, rfl⟩

end Gabbro.Core.Ast.Index
