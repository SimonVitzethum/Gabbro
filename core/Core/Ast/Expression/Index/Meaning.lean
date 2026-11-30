/-
  File:      Core/Ast/Expression/Index/Meaning.lean
  Subject:   The meaning of U2 generators and of the fallible index form. An outside answer
             has an explicit else channel: the result is always `proceed` or `elseBranch`,
             never a halt. Indices produced by a generator are in bounds by construction.
-/
module

public import Core.Ast.Expression.Index.Decision
public import Mathlib.Data.Nat.Init
public import Mathlib.Data.List.OfFn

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

/-- The result type has exactly the two continuing constructors, `proceed` and `elseBranch`.
    The statement names them and ties each one to the outside answer that produces it: an outside
    answer and an out-of-range number continue on the else branch; an in-range number proceeds with
    an index at that position. -/
def IndexElseNoHaltAussage : Prop :=
  ∀ (current : Collection) (answer : OutsideAnswer) (otherwise : Outcome (Idx current)),
    (answer = .outside → indexElse current answer otherwise = otherwise) ∧
    (∀ position, answer = .inRange position → position < current.length →
      ∃ i : Idx current, indexElse current answer otherwise = .proceed i ∧ i.position = position) ∧
    (∀ position, answer = .inRange position → ¬ position < current.length →
      indexElse current answer otherwise = otherwise) ∧
    (∀ result, indexElse current answer otherwise = result →
      ((∃ i : Idx current, result = .proceed i ∧ i.position < current.length) ∨
        result = .elseBranch))

theorem indexElse_noHalt : IndexElseNoHaltAussage := by
  intro current answer otherwise
  cases answer with
  | outside =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro _
        rfl
      · intro position impossible
        cases impossible
      · intro position impossible
        cases impossible
      · intro result equal
        rw [← equal]
        cases otherwise with
        | proceed i => exact Or.inl ⟨i, rfl, i.bound⟩
        | elseBranch => exact Or.inr rfl
  | inRange n =>
      by_cases bound : n < current.length
      · refine ⟨?_, ?_, ?_, ?_⟩
        · intro impossible
          cases impossible
        · intro position equality _
          cases equality
          exact ⟨⟨n, bound⟩, indexElse_inRange current n bound otherwise, rfl⟩
        · intro position equality contradiction
          cases equality
          exact (contradiction bound).elim
        · intro result equal
          rw [← equal, indexElse_inRange current n bound otherwise]
          exact Or.inl ⟨⟨n, bound⟩, rfl, bound⟩
      · refine ⟨?_, ?_, ?_, ?_⟩
        · intro impossible
          cases impossible
        · intro position equality contradiction
          cases equality
          exact (contradiction bound).elim
        · intro position equality _
          cases equality
          exact indexElse_outOfRange current n bound otherwise
        · intro result equal
          rw [← equal, indexElse_outOfRange current n bound otherwise]
          cases otherwise with
          | proceed i => exact Or.inl ⟨i, rfl, i.bound⟩
          | elseBranch => exact Or.inr rfl

/-- Meaning of `for x in xs`: an index belongs to the generator stream exactly when it is in
    bounds; its position is the position the loop sees. -/
def ForInMeaningAussage : Prop :=
  ∀ (xs : Collection) (i : Idx xs), i ∈ indicesOf xs ↔ i.position < xs.length

theorem forIn_meaning : ForInMeaningAussage := by
  intro xs i
  constructor
  · intro _
    exact i.bound
  · intro bounded
    simp only [indicesOf, List.mem_ofFn]
    exact ⟨⟨i.position, bounded⟩, by cases i; rfl⟩

/-- Meaning of `enumerate`: the pair carries exactly the index's own position. -/
def ForEnumerateMeaningAussage : Prop :=
  ∀ (xs : Collection) (i : Idx xs) (value : Nat),
    (i, value) ∈ enumerateIndices xs ↔ value = i.position ∧ i.position < xs.length

theorem forEnumerate_meaning : ForEnumerateMeaningAussage := by
  intro xs i value
  constructor
  · intro member
    simp only [enumerateIndices, List.mem_map] at member
    rcases member with ⟨index, indexMember, equality⟩
    have first : index = i := congrArg Prod.fst equality
    have second : index.position = value := congrArg Prod.snd equality
    subst i
    exact ⟨second.symm, (forIn_meaning xs index).mp indexMember⟩
  · rintro ⟨valueEq, bounded⟩
    subst value
    simp only [enumerateIndices, List.mem_map]
    exact ⟨i, (forIn_meaning xs i).mpr bounded, rfl⟩

/-- Meaning of `indices`: every in-bounds position occurs exactly once in source order. -/
def IndicesMeaningAussage : Prop :=
  ∀ (xs : Collection) (position : Nat), position < xs.length ↔
    ∃ i ∈ indicesOf xs, i.position = position

theorem indices_meaning : IndicesMeaningAussage := by
  intro xs position
  constructor
  · intro bounded
    refine ⟨⟨position, bounded⟩, ?_, rfl⟩
    exact (forIn_meaning xs ⟨position, bounded⟩).mpr bounded
  · rintro ⟨i, _, equal⟩
    rw [← equal]
    exact i.bound

/-- The generator stream is strictly ascending, so a position earlier in value is earlier in
    the stream. -/
theorem indicesOf_pairwise (xs : Collection) :
    (indicesOf xs).Pairwise (fun a b : Idx xs => a.position < b.position) := by
  simp only [indicesOf, List.pairwise_ofFn]
  intro i j increasing
  exact increasing

/-- `firstPosition` returns the FIRST accepting index: the found position accepts and every
    smaller position rejects, which distinguishes it from the list of all indices. -/
def FirstPositionAuxAussage : Prop :=
  ∀ (xs : Collection) (accepts : Nat → Bool) (indices : List (Idx xs)) (found : Idx xs),
    indices.Pairwise (fun a b : Idx xs => a.position < b.position) →
    firstPositionAux xs accepts indices = some found →
      accepts found.position = true ∧
        ∀ other ∈ indices, other.position < found.position → accepts other.position = false

theorem firstPositionAux_first : FirstPositionAuxAussage := by
  intro xs accepts indices found ascending
  induction indices with
  | nil =>
      intro impossible
      cases impossible
  | cons index rest ih =>
      simp only [List.pairwise_cons] at ascending
      intro result
      simp only [firstPositionAux] at result
      split at result
      · rename_i accepted
        have foundEq : found = index := (Option.some.inj result).symm
        subst found
        refine ⟨accepted, ?_⟩
        intro other member smaller
        simp only [List.mem_cons] at member
        rcases member with same | tail
        · subst other
          omega
        · have indexBefore : index.position < other.position := ascending.1 other tail
          omega
      · rename_i rejected
        have previous := ih ascending.2 result
        refine ⟨previous.1, ?_⟩
        intro other member smaller
        simp only [List.mem_cons] at member
        rcases member with same | tail
        · subst other
          exact Bool.eq_false_of_not_eq_true rejected
        · exact previous.2 other tail smaller

def PositionMeaningAussage : Prop :=
  ∀ (xs : Collection) (accepts : Nat → Bool) (found : Idx xs),
    firstPosition xs accepts = some found →
      accepts found.position = true ∧
        ∀ other ∈ indicesOf xs, other.position < found.position → accepts other.position = false

theorem firstPosition_spec : PositionMeaningAussage := by
  intro xs accepts found foundEq
  change firstPositionAux xs accepts (indicesOf xs) = some found at foundEq
  exact firstPositionAux_first xs accepts (indicesOf xs) found (indicesOf_pairwise xs) foundEq

end Gabbro.Core.Ast.Index
