/-
  File:      Core/Ast/Expression/ParallelReduce.lean
  Subject:   The `reduce(op)` form: an associativity clause decides whether the fold is independent
             of arrival order. With an associative and commutative operator the fold is a mover and
             the reduction result is the same on every interleaving; with an associative operator
             only, the result is taken in a fixed tree order by contribution index, again independent
             of the arrival order. Without the clause the checker refuses the block.
-/
module

public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Logic.OpClass
public import Core.Ast.Expression.ParallelMeaning

@[expose] public section

namespace Gabbro.Core.Ast.Parallel

/-- One contribution to a reduction, tagged with its branch index so a fixed tree order can be
    recovered whatever order the branches arrive in. -/
structure Contribution where
  idx : Nat
  value : Nat
  deriving DecidableEq, Repr

/-- Distinct contributions have distinct indices. -/
def contributionsUnique (cs : List Contribution) : Prop :=
  cs.Nodup ∧ ∀ c ∈ cs, ∀ d ∈ cs, c.idx = d.idx → c = d

/-- The contribution of branch `i`, if it arrived. -/
def contributionValue (cs : List Contribution) (i : Nat) : Option Nat :=
  (cs.find? (fun c => c.idx == i)).map Contribution.value

/-- Fixed tree order: fold the branches by increasing index, never by arrival order. -/
def reduceByIndex (op : Nat → Nat → Nat) (init : Nat) (count : Nat)
    (cs : List Contribution) : Nat :=
  (List.range count).foldl
    (fun acc i => match contributionValue cs i with
      | some value => op acc value
      | none => acc) init

/-- Arrival order: fold the values in the order the branches happen to arrive. -/
def reduceByArrival (op : Nat → Nat → Nat) (init : Nat) (cs : List Contribution) : Nat :=
  (cs.map Contribution.value).foldl op init

/-- The indexed contribution of a branch is invariant under permutation. -/
theorem contributionValuePerm (i : Nat) {cs₁ cs₂ : List Contribution}
    (hperm : List.Perm cs₁ cs₂) (unique₁ : contributionsUnique cs₁) :
    contributionValue cs₁ i = contributionValue cs₂ i := by
  have huniqPred : ∀ a ∈ cs₁, ∀ b ∈ cs₁,
      (fun c : Contribution => c.idx == i) a = true →
      (fun c => c.idx == i) b = true → a = b := by
    intro a ha b hb hapa hbpb
    have ai : a.idx = i := by simpa using hapa
    have bi : b.idx = i := by simpa using hbpb
    exact unique₁.2 a ha b hb (by rw [ai, bi])
  have hfind := parallelFindPerm (fun c : Contribution => c.idx == i) hperm huniqPred
  simp only [contributionValue, hfind]

/-- The indexed fold depends only on the set of contributions, not on their arrival order. -/
def ReduceFixedOrderAussage : Prop :=
  ∀ (op : Nat → Nat → Nat) (init count : Nat) (cs₁ cs₂ : List Contribution),
    contributionsUnique cs₁ → List.Perm cs₁ cs₂ →
    reduceByIndex op init count cs₁ = reduceByIndex op init count cs₂

theorem reduceFixedOrder : ReduceFixedOrderAussage := by
  intro op init count cs₁ cs₂ unique₁ hperm
  unfold reduceByIndex
  have hval : ∀ i, contributionValue cs₁ i = contributionValue cs₂ i := by
    intro i
    exact contributionValuePerm i hperm unique₁
  have hstep :
      (fun acc i => match contributionValue cs₁ i with
        | some value => op acc value
        | none => acc) =
      (fun acc i => match contributionValue cs₂ i with
        | some value => op acc value
        | none => acc) := by
    funext acc i
    rw [hval i]
  rw [hstep]

/-- With an associative and commutative operator the arrival-order fold is a mover: any two
    interleavings of the same contributions give the same result. -/
def ReduceOrderIndependentAussage : Prop :=
  ∀ (op : Nat → Nat → Nat) (init : Nat) (cs₁ cs₂ : List Contribution),
    (∀ a b c, op (op a b) c = op a (op b c)) →
    (∀ a b, op a b = op b a) →
    List.Perm cs₁ cs₂ →
    reduceByArrival op init cs₁ = reduceByArrival op init cs₂

theorem reduceOrderIndependent : ReduceOrderIndependentAussage := by
  intro op init cs₁ cs₂ assoc comm hperm
  unfold reduceByArrival
  have rightComm : ∀ b a₁ a₂ : Nat, op (op b a₁) a₂ = op (op b a₂) a₁ := by
    intro b a₁ a₂
    simp only [assoc, comm a₁ a₂]
  letI : RightCommutative op := ⟨rightComm⟩
  exact (hperm.map Contribution.value).foldl_eq init

/-- A reduction without the associativity clause is refused, not warned about. -/
def ReduceRefusalAussage : Prop :=
  ∀ facts : ParallelBlockFacts, facts.clause = some ⟨false, true⟩ →
    ∃ decision : ParallelDecision facts, decision.isRefused = true

theorem reduceRefusal : ReduceRefusalAussage := by
  intro facts hclause
  have notSafe : ¬ parallelBlockSafe facts := by
    intro safe
    simp only [parallelBlockSafe, hclause, ReduceClause.assoc, reduceCtorEq, and_false] at safe
    exact safe
  exact ⟨ParallelDecision.refused notSafe, rfl⟩

end Gabbro.Core.Ast.Parallel
