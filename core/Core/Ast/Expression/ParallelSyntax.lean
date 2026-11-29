/-
  File:      Core/Ast/Expression/ParallelSyntax.lean
  Subject:   Syntax and checker decision for the deterministic parallel block forms (M6F, B35):
             `parallel for i in a..b { ... }`, `parallel { ... } and { ... }` and `reduce(op)`.

  The three forms are surface constructors of one inductive `ParallelBlock`. The checker's rule
  is a DECISION, never a warning and never a user proof: branches write pairwise disjoint places
  (affine index expressions injective in the loop index, decided by `parallelWritesSafe` in the
  shape of `accelWritesSafe`), they use no atomics and they make no outside choice. A `reduce`
  additionally carries an associativity clause; it is admitted only when that clause is present.
-/
module

public import Core.Katalog.Seiten

@[expose] public section

namespace Gabbro.Core.Ast.Parallel

open Gabbro.Core.Katalog

/-- The index expression of a `parallel for`: the affine `scale * i + offset` in the loop index
    `i`. Its stride decides injectivity; the user writes no proof. -/
structure ParallelIndexExpr where
  scale : Nat
  offset : Nat
  deriving DecidableEq, Repr

/-- The value of an index expression at one loop index. -/
def parallelIndexValue (expr : ParallelIndexExpr) (i : Nat) : Nat :=
  expr.scale * i + expr.offset

/-- The associativity clause of `reduce(op)`. `assoc` is required for admission; `comm` is
    optional and, when present, permits an order-independent fold. Both are read from the operator
    by the checker, not proved by the user. -/
structure ReduceClause where
  assoc : Bool
  comm : Bool
  deriving DecidableEq, Repr

/-- A static write site of one branch: the branch, its index expression, the declared region and
    the number of cells written. -/
structure ParallelWrite where
  branch : Nat
  index : ParallelIndexExpr
  region : Nat
  width : Nat
  deriving DecidableEq, Repr

/-- The cells a branch writes over its whole iteration range, as a half-open interval. For an
    `and` block the bound is one, so the interval is a single write. -/
def parallelBranchSpan (regions : List Strecke) (site : ParallelWrite) (bound : Nat) : Option Strecke :=
  match regions[site.region]? with
  | none => none
  | some region =>
      some ⟨region.von + parallelIndexValue site.index 0,
        region.von + parallelIndexValue site.index (bound - 1) + site.width⟩

/-- The checker's disjointness decision. A write is admitted only with a positive stride, a
    positive width, a bound region and pairwise separated branch intervals over the whole loop
    range. This is the interval/injectivity decision of `accelWritesSafe`, lifted to the parallel
    block forms. It is a closed combination of decidable comparisons, so the checker decides it. -/
def parallelWritesSafe (regions : List Strecke) (bound : Nat) : List ParallelWrite → Prop
  | [] => True
  | site :: rest =>
      0 < site.width ∧
      0 < site.index.scale ∧
      (parallelBranchSpan regions site bound).isSome = true ∧
      (∀ other ∈ rest, other.branch ≠ site.branch →
        match parallelBranchSpan regions site bound, parallelBranchSpan regions other bound with
        | some first, some second => Strecke.getrennt first second
        | _, _ => False) ∧
      parallelWritesSafe regions bound rest

/-- The decidable facts the checker reads for one block: its static writes, the loop bound, the
    declared regions, whether the block uses an atomic or an outside choice, and the optional
    reduction clause. -/
structure ParallelBlockFacts where
  writes : List ParallelWrite
  bound : Nat
  regions : List Strecke
  usesAtomic : Bool
  usesOutsideChoice : Bool
  clause : Option ReduceClause
  deriving DecidableEq, Repr

/-- The whole checker rule of a deterministic parallel block: disjoint writes, no atomic, no
    outside choice, and an associativity clause when the block reduces. -/
def parallelBlockSafe (facts : ParallelBlockFacts) : Prop :=
  parallelWritesSafe facts.regions facts.bound facts.writes ∧
  facts.usesAtomic = false ∧
  facts.usesOutsideChoice = false ∧
  match facts.clause with
  | none => True
  | some clause => clause.assoc = true

/-- The decision carries its reason: an admitted decision holds the rule, a refused decision
    holds its negation. There is no undecided or halting answer, and refusal is never a warning. -/
inductive ParallelDecision (facts : ParallelBlockFacts) where
  | admitted (safe : parallelBlockSafe facts)
  | refused (notSafe : ¬ parallelBlockSafe facts)

/-- A refused decision is reported as a refusal, not as a warning. -/
def ParallelDecision.isRefused {facts : ParallelBlockFacts} :
    ParallelDecision facts → Bool
  | .admitted _ => false
  | .refused _ => true

/-- The three deterministic block forms, as one surface inductive. New constructors are appended
    at the end. -/
inductive ParallelBlock where
  | parallelFor (start bound : Nat) (body : List ParallelWrite)
  | parallelAnd (branches : List (List ParallelWrite))
  | reduce (body : List ParallelWrite) (clause : ReduceClause)
  deriving DecidableEq, Repr

end Gabbro.Core.Ast.Parallel
