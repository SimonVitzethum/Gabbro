/-
  File:      Core/Ast/Expression/Index/Syntax.lean
  Subject:   The additive U2 form family: the generators that produce `idx<xs>` (`for`,
             `enumerate`, `indices`, `position`, `index(n) else`), the checked access `xs[i]`,
             the length-carrying slice operations and the length-changing operations.
-/
module

public import Core.Ast.Expression.Index.Types

@[expose] public section

namespace Gabbro.Core.Ast.Index

/-- The closed set of index and slice forms. Each row is modelled in its own right; the list
    below is the finite enumeration used by the registry coverage theorem. -/
inductive Forms where
  | forIn
  | forEnumerate
  | indices
  | position
  | indexElse
  | access
  | splitAt
  | chunks
  | windows
  | zip
  | prefix
  | resize
  deriving DecidableEq, Repr

namespace Forms

/-- The decide-free enumeration of every form. -/
def all : List Forms :=
  [.forIn, .forEnumerate, .indices, .position, .indexElse, .access,
   .splitAt, .chunks, .windows, .zip, .prefix, .resize]

theorem mem_all (form : Forms) : form ∈ all := by
  cases form <;> simp only [all, List.mem_cons, List.mem_singleton, List.not_mem_nil,
    reduceCtorEq, eq_self, true_or, false_or, or_true, or_false]

end Forms

/-- The answer of the outside provider of a collection value. Only an in-range position can
    become an index; an outside answer takes the written else channel and never halts. -/
inductive OutsideAnswer where
  | inRange (position : Nat)
  | outside
  deriving DecidableEq, Repr

/-- The result of a form with an explicit else channel. There is deliberately no halt
    constructor: an outside answer always continues in one of the two branches. -/
inductive Outcome (value : Type u) where
  | proceed (value : value)
  | elseBranch

end Gabbro.Core.Ast.Index
