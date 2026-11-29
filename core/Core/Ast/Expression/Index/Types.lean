/-
  File:      Core/Ast/Expression/Index/Types.lean
  Subject:   The two value types of PLAN U2: an index bound to a collection (`idx<xs>`) and a
             slice whose length is part of its type (`[T; n]`). Both are added as new forms;
             no pinned inductive is changed.
-/
module

public import Core.Ast.Aggregate.Types.Model

@[expose] public section

namespace Gabbro.Core.Ast.Index

open Gabbro.Core.Text

/-- A collection as seen by the index rules: its declared name and the length that an index
    binding observes. A rebind of the name is a new value of this structure. -/
structure Collection where
  name : Identifier
  length : Nat

/-- A value of `idx<xs>`: the numeric position, the length of `xs` at binding time and the
    proof that the position was in bounds then. It carries its collection's identity, so a
    length change or a rebind invalidates it at the checker. -/
structure Idx (xs : Collection) where
  position : Nat
  bound : position < xs.length

/-- The number of an index stays available as a plain number, but using it as an index of the
    current collection still needs a fact; `xs[i]` with `i : idx<xs>` does not. -/
def Idx.number (i : Idx xs) : Nat := i.position

theorem Idx.number_bound (i : Idx xs) : i.number < xs.length := i.bound

/-- Two collection values denote the same collection at a program point exactly when the
    name and the length agree. Only a length change or a rebind breaks this. -/
abbrev sameCollection (xs current : Collection) : Prop :=
  xs.name.val = current.name.val ∧ xs.length = current.length

theorem sameCollection_refl (xs : Collection) : sameCollection xs xs := ⟨rfl, rfl⟩

/-- A slice `[T; n]` carries its length `n` in the type. The element is a Lean type here so the
    bounds theorems speak about real positions, not about a printed spelling. -/
structure Slice (element : Type u) (length : Nat) where
  data : Fin length → element

/-- A length change of a collection. Appending, removing and rebinding are the three ways a
    program can invalidate existing indices; a resize with no length change is a frame. -/
inductive Resize where
  | append (count : Nat)
  | remove (count : Nat)
  | rebind (length : Nat)
  deriving DecidableEq

def Resize.apply (xs : Collection) : Resize → Collection
  | .append count => { xs with length := xs.length + count }
  | .remove count => { xs with length := xs.length - count }
  | .rebind length => { xs with length := length }

theorem Resize.apply_name (xs : Collection) (r : Resize) : (r.apply xs).name = xs.name := by
  cases r <;> rfl

theorem Resize.apply_frame (xs : Collection) (r : Resize)
    (same : (r.apply xs).length = xs.length) : sameCollection xs (r.apply xs) := by
  exact ⟨congrArg Subtype.val (Resize.apply_name xs r).symm, same.symm⟩

end Gabbro.Core.Ast.Index
