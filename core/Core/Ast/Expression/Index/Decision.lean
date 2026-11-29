/-
  File:      Core/Ast/Expression/Index/Decision.lean
  Subject:   The checker's decisions for U2. A use of `idx<xs>` after a length change is a
             refusal with a concrete reason, never a warning; a plain number needs a proved
             bound. `idx_access_inbounds` and `idx_invalid_after_resize` are the two safety
             theorems of the form.
-/
module

public import Core.Ast.Expression.Index.Syntax

@[expose] public section

namespace Gabbro.Core.Ast.Index

/-- A concrete witness for a refusal. Every refused clause carries one, so a refusal is
    explained by the violated rule rather than by program logic. -/
inductive Refusal where
  | useAfterResize (created current : Collection) : Refusal
  | numericIndexUnproven (position length : Nat) : Refusal
  | splitExceedsLength (k length : Nat) : Refusal

/-- A checker decision is either acceptance or a refusal with its witness. -/
inductive Decision where
  | accepted
  | refused (why : Refusal)

/-- `xs[i]` with `i : idx<xs>` is decided by the type alone: the collection must still be the
    one the index was bound to. It needs no fact and no else. -/
def decideAccess (current : Collection) (i : Idx xs) : Decision :=
  if sameCollection xs current then .accepted
  else .refused (.useAfterResize xs current)

/-- A plain numeric index is accepted only when its bound is proved. The numeric value of an
    index stays usable exactly this way after a length change. -/
def decideNumber (current : Collection) (position : Nat) : Decision :=
  if position < current.length then .accepted
  else .refused (.numericIndexUnproven position current.length)

/-- `split_at(k)` keeps the bounds under the decided fact `k ≤ n`; without it the split is
    refused with the two numbers that violate the fact. -/
def decideSplitAt (k length : Nat) : Decision :=
  if k ≤ length then .accepted
  else .refused (.splitExceedsLength k length)

theorem decideAccess_accepted {xs current : Collection} (i : Idx xs)
    (same : sameCollection xs current) : decideAccess current i = .accepted := by
  simp only [decideAccess]
  simp only [if_pos same]

theorem decideAccess_refused {xs current : Collection} (i : Idx xs)
    (different : ¬ sameCollection xs current) :
    decideAccess current i = .refused (.useAfterResize xs current) := by
  simp only [decideAccess]
  simp only [if_neg different]

/-- Safety theorem: an accepted access with a typed index lies inside the current bounds. -/
def IndexAccessInboundsAussage : Prop :=
  ∀ {xs current : Collection} (i : Idx xs),
    decideAccess current i = .accepted → i.position < current.length

theorem idx_access_inbounds : IndexAccessInboundsAussage := by
  intro xs current i decision
  simp only [decideAccess] at decision
  split at decision
  · rename_i same
    simpa only [same.2] using i.bound
  · cases decision

/-- Safety theorem: any operation that changes the length invalidates every existing index. -/
def IdxInvalidAfterResizeAussage : Prop :=
  ∀ {xs : Collection} (r : Resize) (i : Idx xs),
    (r.apply xs).length ≠ xs.length →
      decideAccess (r.apply xs) i = .refused (.useAfterResize xs (r.apply xs))

theorem idx_invalid_after_resize : IdxInvalidAfterResizeAussage := by
  intro xs r i changed
  apply decideAccess_refused
  intro same
  exact changed same.2.symm

/-- Frame theorem: a resize that does not change the length is transparent to the decision. -/
theorem idx_resize_frame (r : Resize) (i : Idx xs)
    (same : (r.apply xs).length = xs.length) :
    decideAccess (r.apply xs) i = decideAccess xs i := by
  rw [decideAccess_accepted i (Resize.apply_frame xs r same)]
  rw [decideAccess_accepted i (sameCollection_refl xs)]

/-- A numeric index is accepted exactly when its bound is proved. -/
theorem decideNumber_accepts_bound (current : Collection) (position : Nat)
    (bound : position < current.length) : decideNumber current position = .accepted := by
  simp only [decideNumber]
  simp only [if_pos bound]

theorem decideNumber_refuses_unproven (current : Collection) (position : Nat)
    (unproven : ¬ position < current.length) :
    decideNumber current position = .refused (.numericIndexUnproven position current.length) := by
  simp only [decideNumber]
  simp only [if_neg unproven]

/-- A split is accepted exactly under the fact `k ≤ n`. -/
theorem decideSplitAt_accepts (k length : Nat) (bound : k ≤ length) :
    decideSplitAt k length = .accepted := by
  simp only [decideSplitAt]
  simp only [if_pos bound]

theorem decideSplitAt_refuses (k length : Nat) (unproven : ¬ k ≤ length) :
    decideSplitAt k length = .refused (.splitExceedsLength k length) := by
  simp only [decideSplitAt]
  simp only [if_neg unproven]

end Gabbro.Core.Ast.Index
