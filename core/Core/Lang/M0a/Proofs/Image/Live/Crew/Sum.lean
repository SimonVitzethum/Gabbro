module

public import Mathlib.Logic.Hydra
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Group.Multiset

/-
  A measure for things of which one at a time becomes smaller while new ones appear that are smaller than it was: the
  multiset of their ranks (`Drops.wf`).
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

variable {α : Type*} [LT α] {N k : Nat} {f f' : Nat → Option α} {a : α}

/-- Between `f` and `f'`, the ranks of the things below `N`, that of one thing became smaller, or it went away, and new
    things have a rank below the one it had. -/
def Drops (N : Nat) (f' f : Nat → Option α) : Prop :=
  ∃ k < N, ∃ a, f k = some a ∧ (∀ b, f' k = some b → b < a) ∧
    ∀ j, j ≠ k → f' j = f j ∨ f j = none ∧ ∀ b, f' j = some b → b < a

/-- The ranks of the things below `N`. -/
def total (N : Nat) (f : Nat → Option α) : Multiset α := ∑ j ∈ Finset.range N, (f j).elim 0 fun a => {a}

theorem mem_elim {o : Option α} {b : α} (h : b ∈ (o.elim 0 fun a => {a} : Multiset α)) : o = some b := by
  cases o with
  | none => exact absurd h (Multiset.notMem_zero b)
  | some c => exact congrArg some (Multiset.mem_singleton.mp h).symm

/-- The measure becomes smaller. -/
theorem Drops.total (h : Drops N f' f) : Relation.CutExpand (· < ·) (total N f') (total N f) := by
  classical
  obtain ⟨k, hk, a, h1, h2, h3⟩ := h
  let t : Nat → Multiset α := fun j =>
    if j = k ∨ f j = none then (f' j).elim 0 fun a => {a} else 0
  refine ⟨∑ j ∈ Finset.range N, t j, a, fun b hb => ?_, ?_⟩
  · obtain ⟨j, _, h4⟩ := Multiset.mem_sum.mp hb
    by_cases h5 : j = k ∨ f j = none
    · rw [show t j = _ from if_pos h5] at h4
      have h6 := mem_elim h4
      by_cases h7 : j = k
      · subst h7
        exact h2 b h6
      · rcases h3 j h7 with h8 | h8
        · rw [h8, h5.resolve_left h7] at h6
          cases h6
        · exact h8.2 b h6
    · rw [show t j = _ from if_neg h5] at h4
      exact absurd h4 (Multiset.notMem_zero b)
  · have h4 : ({a} : Multiset α) = ∑ j ∈ Finset.range N, if j = k then {a} else 0 := by
      rw [Finset.sum_ite_eq' (Finset.range N) k fun _ => ({a} : Multiset α), if_pos (Finset.mem_range.mpr hk)]
    rw [h4, Ledger.total, Ledger.total, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h5 : j = k
    · subst h5
      rw [if_pos rfl, show t j = _ from if_pos (.inl rfl), h1]
      exact add_comm _ _
    · rw [if_neg h5, add_zero]
      by_cases h6 : f j = none
      · rw [show t j = _ from if_pos (.inr h6), h6]
        exact (zero_add _).symm
      · rw [show t j = _ from if_neg (not_or.mpr ⟨h5, h6⟩), add_zero, (h3 j h5).resolve_right fun h7 => h6 h7.1]

/-- **This goes on only so often.** -/
theorem Drops.wf {α : Type*} [Preorder α] [WellFoundedLT α] (N : Nat) :
    WellFounded (Drops N : (Nat → Option α) → (Nat → Option α) → Prop) :=
  Subrelation.wf (fun h => Drops.total h) (InvImage.wf (Ledger.total N) (wellFounded_lt (α := α)).cutExpand)

end Gabbro.Core.S.Ledger
