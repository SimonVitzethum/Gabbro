module

public import Core.Trusted.Axiomatic.Thread
public import Core.Trusted.Proofs.K3.M1.Conc.Swap.Fold
public import Core.Trusted.Proofs.K3.M1.Conc.Swap.Indep

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Happens-before under a tick swap (assignment K3-W6b r4): over the clean
  forms of `p_spawnjoin` and `p_preempt` (no access, lock, mark, grant, share,
  free, allocation or ask), happens-before transports along the index swap,
  because every synchronisation clause either follows the indices or names
  the swapped pair, and the named pair is excluded by independence (a spawn
  of the tick's context, or a crash, would happen-before the tick). Program
  order is the index order within a context in both executions.
-/

/-- A clean event: none of the constructors whose synchronisation clauses
    read other indices. -/
def NoSyncForm (e : Ev) : Prop :=
  (∀ h ev a d, e ≠ .access h ev a d) ∧ (∀ c l r, e ≠ .lockAcquire c l r) ∧
  (∀ c l, e ≠ .lockRelease c l) ∧ (∀ c l, e ≠ .lockWait c l) ∧
  (∀ c p, e ≠ .mark c p) ∧ (∀ c p, e ≠ .require c p) ∧
  (∀ c d h a, e ≠ .grant c d h a) ∧ (∀ c d h, e ≠ .share c d h) ∧
  (∀ c h d, e ≠ .free c h d) ∧
  (∀ c b s g o l k p du ly, e ≠ .alloc c b s g o l k p du ly) ∧
  ∀ c q, e ≠ .ask c q

/-- Untiming preserves the hardware flag. -/
theorem ofHw_untimed_swap (e : Ev) : e.untimed.ofHw = e.ofHw := by
  cases e <;> rfl

/-- An event whose untimed image is a crash is that crash. -/
theorem untimed_crash_swap {e : Ev} (h : e.untimed = .crash) : e = .crash := by
  cases e <;> simp only [Ev.untimed, reduceCtorEq] at h
  rfl

/-- An event whose untimed image is a spawn is that spawn. -/
theorem untimed_spawn_swap {e : Ev} {c c' d : Nat}
    (h : e.untimed = .spawn c c' d) : e = .spawn c c' d := by
  cases e <;> simp only [Ev.untimed, reduceCtorEq] at h
  cases h
  rfl

/-- An event whose untimed image is an end of context is that end. -/
theorem untimed_endCtx_swap {e : Ev} {c : Nat}
    (h : e.untimed = .endCtx c) : e = .endCtx c := by
  cases e <;> simp only [Ev.untimed, reduceCtorEq] at h
  cases h
  rfl

/-- An event whose untimed image is a join is that join. -/
theorem untimed_join_swap {e : Ev} {c c' : Nat}
    (h : e.untimed = .join c c') : e = .join c c' := by
  cases e <;> simp only [Ev.untimed, reduceCtorEq] at h
  cases h
  rfl

/-- An event whose untimed image is a preempt is that preempt. -/
theorem untimed_preempt_swap {e : Ev} {c c' : Nat} {hs : List Handle}
    (h : e.untimed = .preempt c c' hs) : e = .preempt c c' hs := by
  cases e <;> simp only [Ev.untimed, reduceCtorEq] at h
  cases h
  rfl

/-- The list lookup at the left of an adjacent pair. -/
theorem getElem?_swap_left {pre suf : List Ev} {a b : Ev} :
    (pre ++ [a, b] ++ suf)[pre.length]? = some a := by
  rw [List.append_assoc, List.getElem?_append_right (l₁ := pre) (i := pre.length) (le_refl _)]
  simp only [Nat.sub_self, List.cons_append, List.getElem?_cons_zero]

/-- The list lookup at the right of an adjacent pair. -/
theorem getElem?_swap_right {pre suf : List Ev} {a b : Ev} :
    (pre ++ [a, b] ++ suf)[pre.length + 1]? = some b := by
  rw [List.append_assoc,
    List.getElem?_append_right (l₁ := pre) (i := pre.length + 1) (by omega)]
  have h1 : pre.length + 1 - pre.length = 1 := by omega
  rw [h1]
  simp only [List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero]

/-- The swap index is an involution. -/
theorem swapIdx_swapIdx (p i : Nat) : swapIdx p (swapIdx p i) = i := by
  have e1 : swapIdx p p = p + 1 := by simp only [swapIdx, ↓reduceIte]
  have e2 : swapIdx p (p + 1) = p := by
    have hne : ¬ (p + 1 = p) := by omega
    simp only [swapIdx, hne, ↓reduceIte]
  by_cases h1 : i = p
  · rw [h1, e1, e2]
  · by_cases h2 : i = p + 1
    · rw [h2, e2, e1]
    · have e3 : swapIdx p i = i := by
        simp only [swapIdx]
        rw [if_neg h1, if_neg h2]
      rw [e3, e3]

/-- The swap index preserves a strict inequality away from the swapped pair. -/
theorem swapIdx_lt {p a b : Nat} (h : a < b) (hpair : ¬ (a = p ∧ b = p + 1)) :
    swapIdx p a < swapIdx p b := by
  by_cases ha1 : a = p
  · by_cases hb1 : b = p
    · omega
    · by_cases hb2 : b = p + 1
      · exact absurd ⟨ha1, hb2⟩ hpair
      · simp only [swapIdx]
        rw [if_pos ha1, if_neg hb1, if_neg hb2]
        omega
  · by_cases ha2 : a = p + 1
    · by_cases hb1 : b = p
      · simp only [swapIdx]
        rw [if_neg ha1, if_pos ha2, if_pos hb1]
        omega
      · by_cases hb2 : b = p + 1
        · omega
        · simp only [swapIdx]
          rw [if_neg ha1, if_pos ha2, if_neg hb1, if_neg hb2]
          omega
    · by_cases hb1 : b = p
      · simp only [swapIdx]
        rw [if_neg ha1, if_neg ha2, if_pos hb1]
        omega
      · by_cases hb2 : b = p + 1
        · simp only [swapIdx]
          rw [if_neg ha1, if_neg ha2, if_neg hb1, if_pos hb2]
          omega
        · simp only [swapIdx]
          rw [if_neg ha1, if_neg ha2, if_neg hb1, if_neg hb2]
          exact h

end Gabbro.Core.Goal.M1
