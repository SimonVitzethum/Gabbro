module

public import Core.Trusted.Proofs.Solo.Next.Snoc
public import Core.Trusted.Proofs.Runs.Flow.Same.Events

/-
  How often the program context worked in a stretch of an execution of B (`Execution.work`): its instructions, their
  ticks and their touches.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

/-- Event `i` is an instruction of the program context, its tick or its touch. -/
def Execution.Works (x : Execution) (i : Nat) : Prop :=
  ∃ e, x.event i = some e ∧ e.ctx = 0 ∧ (e.acts = true ∨ ∃ cell w, e = .touch 0 cell w)

theorem Execution.Works.of {x : Execution} {i : Nat} (h : x.Works i) : ∃ e, x.event i = some e ∧ e.Of 0 := by
  obtain ⟨e, h1, h2, h3⟩ := h
  refine ⟨e, h1, .inl ⟨h2, ?_⟩⟩
  rcases h3 with h3 | ⟨_, _, rfl⟩
  · cases e <;> first | rfl | cases h3
  · rfl

open Classical in
/-- How much of it the context did from `z` below `n`. -/
noncomputable def Execution.work (x : Execution) (z : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => x.work z n + if z ≤ n ∧ x.Works n then 1 else 0

variable {x : Execution} {z n m : Nat}

theorem work_succ_le : x.work z (n + 1) ≤ x.work z n + 1 := by
  rw [Execution.work]
  split
  · exact Nat.le_refl _
  · exact Nat.le_succ _

theorem work_succ (hz : z ≤ n) (h : x.Works n) : x.work z (n + 1) = x.work z n + 1 := by
  rw [Execution.work, if_pos ⟨hz, h⟩]

theorem work_rest (h : ¬ x.Works n) : x.work z (n + 1) = x.work z n := by
  rw [Execution.work, if_neg fun h' => h h'.2]
  rfl

theorem work_idle (hn : n ≤ m) (h : ∀ k, n ≤ k → k < m → ¬ x.Works k) : x.work z m = x.work z n := by
  induction m with
  | zero => cases Nat.le_zero.mp hn; rfl
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le hn with h1 | rfl
    · have h1 := Nat.le_of_lt_succ h1
      rw [work_rest (h m h1 (Nat.lt_succ_self m)), ih h1 fun k h2 h3 => h k h2 (Nat.lt_succ_of_lt h3)]
    · rfl

theorem work_before (hn : n ≤ z) : x.work z n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Execution.work, if_neg fun h => Nat.not_lt.mpr h.1 hn, ih (Nat.le_of_succ_le hn)]

theorem work_mono {z' : Nat} (h : z ≤ z') : x.work z' n ≤ x.work z n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [Execution.work, Execution.work]
    refine Nat.add_le_add ih ?_
    split
    · rename_i h1
      rw [if_pos ⟨Nat.le_trans h h1.1, h1.2⟩]
    · exact Nat.zero_le _

theorem work_same {y : Execution} (h : ∀ k, k < n → y.event k = x.event k) : y.work z n = x.work z n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : y.Works n = x.Works n := by
      unfold Execution.Works
      rw [h n (Nat.lt_succ_self n)]
    rw [Execution.work, Execution.work, ih fun k hk => h k (Nat.lt_succ_of_lt hk)]
    by_cases hz : z ≤ n ∧ x.Works n
    · rw [if_pos hz, if_pos ⟨hz.1, h1.mpr hz.2⟩]
    · rw [if_neg hz, if_neg fun hy => hz ⟨hy.1, h1.mp hy.2⟩]

end Gabbro.Core.Axiomatic
