module

public import Core.Trusted.Proofs.AB.Several.Next.Base
public import Core.Trusted.Proofs.Runs.Flow.Same.Steps

/-
  How often a context worked in a stretch of an execution of B (`Execution.toil`): its instructions, their ticks and
  their touches.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- Event `i` is an instruction of the context `c`, its tick or its touch. -/
def Execution.Toils (x : Execution) (c : Ctx) (i : Nat) : Prop :=
  ∃ e, x.event i = some e ∧ e.ctx = c ∧ (e.acts = true ∨ ∃ cell w, e = .touch c cell w)

theorem Execution.Toils.of {x : Execution} {c : Ctx} {i : Nat} (h : x.Toils c i) :
    ∃ e, x.event i = some e ∧ e.Of c := by
  obtain ⟨e, h1, h2, h3⟩ := h
  refine ⟨e, h1, .inl ⟨h2, ?_⟩⟩
  rcases h3 with h3 | ⟨_, _, rfl⟩
  · cases e <;> first | rfl | cases h3
  · rfl

theorem not_toils {x : Execution} {c : Ctx} {i : Nat} {e : Ev} (he : x.event i = some e) (h1 : e.acts = false)
    (h2 : ∀ d a w, e ≠ .touch d a w) : ¬ x.Toils c i := by
  rintro ⟨e', h, -, h3 | ⟨a, w, rfl⟩⟩
  · cases he.symm.trans h
    cases h1.symm.trans h3
  · exact h2 _ _ _ (Option.some.inj (he.symm.trans h))

/-- An event a context adds is its work. -/
theorem Ev.AddsOf.toils {c : Ctx} {e : Ev} (h : e.AddsOf c) :
    e.ctx = c ∧ (e.acts = true ∨ ∃ cell w, e = .touch c cell w) := by
  refine ⟨h.ctx_eq.1, ?_⟩
  cases e <;> first | exact .inl rfl | exact h.elim | (cases h; exact .inr ⟨_, _, rfl⟩)

open Classical in
/-- How often the context `c` worked from `z` on and below `n`. -/
noncomputable def Execution.toil (x : Execution) (c : Ctx) (z : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => x.toil c z n + if z ≤ n ∧ x.Toils c n then 1 else 0

variable {x : Execution} {c : Ctx} {z n m : Nat}

theorem toil_succ_le : x.toil c z (n + 1) ≤ x.toil c z n + 1 := by
  rw [Execution.toil]
  split
  · exact Nat.le_refl _
  · exact Nat.le_succ _

theorem toil_succ (hz : z ≤ n) (h : x.Toils c n) : x.toil c z (n + 1) = x.toil c z n + 1 := by
  rw [Execution.toil, if_pos ⟨hz, h⟩]

theorem toil_rest (h : ¬ x.Toils c n) : x.toil c z (n + 1) = x.toil c z n := by
  rw [Execution.toil, if_neg fun h' => h h'.2]
  rfl

theorem toil_before (hn : n ≤ z) : x.toil c z n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Execution.toil, if_neg fun h => Nat.not_lt.mpr h.1 hn, ih (Nat.le_of_succ_le hn)]

theorem toil_grows : ∀ k, x.toil c z n ≤ x.toil c z (n + k)
  | 0 => Nat.le_refl _
  | k + 1 => Nat.le_trans (toil_grows k) (Nat.le_add_right _ _)

theorem toil_mono {z' : Nat} (h : z ≤ z') : x.toil c z' n ≤ x.toil c z n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [Execution.toil, Execution.toil]
    refine Nat.add_le_add ih ?_
    split
    · rename_i h1
      rw [if_pos ⟨Nat.le_trans h h1.1, h1.2⟩]
    · exact Nat.zero_le _

theorem toil_same {y : Execution} (h : ∀ k, k < n → y.event k = x.event k) : y.toil c z n = x.toil c z n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : y.Toils c n = x.Toils c n := by
      unfold Execution.Toils
      rw [h n (Nat.lt_succ_self n)]
    rw [Execution.toil, Execution.toil, ih fun k hk => h k (Nat.lt_succ_of_lt hk)]
    by_cases hz : z ≤ n ∧ x.Toils c n
    · rw [if_pos hz, if_pos ⟨hz.1, h1.mpr hz.2⟩]
    · rw [if_neg hz, if_neg fun hy => hz ⟨hy.1, h1.mp hy.2⟩]

/-- The events a pending instruction still owes: its tick and its touch. -/
def dueEvents : Option Pending → Nat
  | none => 0
  | some p => if p.ticked then 1 else 2

theorem due_le (o : Option Pending) : dueEvents o ≤ 2 := by
  cases o with
  | none => exact Nat.zero_le _
  | some p =>
    rw [dueEvents]
    split
    · exact Nat.le_succ _
    · exact Nat.le_refl _

/-- The step is the tick or the touch of an instruction of the context `c` on A. -/
def _root_.Gabbro.Core.Ref.Step.paceOf (c : Ctx) : Step → Bool
  | .tick c' .. | .touch c' .. => c' == c
  | _ => false

theorem _root_.Gabbro.Core.Ref.Step.Paces.of {st : Step} (h : st.Paces) (hc : st.ctx = c) : st.paceOf c = true := by
  cases st <;> first | exact h.elim | exact beq_iff_eq.mpr hc

theorem paces_le (run l : Run) (c : Ctx) : run.countP (·.paceOf c) ≤ (run ++ l).countP (·.paceOf c) := by
  rw [List.countP_append]
  exact Nat.le_add_right _ _

/-- What the context worked in B since event `k`, with what it still owes, is at most twice the ticks and touches of
    its instructions in the run beside. -/
def Paced (x : Execution) (c : Ctx) (k n : Nat) (run : Run) : ThreadStage → Prop
  | .run t => x.toil c k n + dueEvents t.owed ≤ 2 * run.countP (·.paceOf c)
  | .over .. => True

theorem Paced.pass {k : Nat} {run : Run} {s : ThreadStage} (h : Paced x c k n run s) (hn : ¬ x.Toils c n) (l : Run) :
    Paced x c k (n + 1) (run ++ l) s := by
  cases s with
  | run t =>
    rw [Paced, toil_rest hn]
    exact Nat.le_trans h (Nat.mul_le_mul_left 2 (paces_le run l c))
  | over => trivial

/-- An instruction makes one event, its tick and its touch in B, and a tick and a touch on A. -/
theorem Paced.act {k : Nat} {run run' : Run} {t t' : TCtl} (h : Paced x c k n run (.run t))
    (h1 : run.countP (·.paceOf c) + 2 ≤ run'.countP (·.paceOf c)) : Paced x c k (n + 1) run' (.run t') := by
  have h2 : x.toil c k (n + 1) ≤ x.toil c k n + 1 := toil_succ_le
  have h3 := due_le t'.owed
  replace h : x.toil c k n + dueEvents t.owed ≤ 2 * run.countP (·.paceOf c) := h
  show x.toil c k (n + 1) + dueEvents t'.owed ≤ 2 * run'.countP (·.paceOf c)
  exact Nat.le_trans (Nat.add_le_add h2 h3) (Nat.le_trans (Nat.le_succ_of_le (Nat.add_le_add_right
    (Nat.le_trans (Nat.le_add_right _ _) h) 3)) (Nat.mul_le_mul_left 2 h1))

/-- The tick and the touch an instruction owes are paid. -/
theorem Paced.paid {k : Nat} {run : Run} {t t' : TCtl} (h : Paced x c k n run (.run t))
    (h1 : dueEvents t'.owed + 1 ≤ dueEvents t.owed) : Paced x c k (n + 1) run (.run t') := by
  have h2 : x.toil c k (n + 1) ≤ x.toil c k n + 1 := toil_succ_le
  replace h : x.toil c k n + dueEvents t.owed ≤ 2 * run.countP (·.paceOf c) := h
  show x.toil c k (n + 1) + dueEvents t'.owed ≤ 2 * run.countP (·.paceOf c)
  refine Nat.le_trans (Nat.add_le_add_right h2 _) (Nat.le_trans ?_ h)
  rw [Nat.add_assoc, Nat.add_comm 1]
  exact Nat.add_le_add_left h1 _

end Gabbro.Core.Axiomatic
