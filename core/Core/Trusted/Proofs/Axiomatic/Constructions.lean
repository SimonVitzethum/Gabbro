module

public import Core.Trusted.Axiomatic

/-
  Small executions of machine B used to show that its guarantees are not decoration. The empty execution
  is well formed and satisfies every guarantee vacuously. An execution with a single access to a cell
  that was never allocated is well formed but violates spatial safety: spatial safety is a real
  requirement and is not implied by well-formedness.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

def emptyEx : Execution :=
  { size := 0, event := fun _ => none, po := fun _ _ => False, handoff := fun _ _ => False,
    domain0 := fun _ => 0, members := fun _ => [] }

theorem emptyEx_noHb (a b : Nat) : ¬ Hb emptyEx a b := by
  intro hb
  induction hb with
  | po h => exact h
  | sw h => simp [Gabbro.Core.Axiomatic.Sw, emptyEx] at h
  | trans _ _ ih1 _ => exact ih1

theorem emptyEx_wf : emptyEx.WellFormed := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; simp [emptyEx]
  · intro i j e1 e2 h; exact h.elim
  · intro i h; exact h
  · intro i j k h; exact h.elim
  · intro i j e1 e2 hne h1; simp [emptyEx] at h1
  · intro i j h; exact h.elim
  · intro i; exact emptyEx_noHb i i


def oneAccess : Execution :=
  { size := 1, event := fun i => if i = 0 then some (Ev.access ⟨0, 0, true, 0⟩ ⟨0, .read, 0, .na, 0, none⟩ none 0) else none,
    po := fun _ _ => False, handoff := fun _ _ => False, domain0 := fun _ => 0, members := fun _ => [] }

theorem oneAccess_noHb (a b : Nat) : ¬ Hb oneAccess a b := by
  intro hb
  induction hb with
  | po h => exact h
  | sw h =>
    rcases h with ⟨h1, e1, a1, d1, h2, e2, a2, d2, hi, hj, hw, _⟩ | h | ⟨c, c', d, e, hi, _⟩ | ⟨c, c', hi, _⟩ | ⟨c, c', m, q, hi, _⟩
    · simp [oneAccess] at hi
      obtain ⟨_, _, rfl, _⟩ := hi
      simp [AccessKind.writes] at hw
    · exact h
    · simp [oneAccess] at hi
    · simp [oneAccess] at hi
    · simp [oneAccess] at hi
  | trans _ _ ih1 _ => exact ih1

theorem oneAccess_independent_spatial : ∃ x : Execution, x.WellFormed ∧ ¬ Spatial x := by
  refine ⟨oneAccess, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      by_cases h : i = 0 <;> simp [oneAccess, h]
    · intro i j e1 e2 h; exact h.elim
    · intro i h; exact h
    · intro i j k h; exact h.elim
    · intro i j e1 e2 hne h1 h2 h3
      by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp_all [oneAccess]
    · intro i j h; exact h.elim
    · intro i; exact oneAccess_noHb i i
  · intro h
    obtain ⟨_, n, size, owner, label, kind, purpose, hc, _⟩ := h 0 ⟨0, 0, true, 0⟩ ⟨0, .read, 0, .na, 0, none⟩ none 0 (by simp [oneAccess])
    obtain ⟨c, dur, hn⟩ := hc
    by_cases hn0 : n = 0
    · subst hn0; simp [oneAccess] at hn
    · simp [oneAccess, hn0] at hn

end Gabbro.Core.Axiomatic
