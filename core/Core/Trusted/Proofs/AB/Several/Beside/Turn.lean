module

public import Core.Trusted.Proofs.AB.Several.Beside.Locks
public import Core.Trusted.Proofs.Solo.Walk

/-
  The guards of A for a lock, from the runtime of B (`Locks.turn`, `Locks.idle`): where B lets a context acquire a lock
  the lock is free in A and the context holds the ticket served next, and where B lets it wait it holds no ticket.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {x : Execution} {k₀ n : Nat} {lk : Nat → Option (Ctx × Nat)} {tk : Ctx → Nat → Option Nat} {sv nx : Nat → Nat}

/-- The machine does not crash from event `k` on and before event `n`. -/
def Execution.Up (x : Execution) (k n : Nat) : Prop :=
  ∀ i, k ≤ i → i < n → ¬ (x.event i = some .crash ∨ x.event i = some .crashWarm)

theorem Execution.Up.none (h : x.Up k₀ n) (hw : x.WellFormed) {i j : Nat} (h1 : k₀ ≤ i) (h2 : j ≤ n) :
    ¬ x.CrashBetween i j := fun ⟨k, h3, h4, h5⟩ =>
  h k (Nat.le_trans h1 (Nat.le_of_lt (hw.hbForward _ _ h4))) (Nat.lt_of_lt_of_le (hw.hbForward _ _ h5) h2) h3

/-- A context that waits for a lock holds no ticket for it. -/
theorem Locks.idle (L : Locks x k₀ n lk tk sv nx) (hw : x.WellFormed) (hr : Runtime x) (hu : x.Up k₀ n) {c l : Nat}
    (he : x.event n = some (.lockWait c l)) : tk c l = none := by
  cases h : tk c l with
  | none => rfl
  | some t =>
    obtain ⟨⟨w, h1, h2, h3⟩, -⟩ := L.ticket c l t h
    rcases hr.waitOnce w n c l h2 he (hw.hbSame h2 he rfl rfl rfl h1.2) with h4 | ⟨a, r, h4, h5, h6⟩
    · exact absurd h4 (hu.none hw h1.1 (Nat.le_refl _))
    · exact absurd h4 ((h3 a (hw.hbForward _ _ h5) (hw.hbForward _ _ h6)).2 r)

/-- The wait before an acquisition still stands: it comes after the last crash, which is over before event `k₀`. -/
theorem Execution.WellFormed.stands (hw : x.WellFormed) (hr : Runtime x) (hu : x.Up k₀ n)
    (h0 : ∀ i, i < k₀ → x.CrashBetween i n ∨ ∃ e, x.event i = some e ∧ e.ofHw = true) {c l r : Nat}
    (he : x.event n = some (.lockAcquire c l r)) : ∃ w, x.Waits k₀ c l w n := by
  obtain ⟨w, h1, h2, h9, h3⟩ := hr.waitBeforeAcquire n c l r he
  have hk : k₀ ≤ w := Nat.le_of_not_lt fun h => by
    rcases h0 w h with h4 | ⟨e, h4, h5⟩
    · exact h9 h4
    · cases h1.symm.trans h4
      cases h5
  refine ⟨w, ⟨hk, hw.hbForward _ _ h2⟩, h1, fun k h4 h5 => ⟨fun h => ?_, fun r' h => ?_⟩⟩
  · rcases hr.waitOnce w k c l h1 h (hw.hbSame h1 h rfl rfl rfl h4) with h6 | ⟨a, r', h6, h7, h8⟩
    · exact absurd h6 (hu.none hw hk (Nat.le_of_lt h5))
    · exact h3 a r' h6 h7 (hw.hbSame h6 he rfl rfl rfl (Nat.lt_trans (hw.hbForward _ _ h8) h5))
  · exact h3 k r' h (hw.hbSame h1 h rfl rfl rfl h4) (hw.hbSame h he rfl rfl rfl h5)

/-- Where B lets a context acquire a lock, the lock is free and it is the turn of the context. -/
theorem Locks.turn (L : Locks x k₀ n lk tk sv nx) (hw : x.WellFormed) (hr : Runtime x) (hu : x.Up k₀ n)
    (h0 : ∀ i, i < k₀ → x.CrashBetween i n ∨ ∃ e, x.event i = some e ∧ e.ofHw = true) {c l r : Nat}
    (he : x.event n = some (.lockAcquire c l r)) : lk l = none ∧ tk c l = some (sv l) := by
  constructor
  · cases h : lk l with
    | none => rfl
    | some p =>
      obtain ⟨c', r'⟩ := p
      obtain ⟨a, h1, h2, h3⟩ := L.held l c' r' h
      rcases hr.lockExclusive a n c' c l r' r h2 he (Nat.ne_of_lt h1.2) with ⟨t, h4, h5, h6⟩ | ⟨t, _, h5, h6⟩ | h4 | h4
      · exact absurd h4 (h3 t (hw.hbForward _ _ h5) (hw.hbForward _ _ h6))
      · exact absurd (Nat.lt_trans (hw.hbForward _ _ h5) (hw.hbForward _ _ h6)) (Nat.not_lt.mpr (Nat.le_of_lt h1.2))
      · exact absurd h4 (hu.none hw h1.1 (Nat.le_refl _))
      · obtain ⟨k, -, h5, h6⟩ := h4
        exact absurd (Nat.lt_trans (hw.hbForward _ _ h5) (hw.hbForward _ _ h6)) (Nat.not_lt.mpr (Nat.le_of_lt h1.2))
  · obtain ⟨w, h1⟩ := hw.stands hr hu h0 he
    obtain ⟨t, h2⟩ := L.waits c l w h1
    obtain ⟨-, h3, h4⟩ := L.ticket c l t h2
    rcases Nat.lt_or_eq_of_le h3 with h5 | h5
    swap
    · rw [h5]; exact h2
    -- the holder of the served ticket waited earlier, so B gives it the lock before
    obtain ⟨c₁, h6⟩ := L.full l (sv l) (Nat.le_refl _) (Nat.lt_trans h5 h4)
    obtain ⟨⟨w₁, h7⟩, -⟩ := L.ticket c₁ l _ h6
    have hc : c₁ ≠ c := fun h => by
      rw [h, h2] at h6
      cases h6
      exact Nat.lt_irrefl _ h5
    have h8 : w₁ < w := by
      rcases Nat.lt_trichotomy w₁ w with h8 | rfl | h8
      · exact h8
      · cases h7.2.1.symm.trans h1.2.1
        exact absurd rfl hc
      · exact absurd (L.order _ _ _ _ _ _ _ h2 h6 h1 h7 h8) (Nat.not_lt.mpr h3)
    have h9 : Hb x w₁ w := (hr.waitsOrdered w₁ w _ _ l h7.2.1 h1.2.1 (Nat.ne_of_lt h8)).resolve_right fun h =>
      absurd (hw.hbForward _ _ h) (Nat.not_lt.mpr (Nat.le_of_lt h8))
    obtain ⟨a, r₁, g1, g2, g3⟩ := hr.lockFifo w₁ w n c₁ c l r h7.2.1 h1.2.1 hc h9 he
      (hw.hbSame h1.2.1 he rfl rfl rfl h1.1.2) (hu.none hw h7.1.1 (Nat.le_refl _))
    exact absurd g1 ((h7.2.2 a (hw.hbForward _ _ g2) (hw.hbForward _ _ g3)).2 r₁)

end Gabbro.Core.Axiomatic
