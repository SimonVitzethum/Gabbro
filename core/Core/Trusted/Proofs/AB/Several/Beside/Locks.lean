module

public import Core.Trusted.Proofs.AB.Several.Beside.Track

/-
  Locks and tickets of A beside an execution of B with several contexts (`Locks`): who holds a lock, who waits for it
  and in which order, read off the events before an index. B states mutual exclusion and the order of the waiters over
  happens-before alone; `Locks.turn` turns that into the guard of A: the lock is free and it is the turn of the context
  that acquires it.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The wait of `c` for the lock `l` at `w`, from event `k` on, still stands before event `n`: `c` neither waited again
    nor got the lock. -/
def Execution.Waits (x : Execution) (k c l w n : Nat) : Prop :=
  (k ≤ w ∧ w < n) ∧ x.event w = some (.lockWait c l) ∧
    ∀ i, w < i → i < n → x.event i ≠ some (.lockWait c l) ∧ ∀ r, x.event i ≠ some (.lockAcquire c l r)

/-- The locks `lk`, the tickets `tk` with the served ticket `sv` and the next one `nx` stand as the events of `x` from
    `k` on and before `n` left them. -/
structure Locks (x : Execution) (k n : Nat) (lk : Nat → Option (Ctx × Nat)) (tk : Ctx → Nat → Option Nat)
    (sv nx : Nat → Nat) : Prop where
  held : ∀ l c r, lk l = some (c, r) → ∃ a, (k ≤ a ∧ a < n) ∧ x.event a = some (.lockAcquire c l r) ∧
    ∀ i, a < i → i < n → x.event i ≠ some (.lockRelease c l)
  ticket : ∀ c l t, tk c l = some t → (∃ w, x.Waits k c l w n) ∧ sv l ≤ t ∧ t < nx l
  waits : ∀ c l w, x.Waits k c l w n → ∃ t, tk c l = some t
  order : ∀ c c' l t t' w w', tk c l = some t → tk c' l = some t' → x.Waits k c l w n → x.Waits k c' l w' n → w < w' →
    t < t'
  full : ∀ l t, sv l ≤ t → t < nx l → ∃ c, tk c l = some t
  served : ∀ l, sv l ≤ nx l
  taken : ∀ a c l r, k ≤ a → a < n → x.event a = some (.lockAcquire c l r) →
    (∀ i, a < i → i < n → x.event i ≠ some (.lockRelease c l)) → lk l = some (c, r)

variable {x : Execution} {k₀ n : Nat} {lk : Nat → Option (Ctx × Nat)} {tk : Ctx → Nat → Option Nat} {sv nx : Nat → Nat}

theorem Locks.start (x : Execution) (k : Nat) (nx : Nat → Nat) : Locks x k k (fun _ => none) (fun _ _ => none)
    nx nx where
  held _ _ _ h := by cases h
  ticket _ _ _ h := by cases h
  waits _ _ _ h := absurd h.1.2 (Nat.not_lt.mpr h.1.1)
  order _ _ _ _ _ _ _ h := by cases h
  full _ _ h h' := absurd h' (Nat.not_lt.mpr h)
  served _ := Nat.le_refl _
  taken _ _ _ _ h h' := absurd h' (Nat.not_lt.mpr h)

/-- A wait stands on over an event that is no wait and no acquisition of the same context and lock. -/
theorem Execution.waits_succ {e : Ev} (he : x.event n = some e) {c l w : Nat} (h1 : e ≠ .lockWait c l)
    (h2 : ∀ r, e ≠ .lockAcquire c l r) : x.Waits k₀ c l w (n + 1) ↔ x.Waits k₀ c l w n := by
  constructor
  · rintro ⟨h3, h4, h5⟩
    refine ⟨⟨h3.1, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h3.2) fun h => ?_⟩, h4, fun k h6 h7 =>
        h5 k h6 (Nat.lt_succ_of_lt h7)⟩
    subst h
    exact h1 (Option.some.inj (he.symm.trans h4))
  · rintro ⟨h3, h4, h5⟩
    refine ⟨⟨h3.1, Nat.lt_succ_of_lt h3.2⟩, h4, fun k h6 h7 => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp h7 with h8 | rfl
    · exact h5 k h6 h8
    · rw [he]
      exact ⟨fun h => h1 (Option.some.inj h), fun r h => h2 r (Option.some.inj h)⟩

/-- One wait stands at a time. -/
theorem Execution.Waits.same {c l w w' : Nat} (h : x.Waits k₀ c l w n) (h' : x.Waits k₀ c l w' n) : w = w' := by
  rcases Nat.lt_trichotomy w w' with h1 | h1 | h1
  · exact absurd h'.2.1 (h.2.2 w' h1 h'.1.2).1
  · exact h1
  · exact absurd h.2.1 (h'.2.2 w h1 h.1.2).1

/-- A ticket has one holder. -/
theorem Locks.unique (L : Locks x k₀ n lk tk sv nx) {c c' l t : Nat} (h : tk c l = some t) (h' : tk c' l = some t) :
    c = c' := by
  obtain ⟨⟨w, h1⟩, -⟩ := L.ticket c l t h
  obtain ⟨⟨w', h2⟩, -⟩ := L.ticket c' l t h'
  rcases Nat.lt_trichotomy w w' with h3 | rfl | h3
  · exact absurd (L.order _ _ _ _ _ _ _ h h' h1 h2 h3) (Nat.lt_irrefl _)
  · cases h1.2.1.symm.trans h2.2.1
    rfl
  · exact absurd (L.order _ _ _ _ _ _ _ h' h h2 h1 h3) (Nat.lt_irrefl _)

theorem before_last {a n : Nat} (h : a < n + 1) (h' : n ≠ a) : a < n :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) fun h => h' h.symm

/-- An event that is no step of a lock. -/
theorem Locks.keep (L : Locks x k₀ n lk tk sv nx) {e : Ev} (he : x.event n = some e) (h1 : ∀ c l, e ≠ .lockWait c l)
    (h2 : ∀ c l r, e ≠ .lockAcquire c l r) (h3 : ∀ c l, e ≠ .lockRelease c l) : Locks x k₀ (n + 1) lk tk sv nx := by
  have hw : ∀ c l w, x.Waits k₀ c l w (n + 1) ↔ x.Waits k₀ c l w n := fun c l w => x.waits_succ he (h1 c l) (h2 c l)
  refine ⟨fun l c r h => ?_, fun c l t h => ?_, fun c l w h => L.waits c l w ((hw _ _ _).mp h),
    fun c c' l t t' w w' h h' h4 h5 => L.order c c' l t t' w w' h h' ((hw _ _ _).mp h4) ((hw _ _ _).mp h5), L.full,
    L.served, fun a c l r h h' h4 h5 => ?_⟩
  · obtain ⟨a, h4, h5, h6⟩ := L.held l c r h
    refine ⟨a, ⟨h4.1, Nat.lt_succ_of_lt h4.2⟩, h5, fun k h7 h8 => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp h8 with h9 | rfl
    · exact h6 k h7 h9
    · rw [he]
      exact fun h => h3 c l (Option.some.inj h)
  · obtain ⟨⟨w, h4⟩, h5⟩ := L.ticket c l t h
    exact ⟨⟨w, (hw _ _ _).mpr h4⟩, h5⟩
  · exact L.taken a c l r h (before_last h' fun h6 => h2 c l r (Option.some.inj (he.symm.trans (h6 ▸ h4)))) h4
      fun i h6 h7 => h5 i h6 (Nat.lt_succ_of_lt h7)

/-- A context draws the next ticket. -/
theorem Locks.wait (L : Locks x k₀ n lk tk sv nx) (hk : k₀ ≤ n) {c l : Nat} (he : x.event n = some (.lockWait c l))
    (h0 : tk c l = none) :
    Locks x k₀ (n + 1) lk (upd tk c (upd (tk c) l (some (nx l)))) sv (upd nx l (nx l + 1)) := by
  have ht : ∀ c' l', upd tk c (upd (tk c) l (some (nx l))) c' l' =
      if c' = c ∧ l' = l then some (nx l) else tk c' l' := by
    intro c' l'
    unfold upd
    by_cases h1 : c' = c
    · subst h1
      by_cases h2 : l' = l
      · rw [if_pos rfl, if_pos h2, if_pos ⟨rfl, h2⟩]
      · rw [if_pos rfl, if_neg h2, if_neg fun h => h2 h.2]
    · rw [if_neg h1, if_neg fun h => h1 h.1]
  have hn : ∀ l', upd nx l (nx l + 1) l' = if l' = l then nx l + 1 else nx l' := fun _ => rfl
  have hw : ∀ c' l' w, ¬ (c' = c ∧ l' = l) → (x.Waits k₀ c' l' w (n + 1) ↔ x.Waits k₀ c' l' w n) := fun c' l' w h =>
    x.waits_succ he (fun h1 => by cases h1; exact h ⟨rfl, rfl⟩) fun r h1 => by cases h1
  have hw0 : x.Waits k₀ c l n (n + 1) := ⟨⟨hk, Nat.lt_succ_self n⟩, he, fun k h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩
  refine ⟨fun l' c' r h => ?_, fun c' l' t h => ?_, fun c' l' w h => ?_, fun c1 c2 l' t t' w w' h h' h1 h2 h3 => ?_,
    fun l' t h1 h2 => ?_, fun l' => ?_, fun a c' l' r h h' h4 h5 => ?_⟩
  · obtain ⟨a, h4, h5, h6⟩ := L.held l' c' r h
    refine ⟨a, ⟨h4.1, Nat.lt_succ_of_lt h4.2⟩, h5, fun k h7 h8 => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp h8 with h9 | rfl
    · exact h6 k h7 h9
    · rw [he]
      exact fun h => by cases h
  · rw [ht] at h
    rw [hn]
    split at h
    · rename_i h1
      obtain ⟨rfl, rfl⟩ := h1
      cases h
      rw [if_pos rfl]
      exact ⟨⟨n, hw0⟩, L.served _, Nat.lt_succ_self _⟩
    · rename_i h1
      obtain ⟨⟨w, h4⟩, h5, h6⟩ := L.ticket c' l' t h
      refine ⟨⟨w, (hw _ _ _ h1).mpr h4⟩, h5, ?_⟩
      split
      · rename_i h7
        subst h7
        exact Nat.lt_succ_of_lt h6
      · exact h6
  · by_cases h1 : c' = c ∧ l' = l
    · exact ⟨nx l, by rw [ht, if_pos h1]⟩
    · rw [ht, if_neg h1]
      exact L.waits c' l' w ((hw _ _ _ h1).mp h)
  · rw [ht] at h h'
    split at h
    · rename_i h4
      obtain ⟨rfl, rfl⟩ := h4
      cases h1.same hw0
      exact absurd h3 (Nat.not_lt.mpr (Nat.le_of_lt_succ h2.1.2))
    · rename_i h4
      split at h'
      · rename_i h5
        obtain ⟨rfl, rfl⟩ := h5
        cases h'
        exact (L.ticket _ _ _ h).2.2
      · rename_i h5
        exact L.order c1 c2 l' t t' w w' h h' ((hw _ _ _ h4).mp h1) ((hw _ _ _ h5).mp h2) h3
  · rw [hn] at h2
    split at h2
    · rename_i h3
      subst h3
      rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h3 | rfl
      · obtain ⟨c', h4⟩ := L.full l' t h1 h3
        refine ⟨c', ?_⟩
        rw [ht, if_neg fun h => ?_]
        · exact h4
        · rw [h.1, h0] at h4
          cases h4
      · exact ⟨c, by rw [ht, if_pos ⟨rfl, rfl⟩]⟩
    · rename_i h3
      obtain ⟨c', h4⟩ := L.full l' t h1 h2
      exact ⟨c', by rw [ht, if_neg fun h => h3 h.2]; exact h4⟩
  · rw [hn]
    split
    · rename_i h1
      subst h1
      exact Nat.le_succ_of_le (L.served _)
    · exact L.served l'
  · exact L.taken a c' l' r h (before_last h' fun h6 => by cases he.symm.trans (h6 ▸ h4)) h4
      fun i h6 h7 => h5 i h6 (Nat.lt_succ_of_lt h7)

/-- A context whose turn it is takes the lock. -/
theorem Locks.acquire (L : Locks x k₀ n lk tk sv nx) (hk : k₀ ≤ n)
    {c l r : Nat} (he : x.event n = some (.lockAcquire c l r))
    (hl : lk l = none) (h0 : tk c l = some (sv l)) :
    Locks x k₀ (n + 1) (upd lk l (some (c, r))) (upd tk c (upd (tk c) l none)) (upd sv l (sv l + 1)) nx := by
  have ht : ∀ c' l', upd tk c (upd (tk c) l none) c' l' = if c' = c ∧ l' = l then none else tk c' l' := by
    intro c' l'
    unfold upd
    by_cases h1 : c' = c
    · subst h1
      by_cases h2 : l' = l
      · rw [if_pos rfl, if_pos h2, if_pos ⟨rfl, h2⟩]
      · rw [if_pos rfl, if_neg h2, if_neg fun h => h2 h.2]
    · rw [if_neg h1, if_neg fun h => h1 h.1]
  have hs : ∀ l', upd sv l (sv l + 1) l' = if l' = l then sv l + 1 else sv l' := fun _ => rfl
  have hw : ∀ c' l' w, ¬ (c' = c ∧ l' = l) → (x.Waits k₀ c' l' w (n + 1) ↔ x.Waits k₀ c' l' w n) := fun c' l' w h =>
    x.waits_succ he (fun h1 => by cases h1) fun r h1 => by cases h1; exact h ⟨rfl, rfl⟩
  have hw0 : ∀ w, ¬ x.Waits k₀ c l w (n + 1) := fun w h => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp h.1.2 with h1 | rfl
    · exact (h.2.2 n h1 (Nat.lt_succ_self n)).2 r he
    · cases he.symm.trans h.2.1
  refine ⟨fun l' c' r' h => ?_, fun c' l' t h => ?_, fun c' l' w h => ?_, fun c1 c2 l' t t' w w' h h' h1 h2 h3 => ?_,
    fun l' t h1 h2 => ?_, fun l' => ?_, fun a c' l' r' h h' h4 h5 => ?_⟩
  · change (if l' = l then some (c, r) else lk l') = _ at h
    split at h
    · rename_i h1
      subst h1
      cases h
      exact ⟨n, ⟨hk, Nat.lt_succ_self n⟩, he, fun k h2 h3 => absurd h3 (Nat.not_lt.mpr h2)⟩
    · obtain ⟨a, h4, h5, h6⟩ := L.held l' c' r' h
      refine ⟨a, ⟨h4.1, Nat.lt_succ_of_lt h4.2⟩, h5, fun k h7 h8 => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h8 with h9 | rfl
      · exact h6 k h7 h9
      · rw [he]
        exact fun h => by cases h
  · rw [ht] at h
    split at h
    · cases h
    · rename_i h1
      obtain ⟨⟨w, h4⟩, h5, h6⟩ := L.ticket c' l' t h
      refine ⟨⟨w, (hw _ _ _ h1).mpr h4⟩, ?_, h6⟩
      rw [hs]
      split
      · rename_i h7
        subst h7
        refine Nat.lt_of_le_of_ne h5 fun h8 => h1 ⟨L.unique h (h8 ▸ h0), rfl⟩
      · exact h5
  · by_cases h1 : c' = c ∧ l' = l
    · obtain ⟨rfl, rfl⟩ := h1
      exact absurd h (hw0 w)
    · rw [ht, if_neg h1]
      exact L.waits c' l' w ((hw _ _ _ h1).mp h)
  · rw [ht] at h h'
    split at h
    · cases h
    · rename_i h4
      split at h'
      · cases h'
      · rename_i h5
        exact L.order c1 c2 l' t t' w w' h h' ((hw _ _ _ h4).mp h1) ((hw _ _ _ h5).mp h2) h3
  · rw [hs] at h1
    split at h1
    · rename_i h3
      subst h3
      obtain ⟨c', h4⟩ := L.full l' t (Nat.le_of_succ_le h1) h2
      refine ⟨c', ?_⟩
      rw [ht, if_neg fun h => ?_]
      · exact h4
      · rw [h.1, h0] at h4
        cases h4
        exact absurd h1 (Nat.not_succ_le_self _)
    · rename_i h3
      obtain ⟨c', h4⟩ := L.full l' t h1 h2
      exact ⟨c', by rw [ht, if_neg fun h => h3 h.2]; exact h4⟩
  · rw [hs]
    split
    · rename_i h1
      subst h1
      exact (L.ticket _ _ _ h0).2.2
    · exact L.served l'
  · show (if l' = l then some (c, r) else lk l') = _
    rcases Nat.lt_succ_iff_lt_or_eq.mp h' with h6 | rfl
    · have h7 := L.taken a c' l' r' h h6 h4 fun i h7 h8 => h5 i h7 (Nat.lt_succ_of_lt h8)
      rw [if_neg fun h8 => by rw [h8, hl] at h7; cases h7]
      exact h7
    · cases he.symm.trans h4
      exact if_pos rfl

/-- A release clears the lock where the releasing context holds it. -/
theorem Locks.release (L : Locks x k₀ n lk tk sv nx) {c l : Nat} (he : x.event n = some (.lockRelease c l)) :
    Locks x k₀ (n + 1) (fun l' => if l' = l ∧ (lk l).map Prod.fst = some c then none else lk l') tk sv nx := by
  have hw : ∀ c' l' w, x.Waits k₀ c' l' w (n + 1) ↔ x.Waits k₀ c' l' w n := fun c' l' w =>
    x.waits_succ he (fun h => by cases h) fun r h => by cases h
  refine ⟨fun l' c' r h => ?_, fun c l t h => ?_, fun c l w h => L.waits c l w ((hw _ _ _).mp h),
    fun c c' l t t' w w' h h' h4 h5 => L.order c c' l t t' w w' h h' ((hw _ _ _).mp h4) ((hw _ _ _).mp h5), L.full,
    L.served, fun a c' l' r h h' h4 h5 => ?_⟩
  · split at h
    · cases h
    · rename_i h1
      obtain ⟨a, h4, h5, h6⟩ := L.held l' c' r h
      refine ⟨a, ⟨h4.1, Nat.lt_succ_of_lt h4.2⟩, h5, fun k h7 h8 => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h8 with h9 | rfl
      · exact h6 k h7 h9
      · rw [he]
        intro h9
        cases h9
        exact h1 ⟨rfl, by rw [h]; rfl⟩
  · obtain ⟨⟨w, h4⟩, h5⟩ := L.ticket c l t h
    exact ⟨⟨w, (hw _ _ _).mpr h4⟩, h5⟩
  · have h6 : a < n := before_last h' fun h6 => by cases he.symm.trans (h6 ▸ h4)
    have h7 := L.taken a c' l' r h h6 h4 fun i h7 h8 => h5 i h7 (Nat.lt_succ_of_lt h8)
    show (if l' = l ∧ (lk l).map Prod.fst = some c then none else lk l') = _
    rw [if_neg fun h8 => ?_]
    · exact h7
    · obtain ⟨rfl, h8⟩ := h8
      rw [h7] at h8
      cases h8
      exact h5 n h6 (Nat.lt_succ_self n) he

end Gabbro.Core.Axiomatic
