module

public import Core.Lang.M0a.Proofs.Image.Several.Races

/-
  What the books of a run give for its locks: two holds of one lock are ordered (`Books.lockExclusive`), and its locks
  are taken in the order of their ranks and left by their holders (`Books.lockDiscipline`).
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

variable {tr : STrace} {img : SImage} {W : Sites} {B B' : Book} {G : Nat → Book} {b e i j k l m n p r t w : Nat}

/-- What is known of the locks before the step `n`: each take so far lies before a crash, or is that of the first in the
    queue, who still holds, or was left at a step before the last leave; and who holds a lock took it. -/
structure Taken (tr : STrace) (img : SImage) (W : Sites) (n : Nat) (B : Book) : Prop where
  took : ∀ i < n, ∀ k l r, tr.thread i = some k → tr.op img i = some (.acquire l r) → CrashBetween tr i n ∨
    ((B.ring l).held = true ∧ (B.ring l).shared = true ∧ ∃ m, (B.ring l).First k m) ∨
    ∃ t e, i < t ∧ t < n ∧ tr.thread t = some k ∧ tr.op img t = some (.release l) ∧ (B.ring l).left = some e ∧
      (t = e ∨ SHb tr img t e)
  holds : ∀ l k m, (B.ring l).shared = true → (B.ring l).held = true → (B.ring l).First k m →
    ∃ s, HoldsLock tr img k l n s (W.rank l)

theorem CrashBetween.mono (h : CrashBetween tr i n) : CrashBetween tr i (n + 1) :=
  let ⟨c, s, h1, h2, h3⟩ := h; ⟨c, s, h1, Nat.lt_succ_of_lt h2, h3⟩

theorem HoldsLock.mono (h : HoldsLock tr img k l n i r) (h1 : tr.op img n ≠ some (.release l))
    (h2 : ∀ s, tr[n]? ≠ some (s, .crash)) : HoldsLock tr img k l (n + 1) i r := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h
  refine ⟨Nat.lt_succ_of_lt a1, a2, a3, fun ⟨c, s, b1, b2, b3⟩ => ?_, fun t b1 b2 b3 => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp b2 with b2 | rfl
    · exact a4 ⟨c, s, b1, b2, b3⟩
    · exact h2 s b3
  · rcases Nat.lt_succ_iff_lt_or_eq.mp b2 with b2 | rfl
    · exact a5 t b1 b2 b3
    · exact h1

theorem turn_same {own : Nat → Option Nat} {pend : Nat → List Nat} {g : Ring} :
    (B.turn l g own pend).ring l = g := if_pos rfl

theorem turn_other {own : Nat → Option Nat} {pend : Nat → List Nat} {g : Ring} {l' : Nat} (h : l' ≠ l) :
    (B.turn l g own pend).ring l' = B.ring l' := if_neg h

theorem op_lt {o : SOpV} (h : tr.op img i = some o) : i < tr.length := by
  rcases Nat.lt_or_ge i tr.length with h1 | h1
  · exact h1
  · rw [STrace.op, List.getElem?_eq_none h1] at h
    cases h

/-- A step that takes no lock and leaves none, and keeps who holds and who is first. -/
theorem Taken.rest (h : Taken tr img W n B) (h1 : NoLock tr img n) (h2 : ∀ s, tr[n]? ≠ some (s, .crash))
    (h3 : ∀ l, (B.ring l).shared = true → (B'.ring l).shared = true)
    (h4 : ∀ l, (B'.ring l).held = (B.ring l).held ∧ (B'.ring l).left = (B.ring l).left)
    (h5 : ∀ l k m, (B.ring l).held = true → (B.ring l).shared = true → (B.ring l).First k m → (B'.ring l).First k m)
    (h6 : ∀ l k m, (B'.ring l).held = true → (B'.ring l).shared = true → (B'.ring l).First k m →
      (B.ring l).shared = true ∧ ∃ m', (B.ring l).First k m') :
    Taken tr img W (n + 1) B' := by
  refine ⟨fun i hi k l r hk ho => ?_, fun l k m a1 a2 a3 => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rcases h.took i hi k l r hk ho with a1 | ⟨a1, a2, m, a3⟩ | ⟨t, e, a1, a2, a3, a4, a5, a6⟩
      · exact .inl (CrashBetween.mono a1)
      · exact .inr (.inl ⟨(h4 l).1.trans a1, h3 l a2, m, h5 l k m a1 a2 a3⟩)
      · exact .inr (.inr ⟨t, e, a1, Nat.lt_succ_of_lt a2, a3, a4, (h4 l).2.trans a5, a6⟩)
    · exact absurd ho ((h1 l).1 r)
  · obtain ⟨b1, m', b2⟩ := h6 l k m a2 a1 a3
    obtain ⟨s, b3⟩ := h.holds l k m' b1 ((h4 l).1.symm.trans a2) b2
    exact ⟨s, HoldsLock.mono b3 (h1 l).2 h2⟩

theorem Taken.take (h : Taken tr img W n B) (h1 : tr.op img n = some (.acquire l (W.rank l)))
    (h2 : tr.thread n = some k) (h3 : (B.ring l).First k m) (h4 : (B.ring l).held = false)
    (h5 : (B.ring l).shared = true) {own : Nat → Option Nat} {pend : Nat → List Nat} :
    Taken tr img W (n + 1) (B.turn l { B.ring l with held := true } own pend) := by
  have hc : ∀ s, tr[n]? ≠ some (s, .crash) := fun s h6 => by
    rw [STrace.thread, h6] at h2
    cases h2
  have hr : ∀ l', tr.op img n ≠ some (.release l') := fun l' h6 => by cases h1.symm.trans h6
  refine ⟨fun i hi k' l' r hk ho => ?_, fun l' k' m' a1 a2 a3 => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rcases h.took i hi k' l' r hk ho with a1 | ⟨a1, a2, m', a3⟩ | ⟨t, e, a1, a2, a3, a4, a5, a6⟩
      · exact .inl (CrashBetween.mono a1)
      · have hll : l' ≠ l := fun hll => by
          rw [hll, h4] at a1
          cases a1
        exact .inr (.inl (by rw [turn_other hll]; exact ⟨a1, a2, m', a3⟩))
      · refine .inr (.inr ⟨t, e, a1, Nat.lt_succ_of_lt a2, a3, a4, ?_, a6⟩)
        by_cases hll : l' = l
        · subst hll
          rw [turn_same]
          exact a5
        · rw [turn_other hll]
          exact a5
    · cases h1.symm.trans ho
      cases h2.symm.trans hk
      exact .inr (.inl (by rw [turn_same]; exact ⟨rfl, h5, m, h3⟩))
  · by_cases hll : l' = l
    · subst hll
      rw [turn_same] at a3
      cases (first_one h3 a3).1
      exact ⟨n, Nat.lt_succ_self n, h2, h1, fun ⟨c, _, b1, b2, _⟩ => absurd b1 (Nat.not_lt.mpr (Nat.le_of_lt_succ b2)),
        fun t b1 b2 => absurd b1 (Nat.not_lt.mpr (Nat.le_of_lt_succ b2))⟩
    · rw [turn_other hll] at a1 a2 a3
      obtain ⟨s, b3⟩ := h.holds l' k' m' a1 a2 a3
      exact ⟨s, HoldsLock.mono b3 (hr l') hc⟩

theorem Taken.leave (h : Taken tr img W n B) (h1 : tr.op img n = some (.release l))
    (h2 : tr.thread n = some k) (h3 : (B.ring l).First k m) (h4 : ∀ e, (B.ring l).left = some e → SHb tr img e n)
    {own : Nat → Option Nat} {pend : Nat → List Nat} {q : List (Nat × Nat)} :
    Taken tr img W (n + 1) (B.turn l ⟨true, m, q, false, some n⟩ own pend) := by
  have hc : ∀ s, tr[n]? ≠ some (s, .crash) := fun s h6 => by
    rw [STrace.thread, h6] at h2
    cases h2
  refine ⟨fun i hi k' l' r hk ho => ?_, fun l' k' m' a1 a2 a3 => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rcases h.took i hi k' l' r hk ho with a1 | ⟨a1, a2, m', a3⟩ | ⟨t, e, a1, a2, a3, a4, a5, a6⟩
      · exact .inl (CrashBetween.mono a1)
      · by_cases hll : l' = l
        · subst hll
          cases (first_one h3 a3).1
          exact .inr (.inr ⟨n, n, hi, Nat.lt_succ_self n, h2, h1, by rw [turn_same], .inl rfl⟩)
        · exact .inr (.inl (by rw [turn_other hll]; exact ⟨a1, a2, m', a3⟩))
      · by_cases hll : l' = l
        · subst hll
          refine .inr (.inr ⟨t, n, a1, Nat.lt_succ_of_lt a2, a3, a4, by rw [turn_same], .inr ?_⟩)
          exact a6.elim (fun a6 => a6 ▸ h4 e a5) fun a6 => a6.trans (h4 e a5)
        · exact .inr (.inr ⟨t, e, a1, Nat.lt_succ_of_lt a2, a3, a4, by rw [turn_other hll]; exact a5, a6⟩)
    · cases h1.symm.trans ho
  · by_cases hll : l' = l
    · subst hll
      rw [turn_same] at a2
      cases a2
    · rw [turn_other hll] at a1 a2 a3
      obtain ⟨s, b3⟩ := h.holds l' k' m' a1 a2 a3
      refine ⟨s, HoldsLock.mono b3 (fun h6 => ?_) hc⟩
      cases h1.symm.trans h6
      exact hll rfl

theorem Taken.goes (h : Taken tr img W n B) (ho : Ordered tr img W n B fun _ => none) (hu : Uses tr img W B n)
    (hd : Does tr img W B n B') : Taken tr img W (n + 1) B' := by
  have hc : ∀ {k}, tr.thread n = some k → ∀ s, tr[n]? ≠ some (s, .crash) := fun h1 s h6 => by
    rw [STrace.thread, h6] at h1
    cases h1
  have same : ∀ {B' : Book}, NoLock tr img n → (∀ s, tr[n]? ≠ some (s, .crash)) → B'.ring = B.ring →
      Taken tr img W (n + 1) B' := fun h1 h2 h3 =>
    h.rest h1 h2 (fun l h4 => h3 ▸ h4) (fun l => h3 ▸ ⟨rfl, rfl⟩) (fun l k m _ _ h4 => h3 ▸ h4)
      fun l k m _ h4 h5 => by rw [h3] at h4 h5; exact ⟨h4, m, h5⟩
  cases hd with
  | rest pend h1 h2 => exact same h1 h2 rfl
  | @enter l k m pend h1 h2 h3 h4 h5 h6 h7 h8 =>
    refine h.rest h1 (hc h2.1) (fun l' a1 => ?_) (fun l' => ?_) (fun l' k' m' a1 a2 a3 => ?_)
      fun l' k' m' a1 a2 a3 => ?_
    all_goals by_cases hll : l' = l
    · subst hll
      rw [turn_same]
      exact a1
    · rw [turn_other hll]
      exact a1
    · subst hll
      rw [turn_same]
      exact ⟨rfl, rfl⟩
    · rw [turn_other hll]
      exact ⟨rfl, rfl⟩
    · subst hll
      rw [turn_same]
      obtain ⟨r, a3⟩ := a3
      exact ⟨r ++ [(k, m)], congrArg (· ++ [(k, m)]) a3⟩
    · rw [turn_other hll]
      exact a3
    · subst hll
      rw [turn_same] at a1
      cases h9 : (B.ring l').line with
      | nil => exact absurd h9 ((ho.ring l' h4).used a1)
      | cons a r =>
        rw [turn_same] at a3
        obtain ⟨r', a3⟩ := a3
        change (B.ring l').line ++ _ = _ at a3
        rw [h9] at a3
        cases a3
        exact ⟨h4, m', r, h9⟩
    · rw [turn_other hll] at a2 a3
      exact ⟨a2, m', a3⟩
  | @take l k m pend h1 h2 h3 =>
    obtain ⟨_, _, _, _, _, h5, h6, _⟩ := hu.acquire l _ h1
    exact h.take h1 h2 h3 h5 h6
  | @leave l k m pend h1 h2 h3 h4 _ h5 =>
    obtain ⟨_, _, _, _, h6, h7⟩ := hu.release l h1
    exact h.leave h1 h2.1 h4 fun e he => ((ho.ring l h7).left e he).2.2 h6 k m h4 n (Nat.le_refl n) h2.1
  | @share l k pend h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    refine h.rest h1 (hc h2.1) (fun l' a1 => ?_) (fun l' => ?_) (fun l' k' m' a1 a2 a3 => ?_)
      fun l' k' m' a1 a2 a3 => ?_
    all_goals by_cases hll : l' = l
    · subst hll
      rw [turn_same]
    · rw [turn_other hll]
      exact a1
    · subst hll
      rw [turn_same]
      exact ⟨rfl, rfl⟩
    · rw [turn_other hll]
      exact ⟨rfl, rfl⟩
    · subst hll
      rw [turn_same]
      exact a3
    · rw [turn_other hll]
      exact a3
    · subst hll
      rw [turn_same] at a1
      cases h6.symm.trans a1
    · rw [turn_other hll] at a2 a3
      exact ⟨a2, m', a3⟩
  | start P pend h1 h2 => exact same h1 (hc h2.1) rfl
  | finish pend h1 h2 => exact same h1 (hc h2.1) rfl
  | join pend h1 h2 => exact same h1 (hc h2) rfl
  | gain P pend h1 h2 => exact same h1 (hc h2) rfl
  | lose P pend h1 h2 => exact same h1 h2 rfl
  | @crash s B' h1 h2 =>
    refine ⟨fun i hi k l r hk _ => .inl ?_, fun l k m a1 => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact ⟨n, s, hi, Nat.lt_succ_self n, h1⟩
      · exact absurd h1 (hc hk s)
    · cases (h2 l).symm.trans a1

theorem Books.taken (h : Books tr img W G) : ∀ n < tr.length, Taken tr img W n (G n)
  | 0, _ => ⟨fun i hi => absurd hi (Nat.not_lt_zero i), fun l _ _ hl => by cases (h.shared l).symm.trans hl⟩
  | n + 1, hn =>
    have hn' := Nat.lt_of_succ_lt hn
    (h.taken n hn').goes (h.ordered n hn') (h.uses n hn') (h.goes n hn).1

theorem thread_lt (h : tr.thread i = some k) : i < tr.length := by
  rcases Nat.lt_or_ge i tr.length with h1 | h1
  · exact h1
  · rw [STrace.thread, List.getElem?_eq_none h1] at h
    cases h

/-- Of two takes of one lock the first is left, and that comes before the second. -/
theorem Books.lockExclusive (h : Books tr img W G) : LockExclusive tr img := by
  intro i j k k' l r r' hij h1 h2 h3 h4
  have hj := thread_lt h3
  obtain ⟨_, k'', _, a1, _, a2, a3, a4, _⟩ := (h.uses j hj).acquire l r' h4
  cases a1.symm.trans h3
  rcases (h.taken j hj).took i hij k l r h1 h2 with b1 | ⟨b1, _⟩ | ⟨t, e, b1, b2, b3, b4, b5, b6⟩
  · exact .inr b1
  · cases a2.symm.trans b1
  · refine .inl ⟨t, b3, b4, steps_lt b1 h1 b3, ?_⟩
    obtain ⟨j', c1, c2, c3⟩ := a4 e b5
    obtain ⟨_, ⟨_, c4⟩, _⟩ := ((h.ordered j hj).ring l a3).left e b5
    have c5 := (locks_lt c4 c3 c1).trans (steps_lt c2 (locks_thread c3) h3)
    exact b6.elim (fun b6 => b6 ▸ c5) fun b6 => b6.trans c5

/-- Who holds a lock is the first in its queue. -/
theorem Books.holder (h : Books tr img W G) (hi : i < tr.length) (hl : HoldsLock tr img k l i j r) :
    r = W.rank l ∧ (((G i).ring l).held = true ∧ ∃ m, ((G i).ring l).First k m) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := hl
  refine ⟨((h.uses j (thread_lt a2)).acquire l r a3).1, ?_⟩
  rcases (h.taken i hi).took j a1 k l r a2 a3 with b1 | ⟨b1, _, b2⟩ | ⟨t, _, b1, b2, b3, b4, _⟩
  · exact absurd b1 a4
  · exact ⟨b1, b2⟩
  · exact absurd b4 (a5 t b1 b2 b3)

/-- Locks are taken in the order of their ranks, and left by who holds them. -/
theorem Books.lockDiscipline (h : Books tr img W G) : LockDiscipline tr img := by
  refine ⟨fun i k l r h1 h2 => ?_, fun i k l h1 h2 => ?_, fun i j l r r' h1 h2 => ?_⟩
  · have hi := thread_lt h1
    obtain ⟨a0, _, _, a1, _, a2, _, _, a3⟩ := (h.uses i hi).acquire l r h2
    cases a1.symm.trans h1
    refine ⟨fun s r' h3 => ?_, fun l' s r' h3 => ?_⟩
    · cases a2.symm.trans (h.holder hi h3).2.1
    · obtain ⟨b1, b2, m, b3⟩ := h.holder hi h3
      rw [b1, a0]
      exact a3 l' m b3 b2
  · have hi := thread_lt h1
    obtain ⟨_, m, a1, a2, a3, a4⟩ := (h.uses i hi).release l h2
    cases a1.symm.trans h1
    obtain ⟨s, b1⟩ := (h.taken i hi).holds l k m a4 a3 a2
    exact ⟨s, _, b1⟩
  · exact ((h.uses i (op_lt h1)).acquire l r h1).1.trans ((h.uses j (op_lt h2)).acquire l r' h2).1.symm

end Gabbro.Core.S.Ledger
