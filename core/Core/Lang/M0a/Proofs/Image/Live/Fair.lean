module

public import Core.Lang.M0a.Proofs.Image.Live.Step
public import Mathlib.Data.Nat.Find

/-
  On a fair run without end the thread steps again as long as it runs: its buffer empties, and from then on it can
  always step. So a thread on a finite way sends, takes an answer, looks for one or ends.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core Gabbro.Core.Goal

variable {I : Img} {o u : Mid} {d d₀ : Due} {t : S.Thread} {img : S.SImage} {os : S.Os} {hw : S.SHw}
  {st : Nat → S.SState} {lb : Nat → S.SEv} {n m : Nat}

/-- A run whose thread alone acts, without a crash from `n` on. -/
structure Lone (img : S.SImage) (os : S.Os) (hw : S.SHw) (st : Nat → S.SState) (lb : Nat → S.SEv)
    (n : Nat) : Prop where
  steps : ∀ m, S.SStep img.code os hw (st m) (lb m) (st (m + 1))
  own : ∀ m, Own (lb m)
  whole : ∀ m, n ≤ m → lb m ≠ .crash

/-- While the thread does not step it stays where it is. -/
theorem Lone.stays (L : Lone img os hw st lb n) (hw' : ¬ I.waits) (hn : n ≤ m) (h : Bound I u d t (st m)) :
    ∀ j, (∀ i, m ≤ i → i < m + j → (lb i).thread ≠ some 0) → Stays I u d t (st m) (st (m + j))
  | 0, _ => ⟨t, h, rfl, rfl, Nat.le_refl _⟩
  | j + 1, hq => by
    obtain ⟨t₁, h1, h2, h3, h4⟩ := L.stays hw' hn h j fun i hi hj => hq i hi (Nat.lt_succ_of_lt hj)
    obtain ⟨⟨t₂, g1, g2, g3, g4⟩, _⟩ := h1.rests hw' (L.steps (m + j)) (L.own _)
      (hq _ (Nat.le_add_right _ _) (Nat.lt_succ_self _))
      (L.whole _ (Nat.le_trans hn (Nat.le_add_right _ _)))
    exact ⟨t₂, g1, g2.trans h2, g3.trans h3, Nat.le_trans g4 h4⟩

/-- A thread that never steps again has an empty buffer some day. -/
theorem Lone.empties (L : Lone img os hw st lb n) (hw' : ¬ I.waits) (F : S.Fair img os hw st lb) :
    ∀ (l : Nat) {m : Nat} {t : S.Thread},
    n ≤ m → (∀ i, m ≤ i → (lb i).thread ≠ some 0) → Bound I u d t (st m) → t.buf.length ≤ l →
    ∃ m' t', m ≤ m' ∧ Bound I u d t' (st m') ∧ t'.done = t.done ∧ t'.buf = []
  | 0, m, t, _, _, h, hl => ⟨m, t, Nat.le_refl _, h, rfl, List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)⟩
  | l + 1, m, t, hn, hq, h, hl => by
    by_cases hb : t.buf = []
    · exact ⟨m, t, Nat.le_refl _, h, rfl, hb⟩
    obtain ⟨m₁, p, h1, h2⟩ := F.2.1 m 0 t h.zero hb
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
    have hn₁ := Nat.le_trans hn h1
    obtain ⟨t₁, g1, g2, _, g4⟩ := L.stays hw' hn h j fun i hi _ => hq i hi
    obtain ⟨⟨t₂, k1, k2, _, _⟩, k5⟩ := g1.rests hw' (L.steps _) (L.own _) (hq _ h1) (L.whole _ hn₁)
    have h1' := Nat.le_succ_of_le h1
    rcases h2 with h2 | h2 | h2 | h2
    · obtain ⟨t₃, e1, e2⟩ := k5 p h2
      obtain rfl := (k1.unique e1).2
      obtain ⟨m', t', r1, r2, r3, r4⟩ := L.empties hw' F l (Nat.le_succ_of_le hn₁)
        (fun i hi => hq i (Nat.le_trans h1' hi)) k1
        (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le e2 (Nat.le_trans g4 hl)))
      exact ⟨m', t', Nat.le_trans h1' r1, r2, r3.trans (k2.trans g2), r4⟩
    · exact absurd h2 (L.whole _ hn₁)
    · have ho := L.own (m + j)
      rw [h2] at ho
      exact ho.elim
    · exact ⟨_, t₂, h1', k1, k2.trans g2, h2 _ k1.zero⟩

/-- The thread steps again. -/
theorem Lone.again (L : Lone img os hw st lb n) (F : S.Fair img os hw st lb) (R : Quits I o d₀)
    (H : Host I img os hw) {m : Nat} (hn : n ≤ m) (h : Bound I u d t (st m)) (hd : t.done = false) :
    ∃ i, m ≤ i ∧ (lb i).thread = some 0 := by
  by_contra hc
  have hq : ∀ i, m ≤ i → (lb i).thread ≠ some 0 := fun i hi he => hc ⟨i, hi, he⟩
  obtain ⟨m', t', h1, h2, h3, h4⟩ := L.empties R.never F _ hn hq h (Nat.le_refl _)
  obtain ⟨i, h5, h6⟩ := F.1 0 (fun j => by
    obtain ⟨t₁, g1, g2, _, g4⟩ := L.stays R.never (Nat.le_trans hn h1) h2 j fun i hi _ => hq i (Nat.le_trans h1 hi)
    rw [h4] at g4
    obtain ⟨e, s', r1, r2, _⟩ := g1.steps R H (g2.trans (h3.trans hd)) (List.length_eq_zero_iff.mp (Nat.le_zero.mp g4))
    exact ⟨m' + j, Nat.le_add_left _ _, e, s', r1, r2⟩) m
  rcases h6 with h6 | h6 | h6
  · exact hq i h5 h6
  · exact L.whole i (Nat.le_trans hn h5) h6
  · have ho := L.own i
    rw [h6] at ho
    exact ho

/-- The next step of the thread, and the thread there. -/
theorem Lone.next (L : Lone img os hw st lb n) (F : S.Fair img os hw st lb) (R : Quits I o d₀)
    (H : Host I img os hw) {m : Nat} (hn : n ≤ m) (h : Bound I u d t (st m)) (hd : t.done = false) :
    ∃ i, m ≤ i ∧ (lb i).thread = some 0 ∧ Stays I u d t (st m) (st i) := by
  classical
  have hx : ∃ j, (lb (m + j)).thread = some 0 := by
    obtain ⟨i, h1, h2⟩ := L.again F R H hn h hd
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
    exact ⟨j, h2⟩
  refine ⟨m + Nat.find hx, Nat.le_add_right _ _, Nat.find_spec hx, L.stays R.never hn h _ fun i h1 h2 => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
  exact Nat.find_min hx (Nat.lt_of_add_lt_add_left h2)

/-- **The thread speaks, looks for an answer or ends.** -/
theorem Lone.speaks (L : Lone img os hw st lb n) (F : S.Fair img os hw st lb) (R : Quits I o d₀)
    (H : Host I img os hw) {p : Pt} (hl : Leads I Nowhere u d p) : ∀ {m t}, n ≤ m → Bound I u d t (st m) →
      t.done = false → ptOf t (st m) = p →
      ∃ i, n ≤ i ∧ (Speaks img os (lb i) ∨ S.WaitsOutside img (st i) 0) := by
  induction hl with
  | here h => exact h.elim
  | quiet hs hq hl ih =>
    intro m t hn h hd hp
    exact ih hn (h.lines hs hq (hp ▸ hl) hd) hd hp
  | move T' ht hT ih =>
    intro m t hn h hd hp
    obtain ⟨i, h1, h2, t₁, h3, h4, h5, _⟩ := L.next F R H hn h hd
    have hi := Nat.le_trans hn h1
    rcases h3.moves R H (h4.trans hd) (by rw [h5, hp]; exact ht) hT (L.steps i) (L.own i) h2 with
      hx | ⟨_, hx⟩ | ⟨u', d', t', ha, hd', hx⟩
    · exact ⟨i, hi, .inl hx⟩
    · exact ⟨i, hi, .inr hx⟩
    · exact ih _ _ _ hx (Nat.le_succ_of_le hi) ha hd' rfl

end Gabbro.Core.Lang.M0a.OnS
