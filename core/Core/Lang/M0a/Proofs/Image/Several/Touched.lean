module

public import Core.Lang.M0a.Proofs.Image.Several.Ordered

/-
  What the books keep, after a step touched memory as they allow and before they go on (`Ordered.touched`); and how what
  holds of a queue goes over to books that differ elsewhere (`Queued.turn`).
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

variable {tr : STrace} {img : SImage} {W : Sites} {B B' : Book} {g : Ring} {b i j k l m n p w : Nat}

theorem in_word (h : 8 * w ≤ b) (h' : b < 8 * w + 8) : InWord w b := ⟨h, h'⟩

/-- A byte the step touches: its thread owns it; or the step is a locked one on a word of a lock. -/
theorem touches_byte (hu : Uses tr img W B n) (h : Hits tr img n b) :
    (∃ k, tr.actor n = some k ∧ B.live k ∧ B.own b = some k) ∨
      ∃ k l w, W.Word l w ∧ InWord w b ∧ LocksAt tr img n k w := by
  obtain ⟨y, h1, h2, h3⟩ := h
  obtain ⟨a1, a2, a3, a4⟩ := hu.touch y h1
  cases ha : y.atomic with
  | false => exact .inl ⟨y.who, touch_actor h1 a1, a2, a3 ha b h2 h3⟩
  | true =>
    obtain ⟨c1, l, w, c2, c3, c4⟩ := a4 ha
    rw [c1, c3] at h3
    rw [c3] at h2
    exact .inr ⟨y.who, l, w, c2, ⟨h2, h3⟩, c4⟩

/-- A byte with an owner is touched by its owner alone. -/
theorem Ordered.touch_own (h : Ordered tr img W n B) (hu : Uses tr img W B n) (hh : Hits tr img n b)
    (hb : B.own b = some k) : tr.actor n = some k ∧ B.live k := by
  rcases touches_byte hu hh with ⟨j, h1, h2, h3⟩ | ⟨_, l, w, h1, h2, _⟩
  · cases h3.symm.trans hb
    exact ⟨h1, h2⟩
  · rw [((h.ring l).words w b h1 h2).1] at hb
    cases hb

theorem before_succ {P : Nat → Prop} (h : ∀ i < n, P i) (h' : P n) : ∀ i < n + 1, P i := fun i hi =>
  (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (h i) fun h1 => h1 ▸ h'

/-- The queue of a lock after a step touched memory. -/
theorem Ordered.queue (h : Ordered tr img W n B) (hu : Uses tr img W B n) (l : Nat) :
    Queued tr img W (n + 1) B l (B.ring l) := by
  have q := h.ring l
  refine ⟨q.one, q.live, q.used, q.short, fun b hb hf => ⟨(q.free b hb hf).1, before_succ ?_ ?_⟩,
    fun w b hw hb => ⟨(q.words w b hw hb).1, before_succ (q.words w b hw hb).2 ?_⟩, fun r hr => ?_⟩
  · exact fun i hi h1 => ((q.free b hb hf).2 i hi h1).imp Common.mono id
  · intro h1
    rcases touches_byte hu h1 with ⟨_, _, _, h2⟩ | ⟨_, l', w, h2, h3, _⟩
    · cases (q.free b hb hf).1.symm.trans h2
    · exact absurd h3 (W.keeps_word l l' w b hb h2)
  · intro h1
    rcases touches_byte hu h1 with ⟨_, _, _, h2⟩ | ⟨k, _, w', _, h3, h4⟩
    · cases (q.words w b hw hb).1.symm.trans h2
    · cases word_same h3 hb
      exact ⟨k, h4⟩
  · obtain ⟨h1, h2, h3⟩ := q.left r hr
    exact ⟨Nat.lt_succ_of_lt h1, h2, fun h4 k h5 => (h3 h4 k h5).mono⟩

/-- What the books keep after a step touched memory as they allow: only the buffers are new. -/
theorem Ordered.touched (h : Ordered tr img W n B) (hu : Uses tr img W B n) {pend : Nat → List Nat}
    (hp : Buffers tr img B { B with pend := pend } n) : Ordered tr img W (n + 1) { B with pend := pend } := by
  refine ⟨?_, h.owner, ?_, ?_, ?_, fun l => ?_⟩
  · intro b k hb hk
    refine before_succ (fun i hi h1 => (h.own b k hb hk i hi h1).imp id fun h2 => ⟨h2.1.mono, fun s hs h3 => ?_⟩)
      fun h1 => .inl (h.touch_own hu h1 hb).1
    rcases hp k s hs with h4 | ⟨rfl, h4, _⟩
    · exact h2.2 s h4 h3
    · exact h2.1 s (Nat.le_refl s) h4
  · intro b k e hb hk he
    exact before_succ (h.ended b k e hb hk he) fun h1 => absurd (h.touch_own hu h1 hb).2 hk
  · intro k s hs
    rcases hp k s hs with h4 | ⟨rfl, h4, h5⟩
    · obtain ⟨h1, h2⟩ := h.pend k s h4
      exact ⟨Nat.lt_succ_of_lt h1, h2⟩
    · refine ⟨Nat.lt_succ_self s, h4, hu.live k h4, fun b h1 => ?_⟩
      obtain ⟨y, h6, h7, h8⟩ := h1
      obtain ⟨a1, _, a3, _⟩ := hu.touch y h6
      have a5 := touch_actor h6 a1
      rw [actor_thread h4] at a5
      exact (a3 (h5 y h6) b h7 h8).trans a5.symm
  · refine before_succ h.atom fun y hy ha => ?_
    obtain ⟨c1, _, w, _, c3, _⟩ := (hu.touch y hy).2.2.2 ha
    exact ⟨c1, w, c3⟩
  · have q := h.queue hu l
    exact ⟨q.one, q.live, q.used, q.short, q.free, q.words, q.left⟩

/-- What holds of a queue holds with other books, where the bytes of the lock keep their owners and the running threads
    know no less. -/
theorem Queued.turn (q : Queued tr img W n B l g) (h1 : ∀ b, W.Of l b → B.own b = none → B'.own b = none)
    (h3 : ∀ k ∈ g.line, B'.live k) (h4 : ∀ i, Common tr img B n i → Common tr img B' n i) :
    Queued tr img W n B' l g where
  one := q.one
  live := h3
  used := q.used
  short := q.short
  free b hb hf := ⟨h1 b (.inr hb) (q.free b hb hf).1, fun i hi h => ((q.free b hb hf).2 i hi h).imp (h4 i) id⟩
  words w b hw hb := ⟨h1 b (.inl ⟨w, hw, hb⟩) (q.words w b hw hb).1, (q.words w b hw hb).2⟩
  left := q.left

end Gabbro.Core.S.Ledger
