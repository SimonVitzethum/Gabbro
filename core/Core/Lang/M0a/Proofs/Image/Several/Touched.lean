module

public import Core.Lang.M0a.Proofs.Image.Several.Ordered

/-
  What the books keep, after a step touched memory as they allow and before they go on (`Ordered.touched`); and how what
  holds of a queue goes over to books that differ elsewhere (`Queued.turn`).
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

variable {tr : STrace} {img : SImage} {W : Sites} {B B' : Book} {g : Ring} {b i j k l m n p w : Nat}
  {x : Nat → Option Nat}

theorem in_word (h : 8 * w ≤ b) (h' : b < 8 * w + 8) : InWord w b := ⟨h, h'⟩

theorem First_node (h : g.First k m) : m ∈ g.nodes :=
  let ⟨_, h⟩ := h; List.mem_cons_of_mem _ (h ▸ List.mem_map.mpr ⟨(k, m), List.mem_cons_self, rfl⟩)

/-- A byte the step touches: its thread owns it; or the step is a locked one on a word of a shared lock. -/
theorem touches_byte (hu : Uses tr img W B n) (h : Hits tr img n b) :
    (∃ k, tr.actor n = some k ∧ B.live k ∧ B.own b = some k) ∨
      ∃ k l w, tr.actor n = some k ∧ (B.ring l).shared = true ∧ InWord w b ∧ LocksAt tr img n k w ∧
        ¬ HitsPlain tr img n b ∧
        (w = W.tail l ∨ (B.ring l).Behind k w ∨ (B.ring l).First k w ∧ tr.op img n = some (.release l)) := by
  obtain ⟨y, h1, h2, h3⟩ := h
  obtain ⟨a1, a2, a3, a4⟩ := hu.touch y h1
  have a5 := touch_actor h1 a1
  cases ha : y.atomic with
  | false => exact .inl ⟨y.who, a5, a2, a3 ha b h2 h3⟩
  | true =>
    obtain ⟨c1, l, w, c2, c3, c4, c5⟩ := a4 ha
    rw [c1, c3] at h3
    rw [c3] at h2
    refine .inr ⟨y.who, l, w, a5, c2, ⟨h2, h3⟩, c4, ?_, c5⟩
    rintro ⟨z, d1, _, _, d2⟩
    rw [locks_plain c4 d1] at d2
    cases d2

/-- A byte nobody owns is touched only by a locked step on a word of a shared lock. -/
theorem touches_free (hu : Uses tr img W B n) (h : Hits tr img n b) (hb : B.own b = none) :
    ∃ k l w, tr.actor n = some k ∧ (B.ring l).shared = true ∧ InWord w b ∧ LocksAt tr img n k w ∧
      ¬ HitsPlain tr img n b ∧
      (w = W.tail l ∨ (B.ring l).Behind k w ∨ (B.ring l).First k w ∧ tr.op img n = some (.release l)) := by
  rcases touches_byte hu h with ⟨k, _, _, h1⟩ | h1
  · rw [hb] at h1
    cases h1
  · exact h1

/-- A word of a shared lock that a step may touch atomically is the tail or a node, and nobody owns it. -/
theorem Ordered.word_free {x : Nat → Option Nat} (h : Ordered tr img W n B x) (hl : (B.ring l).shared = true)
    (hb : InWord w b)
    (hw : w = W.tail l ∨ (B.ring l).Behind k w ∨ (B.ring l).First k w ∧ tr.op img n = some (.release l)) :
    B.own b = none ∧ (w = W.tail l ∨ W.node l w) := by
  have q := h.ring l hl
  rcases hw with rfl | hw | ⟨hw, _⟩
  · exact ⟨(q.tail b hb).1, .inl rfl⟩
  · exact ⟨(q.node w hw.node).2 b hb, .inr (q.node w hw.node).1⟩
  · exact ⟨(q.node w (First_node hw)).2 b hb, .inr (q.node w (First_node hw)).1⟩

/-- A byte with an owner is touched by its owner alone. -/
theorem Ordered.touch_own (h : Ordered tr img W n B x) (hu : Uses tr img W B n) (hh : Hits tr img n b)
    (hb : B.own b = some k) : tr.actor n = some k ∧ B.live k := by
  rcases touches_byte hu hh with ⟨j, h1, h2, h3⟩ | ⟨_, l, w, _, h1, h2, _, _, h3⟩
  · cases h3.symm.trans hb
    exact ⟨h1, h2⟩
  · rw [(h.word_free h1 h2 h3).1] at hb
    cases hb

theorem before_succ {P : Nat → Prop} (h : ∀ i < n, P i) (h' : P n) : ∀ i < n + 1, P i := fun i hi =>
  (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (h i) fun h1 => h1 ▸ h'

/-- The queue of a lock after a step touched memory. -/
theorem Ordered.queue (h : Ordered tr img W n B fun _ => none) (hu : Uses tr img W B n)
    (hx : ∀ l, tr.op img n = some (.release l) → x l = some n) (hl : (B.ring l).shared = true) :
    Queued tr img W (n + 1) B (x l) l (B.ring l) := by
  have q := h.ring l hl
  refine ⟨q.node, q.once, q.one, q.live, q.used, fun b hb hf => ⟨(q.free b hb hf).1, before_succ ?_ ?_⟩,
    fun b hb => ⟨(q.tail b hb).1, before_succ ?_ ?_⟩, fun e he b hb => before_succ ?_ ?_,
    fun k p hp b hb => before_succ ?_ ?_, fun p hp b hb => before_succ ?_ ?_, fun r hr => ?_⟩
  · exact fun i hi h1 => ((q.free b hb hf).2 i hi h1).imp Common.mono id
  · intro h1
    obtain ⟨_, l', w, _, h2, h3, _, _, h4⟩ := touches_free hu h1 (q.free b hb hf).1
    rcases (h.word_free h2 h3 h4).2 with rfl | h5
    · exact absurd h3 (W.keeps_tail l l' b hb)
    · exact absurd h3 (W.keeps_node l l' w b hb h5)
  · exact fun i hi h1 => ((q.tail b hb).2 i hi h1).imp id Common.mono
  · intro h1
    obtain ⟨k, l', w, _, _, h3, h4, _⟩ := touches_free hu h1 (q.tail b hb).1
    cases word_same h3 hb
    exact .inl ⟨k, h4⟩
  · exact fun i hi h1 => (q.mine e he b hb i hi h1).imp id Knows.mono
  · intro h1
    have h2 := (q.node e.2 (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, he, rfl⟩))).2 b hb
    obtain ⟨_, _, _, _, _, _, _, h3, _⟩ := touches_free hu h1.hits h2
    exact absurd h1 h3
  · intro i hi h1
    rcases q.before k p hp b hb i hi h1 with h1 | h1 | h1 | ⟨h1, _⟩
    · exact .inl h1
    · exact .inr (.inl h1.mono)
    · exact .inr (.inr (.inl h1))
    · cases h1
  · intro h1
    obtain ⟨j, l', w, h2, h3, h4, _, _, h5⟩ := touches_free hu h1 ((q.node p hp.node).2 b hb)
    cases word_same h4 hb
    have h6 := (q.node p hp.node).1
    rcases h5 with rfl | h5 | ⟨h5, h7⟩
    · exact absurd h6 (W.node_tail l l')
    · cases W.node_one l' l p ((h.ring l' h3).node p h5.node).1 h6
      cases behind_one q.once hp h5
      exact .inl h2
    · cases W.node_one l' l p ((h.ring l' h3).node p (First_node h5)).1 h6
      exact .inr (.inr (.inr ⟨hx l h7, j, h5⟩))
  · intro i hi h1
    rcases q.last p hp b hb i hi h1 with h1 | h1 | h1 | ⟨h1, _⟩
    · exact .inl h1.mono
    · exact .inr (.inl h1.mono)
    · exact .inr (.inr (.inl h1))
    · cases h1
  · intro h1
    have h0 := q.node p (List.mem_of_getLast? hp)
    obtain ⟨j, l', w, h2, h3, h4, _, _, h5⟩ := touches_free hu h1 (h0.2 b hb)
    cases word_same h4 hb
    rcases h5 with rfl | h5 | ⟨h5, h7⟩
    · exact absurd h0.1 (W.node_tail l l')
    · cases W.node_one l' l p ((h.ring l' h3).node p h5.node).1 h0.1
      exact (last_free q.once h5 hp).elim
    · cases W.node_one l' l p ((h.ring l' h3).node p (First_node h5)).1 h0.1
      exact .inr (.inr (.inr ⟨hx l h7, j, h5⟩))
  · obtain ⟨h1, h2, h3⟩ := q.left r hr
    exact ⟨Nat.lt_succ_of_lt h1, h2, fun h4 k m h5 => (h3 h4 k m h5).mono⟩

/-- What the books keep after a step touched memory as they allow: only the buffers are new. -/
theorem Ordered.touched (h : Ordered tr img W n B fun _ => none) (hu : Uses tr img W B n)
    (hx : ∀ l, tr.op img n = some (.release l) → x l = some n) {pend : Nat → List Nat}
    (hp : Buffers tr img B { B with pend := pend } n) : Ordered tr img W (n + 1) { B with pend := pend } x := by
  refine ⟨?_, h.owner, ?_, ?_, ?_, fun l hl => ?_⟩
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
  · have q := h.queue hu hx hl
    exact ⟨q.node, q.once, q.one, q.live, q.used, q.free, q.tail, q.mine, q.before, q.last, q.left⟩

/-- What holds of a queue holds with other books, where the bytes of the lock keep their owners and the running threads
    know no less. -/
theorem Queued.turn {y : Option Nat} (q : Queued tr img W n B y l g)
    (h1 : ∀ b, (∃ w ∈ g.nodes, InWord w b) ∨ InWord (W.tail l) b ∨ W.keeps l b → B.own b = none → B'.own b = none)
    (h3 : ∀ e ∈ g.line, B'.live e.1) (h4 : ∀ i, Common tr img B n i → Common tr img B' n i) :
    Queued tr img W n B' y l g where
  node w hw := ⟨(q.node w hw).1, fun b hb => h1 b (.inl ⟨w, hw, hb⟩) ((q.node w hw).2 b hb)⟩
  once := q.once
  one := q.one
  live := h3
  used := q.used
  free b hb hf := ⟨h1 b (.inr (.inr hb)) (q.free b hb hf).1, fun i hi h => ((q.free b hb hf).2 i hi h).imp (h4 i) id⟩
  tail b hb := ⟨h1 b (.inr (.inl hb)) (q.tail b hb).1, fun i hi h => ((q.tail b hb).2 i hi h).imp id (h4 i)⟩
  mine := q.mine
  before := q.before
  last p hp b hb i hi h := (q.last p hp b hb i hi h).imp id (Or.imp (h4 i) id)
  left := q.left

end Gabbro.Core.S.Ledger
