module

public import Core.Lang.M0a.Proofs.Image.Several.Turns

/-
  What the books of a run give for its accesses: they are ordered (`Books.raceFree`).
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

variable {tr : STrace} {img : SImage} {W : Sites} {B B' : Book} {G : Nat → Book} {b e i j k l m n p r t w : Nat}

/-- The books go on: what they keep, they keep after the step. -/
theorem Ordered.goes (h : Ordered tr img W n B fun _ => none) (hu : Uses tr img W B n) (hd : Does tr img W B n B')
    (hb : Buffers tr img B B' n) : Ordered tr img W (n + 1) B' fun _ => none := by
  have hno : NoLock tr img n → ∀ l, tr.op img n = some (.release l) → (none : Option Nat) = some n :=
    fun h1 l h2 => absurd h2 (h1 l).2
  cases hd with
  | rest pend h1 _ => exact h.touched hu (hno h1) hb
  | enter pend h1 h2 h3 h4 h5 h6 h7 h8 =>
    have hk := hu.live _ h2.1
    exact (h.touched hu (hno h1) hb).enter (h.settled h2 hk) hk h3 h4 h5 h6 h7 h8
  | @take l k m pend h1 h2 h3 =>
    obtain ⟨_, k', m', h4, _, h5, h6, h7, _⟩ := hu.acquire l _ h1
    cases h2.symm.trans h4
    refine (h.touched hu (fun l' h8 => ?_) hb).take h6 h3 h5 h7
    cases h1.symm.trans h8
  | @leave l k m pend h1 h2 h3 h4 h8 h5 =>
    obtain ⟨_, _, _, _, h6, h7⟩ := hu.release l h1
    have hk := hu.live _ h2.1
    refine (h.touched hu (fun l' h9 => ?_) hb).leave (h.settled h2 hk) h3 h7 h4 h6 h8 h5
    cases h1.symm.trans h9
    exact if_pos rfl
  | share pend h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    exact (h.touched hu (hno h1) hb).share (h.settled h2 (hu.live _ h2.1)) h2.1 h3 h5 h6 h7 h8 (fun _ => Iff.rfl) h9 h10
  | start P pend h1 h2 h3 h4 h5 h6 h7 h8 =>
    have hk := hu.live _ h2.1
    exact (h.touched hu (hno h1) hb).start (h.settled h2 hk) h2 h3 hk h4 h5 h6 h7 h8
  | finish pend h1 h2 h3 h4 => exact (h.touched hu (hno h1) hb).finish (h.settled h2 (hu.live _ h2.1)) h3 h4
  | join pend h1 h2 h3 h4 h5 => exact (h.touched hu (hno h1) hb).join h2 (hu.live _ h2) h3 h4 h5
  | gain P pend h1 h2 h3 h4 => exact (h.touched hu (hno h1) hb).gain h2 (hu.live _ h2) h3 h4
  | lose P pend h1 _ h2 => exact (h.touched hu (hno h1) hb).lose h2
  | crash B' h1 h2 h3 h4 h5 =>
    have ha : ∀ l, tr.op img n = some (.release l) → (none : Option Nat) = some n := fun l h6 => by
      rw [STrace.op, h1] at h6
      cases h6
    exact .crash (h.touched hu ha fun k s hs => .inl hs).atom h1 h2 h3 h5

/-- What the books of a run keep before each of its steps. -/
theorem Books.ordered (h : Books tr img W G) : ∀ n < tr.length, Ordered tr img W n (G n) fun _ => none
  | 0, _ => by
    refine ⟨fun _ _ _ _ i hi => absurd hi (Nat.not_lt_zero i), fun b k hb => .inl (h.own b k hb),
      fun _ _ _ _ _ _ i hi => absurd hi (Nat.not_lt_zero i), fun k s hs => ?_,
      fun i hi => absurd hi (Nat.not_lt_zero i),
      fun l hl => ?_⟩
    · rw [h.pend k] at hs
      cases hs
    · rw [h.shared l] at hl
      cases hl
  | n + 1, hn =>
    have hn' := Nat.lt_of_succ_lt hn
    (h.ordered n hn').goes (h.uses n hn') (h.goes n hn).1 (h.goes n hn).2

theorem drain_byte {x : STouch} {s : SState} {q : Pending} (h : tr[i]? = some (s, .drain k q))
    (hx : x ∈ tr.touches img i) : x.addr = q.addr ∧ x.len = q.bytes.length := by
  rw [STrace.touches, h] at hx
  rw [List.mem_singleton.mp hx]
  exact ⟨rfl, rfl⟩

/-- Two accesses of one byte that may not race: the first comes before the second. -/
theorem Ordered.before {x y : STouch} (h : Ordered tr img W j B fun _ => none) (hu : Uses tr img W B j) (hij : i < j)
    (hx : x ∈ tr.touches img i) (hy : y ∈ tr.touches img j) (h1 : x.outside = false) (h2 : x.who ≠ y.who)
    (h3 : x.addr ≤ b) (h4 : b < x.addr + x.len) (h5 : y.addr ≤ b) (h6 : b < y.addr + y.len)
    (h7 : ¬ (x.atomic = true ∧ y.atomic = true ∧ x.addr = y.addr ∧ x.len = y.len)) : SHb tr img i j := by
  have hi : Hits tr img i b := ⟨x, hx, h3, h4⟩
  have hai := touch_actor hx h1
  obtain ⟨a1, a2, a3, a4⟩ := hu.touch y hy
  have haj := touch_actor hy a1
  have hne : ¬ tr.actor i = some y.who := fun h8 => h2 (Option.some.inj (hai.symm.trans h8))
  cases ha : y.atomic with
  | false =>
    obtain ⟨h8, h9⟩ := (h.own b y.who (a3 ha b h5 h6) a2 i hij hi).resolve_left hne
    rcases actor_some haj with h10 | ⟨s, q, h10⟩
    · exact h8 j (Nat.le_refl j) h10
    · obtain ⟨m, a5, a6, a7⟩ := hu.drain s y.who q h10
      obtain ⟨a8, a9⟩ := drain_byte h10 hy
      rw [a8] at h5 h6
      rw [a9] at h6
      exact (h9 m a5 (a7 b h5 h6)).trans a6
  | true =>
    obtain ⟨c1, l, w, c2, c3, c4, c5⟩ := a4 ha
    have hj := locks_thread c4
    have hb : InWord w b := by
      rw [c3] at h5
      rw [c1, c3] at h6
      exact ⟨h5, h6⟩
    have hp : x.atomic = false := by
      cases hxa : x.atomic with
      | false => rfl
      | true =>
        obtain ⟨d1, w', d2⟩ := h.atom i hij x hx hxa
        have d3 : InWord w' b := by
          rw [d2] at h3
          rw [d1, d2] at h4
          exact ⟨h3, h4⟩
        cases word_same d3 hb
        exact absurd ⟨hxa, ha, d2.trans c3.symm, d1.trans c1.symm⟩ h7
    have hlock : ∀ {k' w'}, ¬ LocksAt tr img i k' w' := fun h8 => by
      cases hp.symm.trans (locks_plain h8 hx)
    have q := h.ring l c2
    have hk : ∀ i, Knows tr img j y.who i → SHb tr img i j := fun i h8 => h8 j (Nat.le_refl j) hj
    rcases c5 with rfl | c5 | ⟨c5, _⟩
    · rcases (q.tail b hb).2 i hij hi with ⟨_, h8⟩ | h8
      · exact absurd h8 hlock
      · exact hk i (h8.knows a2 hij)
    · rcases q.before y.who w c5 b hb i hij hi with h8 | h8 | ⟨_, h8⟩ | ⟨h8, _⟩
      · exact absurd h8 hne
      · exact hk i h8
      · obtain ⟨_, ⟨_, h9⟩, _⟩ := q.left i h8
        exact absurd h9 hlock
      · cases h8
    · exact hk i ((q.mine _ c5.mem b hb i hij ⟨x, hx, h3, h4, hp⟩).resolve_left hne)

theorem touch_lt {x : STouch} (h : x ∈ tr.touches img i) : i < tr.length := by
  rcases Nat.lt_or_ge i tr.length with h1 | h1
  · exact h1
  · rw [STrace.touches, STrace.access, List.getElem?_eq_none h1] at h
    cases h

/-- A run with books has no race. -/
theorem Books.raceFree (h : Books tr img W G) : RaceFree tr img := by
  intro i j x y b hx hy h1 ⟨b1, b2⟩ ⟨b3, b4⟩ _ h5
  have hi := touch_lt hx
  have hj := touch_lt hy
  have ux := (h.uses i hi).touch x hx
  have uy := (h.uses j hj).touch y hy
  have hw : x.who ≠ y.who := fun h6 => h1 (by rw [h6, ux.1, uy.1])
  have h6 : ¬ (x.atomic = true ∧ y.atomic = true ∧ x.addr = y.addr ∧ x.len = y.len) :=
    fun ⟨a1, a2, a3⟩ => h5 ⟨a1, a2, .inr (.inr a3)⟩
  rcases Nat.lt_trichotomy i j with h7 | rfl | h7
  · exact .inl ((h.ordered j hj).before (h.uses j hj) h7 hx hy ux.1 hw b1 b2 b3 b4 h6)
  · exact absurd (Option.some.inj ((touch_actor hx ux.1).symm.trans (touch_actor hy uy.1))) hw
  · exact .inr ((h.ordered i hi).before (h.uses i hi) h7 hy hx uy.1 hw.symm b3 b4 b1 b2
      fun ⟨a1, a2, a3, a4⟩ => h6 ⟨a2, a1, a3.symm, a4.symm⟩)

end Gabbro.Core.S.Ledger
