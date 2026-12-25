module

public import Core.Lang.M0a.Proofs.Image.Several.Turns

/-
  What the books of a run give for its accesses: they are ordered (`Books.raceFree`).
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

variable {tr : STrace} {img : SImage} {W : Sites} {B B' : Book} {G : Nat → Book} {b e i j k l m n p r t w : Nat}

/-- The books go on: what they keep, they keep after the step. -/
theorem Ordered.goes (h : Ordered tr img W n B) (hu : Uses tr img W B n) (hd : Does tr img W B n B')
    (hb : Buffers tr img B B' n) : Ordered tr img W (n + 1) B' := by
  have h0 : ∀ {pend}, Buffers tr img B { B with pend := pend } n → Ordered tr img W (n + 1) { B with pend := pend } :=
    fun h1 => h.touched hu h1
  cases hd with
  | rest pend => exact h0 hb
  | enter pend h1 h2 h3 h4 => exact (h0 hb).enter (hu.live _ (locks_thread h2)) h3 h4
  | take pend h1 h2 h3 =>
    obtain ⟨_, k', h4, _, h5, h6, _⟩ := hu.acquire _ _ h1
    cases h2.symm.trans h4
    exact (h0 hb).take h3 h5 h6
  | leave pend h1 h2 h3 h4 h8 h5 => exact (h0 hb).leave (h.settled h2 (hu.live _ h2.1)) h3 h4 h8 h5
  | start P pend h1 h2 h3 h4 h5 h6 h7 h8 =>
    have hk := hu.live _ h2.1
    exact (h0 hb).start (h.settled h2 hk) h2 h3 hk h4 h5 h6 h7 h8
  | finish pend h1 h2 h3 h4 => exact (h0 hb).finish (h.settled h2 (hu.live _ h2.1)) h3 h4
  | join pend h1 h2 h3 h4 h5 => exact (h0 hb).join h2 (hu.live _ h2) h3 h4 h5
  | gain P pend h1 h2 h3 h4 => exact (h0 hb).gain h2 (hu.live _ h2) h3 h4
  | lose P pend h1 _ h2 => exact (h0 hb).lose h2
  | crash B' h1 h2 =>
    have h3 := h0 (pend := B.pend) fun k s hs => .inl hs
    exact .crash h3.atom h1 (fun l w b hw hb => ((h3.ring l).words w b hw hb).2) h2

/-- What the books of a run keep before each of its steps. -/
theorem Books.ordered (h : Books tr img W G) : ∀ n < tr.length, Ordered tr img W n (G n)
  | 0, _ => by
    have none : ∀ {P : Nat → Prop}, ∀ i < 0, P i := fun i hi => absurd hi (Nat.not_lt_zero i)
    refine ⟨fun _ _ _ _ => none, fun b k hb => .inl (h.fresh.own b k hb), fun _ _ _ _ _ _ => none, fun k s hs => ?_,
      none, fun l => ?_⟩
    · rw [h.fresh.pend k] at hs
      cases hs
    · obtain ⟨h1, h2, h3⟩ := h.fresh.ring l
      refine ⟨h1 ▸ List.nodup_nil, fun k hk => ?_, fun h4 => ?_, by rw [h1]; exact Nat.two_pow_pos 64,
        fun b hb _ => ⟨h.fresh.locks l b (.inr hb), none⟩,
        fun w b hw hb => ⟨h.fresh.locks l b (.inl ⟨w, hw, hb⟩), none⟩, fun r hr => ?_⟩
      · rw [h1] at hk
        cases hk
      · cases h2.symm.trans h4
      · cases h3.symm.trans hr
  | n + 1, hn =>
    have hn' := Nat.lt_of_succ_lt hn
    (h.ordered n hn').goes (h.uses n hn') (h.goes n hn).1 (h.goes n hn).2

theorem drain_byte {x : STouch} {s : SState} {q : Pending} (h : tr[i]? = some (s, .drain k q))
    (hx : x ∈ tr.touches img i) : x.addr = q.addr ∧ x.len = q.bytes.length := by
  rw [STrace.touches, h] at hx
  rw [List.mem_singleton.mp hx]
  exact ⟨rfl, rfl⟩

/-- Two accesses of one byte that may not race: the first comes before the second. -/
theorem Ordered.before {x y : STouch} (h : Ordered tr img W j B) (hu : Uses tr img W B j) (hij : i < j)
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
    obtain ⟨c1, l, w, c2, c3, c4⟩ := a4 ha
    have hb : InWord w b := by
      rw [c3] at h5
      rw [c1, c3] at h6
      exact ⟨h5, h6⟩
    obtain ⟨_, h8⟩ := ((h.ring l).words w b c2 hb).2 i hij hi
    obtain ⟨v, h9⟩ := locks_touch h8
    rw [h9] at hx
    cases List.mem_singleton.mp hx
    exact absurd ⟨rfl, ha, c3.symm, c1.symm⟩ h7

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
