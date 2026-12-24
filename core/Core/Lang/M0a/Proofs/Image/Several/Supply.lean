module

public import Core.Lang.M0a.Proofs.Image.Several.Goes

/-
  A run of S whose steps a text describes has books (`SRun.books`), and with them no race and no lock out of order.
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

/-- The books at the start of a run from the state `s`: nothing is buffered, no lock is shared, no thread has ended. -/
structure Fresh (B : Book) (s : SState) : Prop where
  shared : ∀ l, (B.ring l).shared = false
  pend : ∀ k, B.pend k = []
  done : ∀ k, B.done k = none
  own : ∀ b k, B.own b = some k → B.live k
  live : ∀ k, B.live k ↔ ∃ t, s.threads k = some t ∧ t.done = false
  empty : ∀ k, bufOf s k = []

variable {tr : STrace} {img : SImage} {os : Os} {hw : SHw} {W : Sites} {B B' : Book} {s s' : SState} {n : Nat}

theorem Fresh.world (h : Fresh B s) : World tr img W 0 B s where
  held := ⟨0, Nat.le_refl 0, .inl rfl, fun ⟨_, _, _, h1, _⟩ => absurd h1 (Nat.not_lt_zero _), fun k => by
    rw [h.pend k, h.empty k]
    exact .nil⟩
  plain k m hm := by
    rw [h.pend k] at hm
    cases hm
  runs := h.live
  ended k _ hk := by cases (h.done k).symm.trans hk
  words l hl := by cases (h.shared l).symm.trans hl

/-- A run from the state `s₀` whose every step is described: `I` is what the text keeps of the books and the state. -/
theorem SRun.books (hr : SRun img os hw s tr s') (hcold : tr.Cold)
    (hmap : ∀ n args r, os.maps n args r = img.io.maps n args r)
    (hun : ∀ n args, os.unmaps n args = img.io.unmaps n args)
    {I : Nat → Book → SState → Prop} (h0 : Fresh B s) (hI : I 0 B s)
    (hstep : ∀ n B s e s', I n B s → World tr img W n B s → Ordered tr img W n B (fun _ => none) →
      tr[n]? = some (s, e) → SStep img.code os hw s e s' →
      ∃ B', Act tr img os W n B s e s' B' ∧ I (n + 1) B' s') :
    ∃ G, Books tr img W G ∧ ∀ n s e, tr[n]? = some (s, e) → World tr img W n (G n) s ∧ I n (G n) s := by
  have good : ∀ n B, ∃ B', (∀ s e, tr[n]? = some (s, e) →
      World tr img W n B s ∧ Ordered tr img W n B (fun _ => none) ∧ I n B s) →
      (n < tr.length → Uses tr img W B n) ∧ (n + 1 < tr.length → Does tr img W B n B' ∧ Buffers tr img B B' n) ∧
      ∀ s e, tr[n + 1]? = some (s, e) →
        World tr img W (n + 1) B' s ∧ Ordered tr img W (n + 1) B' (fun _ => none) ∧ I (n + 1) B' s := by
    intro n B
    cases hn : tr[n]? with
    | none =>
      have hlen := List.getElem?_eq_none_iff.mp hn
      refine ⟨B, fun _ => ⟨fun h => absurd h (Nat.not_lt.mpr hlen),
        fun h => absurd (Nat.lt_of_succ_lt h) (Nat.not_lt.mpr hlen), fun u e h => ?_⟩⟩
      rw [List.getElem?_eq_none (Nat.le_succ_of_le hlen)] at h
      cases h
    | some q =>
      obtain ⟨u, e⟩ := q
      by_cases hg : World tr img W n B u ∧ Ordered tr img W n B (fun _ => none) ∧ I n B u
      · obtain ⟨h1, h2, h3⟩ := hg
        obtain ⟨v, hs, hv⟩ := hr.at_ hn
        obtain ⟨B', ha, hi⟩ := hstep n B u e v h3 h1 h2 hn hs
        have hu := ha.uses hcold h2 h1 hn hs
        have hg : ∀ z e', tr[n + 1]? = some (z, e') → (Does tr img W B n B' ∧ Buffers tr img B B' n) ∧
            World tr img W (n + 1) B' z ∧ Ordered tr img W (n + 1) B' (fun _ => none) ∧ I (n + 1) B' z := by
          intro z e' h
          cases hv z e' h
          obtain ⟨g1, g2, g3⟩ := ha.goes hmap hun h2 h1 hn h hs
          exact ⟨⟨g1, g2⟩, g3, h2.goes hu g1 g2, hi⟩
        refine ⟨B', fun _ => ⟨fun _ => hu, fun h => ?_, fun z e' h => (hg z e' h).2⟩⟩
        exact (hg _ _ (List.getElem?_eq_getElem h)).1
      · exact ⟨B, fun h => absurd (h u e rfl) hg⟩
  choose f hf using good
  let G : Nat → Book := fun n => Nat.rec B (fun n B => f n B) n
  have all : ∀ n s e, tr[n]? = some (s, e) →
      World tr img W n (G n) s ∧ Ordered tr img W n (G n) (fun _ => none) ∧ I n (G n) s := by
    intro n
    induction n with
    | zero =>
      intro u e hu
      cases hr.head hu
      refine ⟨h0.world, ⟨fun _ _ _ _ i hi => absurd hi (Nat.not_lt_zero i), fun b k hb => .inl (h0.own b k hb),
        fun _ _ _ _ _ _ i hi => absurd hi (Nat.not_lt_zero i), fun k x hx => ?_,
        fun i hi => absurd hi (Nat.not_lt_zero i), fun l hl => ?_⟩, hI⟩
      · rw [show (G 0).pend k = [] from h0.pend k] at hx
        cases hx
      · cases (h0.shared l).symm.trans hl
    | succ n ih => exact (hf n (G n) ih).2.2
  exact ⟨G, ⟨h0.shared, h0.pend, h0.done, h0.own, fun n hn => (hf n (G n) (all n)).1 hn,
    fun n hn => (hf n (G n) (all n)).2.1 hn⟩, fun n s e hn => ⟨(all n s e hn).1, (all n s e hn).2.2⟩⟩

end Gabbro.Core.S.Ledger
