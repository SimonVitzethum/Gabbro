module

public import Core.Trusted.Axiomatic.Thread.Base2

/-
  A word under a lock on machine B: a word that contexts change only while they hold the lock `l` has at a read under
  the same lock exactly one update the read may name, the last one, and the read gives the value that update left. No
  other write is possible for it, a weak outcome included: updates and reads under one lock are ordered by
  happens-before, for a context passes the lock on by a release that the next one's acquisition follows.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a

open Gabbro.Core.Ref Gabbro.Core.Axiomatic

variable {x : Execution} {l w u₀ j : Nat}

/-- The event `i` is one of a context that holds the lock `l`: the context acquired it before, released it after that
    only behind `i`, and no crash lies between. -/
def UnderLock (x : Execution) (l i : Nat) : Prop :=
  ∃ c e a r, x.event i = some e ∧ e.ctx = c ∧ e.ofHw = false ∧ x.event a = some (.lockAcquire c l r) ∧ Hb x a i ∧
    ¬ x.CrashBetween a i ∧ ∀ t, x.event t = some (.lockRelease c l) → Hb x a t → Hb x i t

/-- Two events under one lock are ordered. -/
theorem UnderLock.ordered (hw : x.WellFormed) (hr : Runtime x) {i j : Nat} (hi : UnderLock x l i)
    (hj : UnderLock x l j) (hne : i ≠ j) : Hb x i j ∨ Hb x j i := by
  obtain ⟨c, e, a, r, h1, h2, h3, h4, h5, h6, h7⟩ := hi
  obtain ⟨c', e', a', r', g1, g2, g3, g4, g5, g6, g7⟩ := hj
  have side : ∀ {i j a a' : Nat} {e : Ev}, x.event i = some e → Hb x a i → ¬ x.CrashBetween a i → Hb x a' j →
      x.CrashBetween a a' → Hb x i j := by
    intro i j a a' e h1 h5 h6 g5 ⟨k, hk, k1, k2⟩
    by_cases hik : i = k
    · subst hik
      exact k2.trans g5
    rcases hr.crashTotal k i hk ((hw.domain i).mp (by rw [h1]; rfl)) hik with h | h
    · exact h.trans (k2.trans g5)
    · exact absurd ⟨k, hk, k1, h⟩ h6
  by_cases ha : a = a'
  · subst ha
    cases h4.symm.trans g4
    rcases hw.poTotal i j e e' hne h1 g1 (h2.trans g2.symm) h3 g3 with h | h
    · exact .inl (.po h)
    · exact .inr (.po h)
  · rcases hr.lockExclusive a a' c c' l r r' h4 g4 ha with ⟨t, k1, k2, k3⟩ | ⟨t, k1, k2, k3⟩ | h | h
    · exact .inl ((h7 t k1 k2).trans (k3.trans g5))
    · exact .inr ((g7 t k1 k2).trans (k3.trans h5))
    · exact .inl (side h1 h5 h6 g5 h)
    · exact .inr (side g1 g5 g6 h5 h)

/-- The word `w` lies under the lock `l` from the event `u₀`, which made it, to the event `j`: both are done under the
    lock, and so is every update of the word that comes neither before `u₀` nor after `j`. Every update of it is a write
    of the whole word or a zeroing; no device writes it, and no cell that covers it is made without zeroing. -/
structure LockedWord (x : Execution) (l w u₀ j : Nat) : Prop where
  made : x.Updates u₀ w ∧ UnderLock x l u₀
  first : Hb x u₀ j
  reads : UnderLock x l j
  under : ∀ u, x.Updates u w → Hb x u u₀ ∨ Hb x j u ∨ UnderLock x l u
  sets : ∀ u, x.Updates u w →
    (∃ h e a d, x.event u = some (.access h e a d) ∧ e.kind.writes = true ∧ e.loc = w ∧ e.part = {}) ∨ x.Zeroes u w
  drained : ∀ u, x.event u ≠ some (.drainDev w)
  zeroed : ∀ u c b s g o k p f d ly shp ct, x.event u = some (.allocFresh c b s g o k p f d ly shp ct) →
    ¬ (b ≤ w ∧ w < b + s)

/-- The update `u` leaves the value `v` in the word `w`: a write of it, or a zeroing. -/
def LeavesB (x : Execution) (u w v : Nat) : Prop :=
  (∃ h e a d, x.event u = some (.access h e a d) ∧ e.kind.writes = true ∧ e.loc = w ∧ e.value = v) ∨
  (x.Zeroes u w ∧ v = 0)

/-- What a read of a word under a lock names is an update of it, and the read gives its value. -/
theorem LockedWord.source (K : LockedWord x l w u₀ j) (hr : Runtime x) {m d : Nat} {h : Handle} {e : Ref.Event}
    {a : Option Nat} (he : x.event j = some (.access h e a d)) (hl : e.loc = w) (hk : e.kind = .read) (hp : e.part = {})
    (hm : e.rf = some m) : x.Updates m w ∧ ¬ Hb x j m ∧ m < j ∧ LeavesB x m w e.value := by
  subst hl
  have keep : ∀ v, e.part.keep v = v := fun v => if_pos hp
  rcases hr.readsFrom j h e a d m he hm with ⟨h', e', a', d', h1, h2, h3, -, h4, h5, h6⟩ | ⟨h1, h4, h5, h6⟩ |
    ⟨v, h1, h4, h5, -⟩ | ⟨l', _, _, _, h1, h2, -⟩ | ⟨h', e', v, w', h1, h2, h3, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, h1, h2, h3, -⟩ | ⟨h1, -⟩
  · exact ⟨.inl (.inl ⟨h', e', a', d', h1, h2, h3⟩), h5, h4, .inl ⟨h', e', a', d', h1, h2, h3,
      (keep _).symm.trans (h6 hk).symm⟩⟩
  · exact ⟨.inr (.inl h1), h5, h4, .inr ⟨h1, h6 hk⟩⟩
  · exfalso
    have h1' : x.event m = some (.fault e.loc v) := h1
    rcases K.sets m (.inr (.inr (.inr (.inr ⟨v, h1⟩)))) with ⟨_, _, _, _, h, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, h, -⟩ | ⟨_, _, h, -⟩ <;> cases h1'.symm.trans h
  · subst h2
    exact absurd h1 (K.drained m)
  · exfalso
    rcases K.sets m (.inl (.inr (.inr (.inl ⟨h', e', v, w', h1, h2, by rw [h2]; exact h3⟩)))) with ⟨_, _, _, _, h, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, h, -⟩ | ⟨_, _, h, -⟩ <;> cases h1.symm.trans h
  · exact absurd ⟨h2, h3⟩ (K.zeroed _ _ _ _ _ _ _ _ _ _ _ _ _ h1)
  · exfalso
    have h2 := h1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, h2, -⟩ := h2
    rcases K.sets m (.inr (.inr (.inr (.inl h1)))) with ⟨_, _, _, _, h, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, h, -⟩ | ⟨_, _, h, -⟩ <;> cases h2.symm.trans h

/-- Among the updates before the event `j` there is a last one, and it was done under the lock. -/
theorem LockedWord.newest (K : LockedWord x l w u₀ j) (hw : x.WellFormed) (hr : Runtime x) :
    ∃ m, x.Updates m w ∧ UnderLock x l m ∧ Hb x m j ∧ (u₀ = m ∨ Hb x u₀ m) ∧
      ∀ u, x.Updates u w → Hb x u j → u = m ∨ Hb x u m := by
  have go : ∀ n v, j - v = n → x.Updates v w → UnderLock x l v → (u₀ = v ∨ Hb x u₀ v) → Hb x v j →
      ∃ m, x.Updates m w ∧ UnderLock x l m ∧ Hb x m j ∧ (u₀ = m ∨ Hb x u₀ m) ∧
        ∀ u, x.Updates u w → Hb x u j → u = m ∨ Hb x u m := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro v hn h0 hv h9 h1
      by_cases h : ∀ u, x.Updates u w → Hb x u j → u = v ∨ Hb x u v
      · exact ⟨v, h0, hv, h1, h9, h⟩
      · simp only [not_forall, not_or] at h
        obtain ⟨u, h2, h3, h4, h5⟩ := h
        have hu : UnderLock x l u := by
          rcases K.under u h2 with g | g | g
          · exact absurd (h9.elim (fun h => h ▸ g) g.trans) h5
          · exact absurd (hw.hbForward _ _ (g.trans h3)) (Nat.lt_irrefl _)
          · exact g
        have h6 := (hu.ordered hw hr hv h4).resolve_left h5
        have h7 := hw.hbForward _ _ h6
        have h8 := hw.hbForward _ _ h3
        exact ih (j - u) (by omega) u rfl h2 hu (.inr (h9.elim (fun h => h ▸ h6) (·.trans h6))) h3
  exact go _ u₀ rfl K.made.1 K.made.2 (.inl rfl) K.first

/-- A read of a word under its lock: there is one update it may name, the last before it, which was done under the
    lock, no other update is unordered with the read, and the read gives the value that update left. -/
theorem LockedWord.shows (K : LockedWord x l w u₀ j) (hw : x.WellFormed) (hr : Runtime x) {d : Nat} {h : Handle}
    {e : Ref.Event} {a : Option Nat} (he : x.event j = some (.access h e a d)) (hl : e.loc = w) (hk : e.kind = .read)
    (hp : e.part = {}) (hc : ¬ x.CrashBetween u₀ j) :
    ∃ m, e.rf = some m ∧ x.Updates m w ∧ UnderLock x l m ∧ Hb x m j ∧ LeavesB x m w e.value ∧
      ∀ u, x.Updates u w → u = m ∨ Hb x u m ∨ Hb x j u := by
  obtain ⟨m, g1, g0, g2, g3, g4⟩ := K.newest hw hr
  have hs : x.SurelySurvives m e.loc j := fun k hk k1 k2 =>
    absurd ⟨k, hk, g3.elim (fun h => h ▸ k1) fun h => h.trans k1, k2⟩ hc
  have meets : x.Meets m e.part := by
    intro h' e' a' d' h2
    rcases K.sets m g1 with ⟨_, _, _, _, h3, -, -, h4⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, h3, -⟩ | ⟨_, _, h3, -⟩ <;>
      cases h2.symm.trans h3
    rw [h4, hp]
    rfl
  have rest : ∀ u, x.Updates u w → u = m ∨ Hb x u m ∨ Hb x j u := by
    intro u h2
    by_cases huj : u = j
    · subst huj
      rcases K.sets u h2 with ⟨_, _, _, _, h3, h4, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, h3, -⟩ | ⟨_, _, h3, -⟩ <;>
        cases he.symm.trans h3
      rw [hk] at h4
      cases h4
    · rcases K.under u h2 with h | h | h
      · exact .inr (.inl (g3.elim (fun h' => h' ▸ h) h.trans))
      · exact .inr (.inr h)
      · rcases h.ordered hw hr K.reads huj with h | h
        · exact (g4 u h2 h).imp_right .inl
        · exact .inr (.inr h)
  have hu : x.Updates m e.loc := hl ▸ g1
  cases hf : e.rf with
  | none => exact absurd hs (hr.fresh j h e a d he (by rw [hk]; nofun) hf m hu meets g2)
  | some v =>
    obtain ⟨k1, k2, -, k3⟩ := K.source hr he hl hk hp hf
    rcases rest v k1 with rfl | h2 | h2
    · exact ⟨v, rfl, g1, g0, g2, k3, rest⟩
    · exact absurd hs ((hr.coherent j h e a d v he hf).2 m hu meets h2 g2)
    · exact absurd h2 k2

end Gabbro.Core.Lang.M0a
