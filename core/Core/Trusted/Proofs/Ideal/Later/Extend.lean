module

public import Core.Trusted.Proofs.Ideal.Later.Grow
public import Core.Trusted.Proofs.Ideal.Later.Runtimes
public import Core.Trusted.Proofs.Ideal.Settles
public import Core.Trusted.Axiomatic.Liveness

/-
  The events of the contexts in an execution that goes on after another with ticks and touches of one context: those of
  every other context are the same, and those of that context are followed by the new ones; both keep to what an
  execution of B demands of them besides the code.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The events `D` at the end of the longer execution, with their indices. -/
structure Tail (x y : Execution) (c : Ctx) (D : List (Nat × Ev)) : Prop where
  mem : ∀ k e, x.size ≤ k → (y.event k = some e ↔ (k, e) ∈ D)
  new : ∀ p ∈ D, x.size ≤ p.1 ∧ p.2.ctx = c ∧ p.2.owing = true
  up : D.Pairwise fun p q => p.1 < q.1

theorem own {e : Ev} {c d : Ctx} (h1 : e.owing = true) (h2 : e.ctx = c)
    (h : (e.ctx = d ∧ e.ofHw = false) ∨ e = .crash ∨ e = .crashWarm) : d = c := by
  rcases h with h | h | h
  · exact h.1.symm.trans h2
  · rw [h] at h1; cases h1
  · rw [h] at h1; cases h1

section
variable {x y : Execution} {c : Ctx} {D : List (Nat × Ev)}

/-- The events of another context are the same in the longer execution. -/
theorem Later.others (L : Later x y) (T : Tail x y c D) {d : Ctx} (hd : d ≠ c) {evs : List (Nat × Ev)}
    (h : x.EventsOf d evs) : y.EventsOf d evs := by
  refine ⟨fun i e h1 h2 => ?_, fun p hp => ⟨L.old (h.2.1 p hp).1, (h.2.1 p hp).2⟩, ?_⟩
  · by_cases hi : i < x.size
    · exact h.1 i e (by rw [← L.event i hi]; exact h1) h2
    · have h3 := T.new _ ((T.mem i e (Nat.le_of_not_lt hi)).mp h1)
      exact absurd (own h3.2.2 h3.2.1 h2) hd
  · exact h.2.2.imp_of_mem fun hp hq h1 => (L.hb (L.lt (h.2.1 _ hp).1) (L.lt (h.2.1 _ hq).1)).mpr h1

/-- The events of the context that goes on: its events, then the new ones. -/
theorem Later.own (L : Later x y) (hw : y.WellFormed) (T : Tail x y c D) {evs : List (Nat × Ev)}
    (h : x.EventsOf c evs) : y.EventsOf c (evs ++ D) := by
  have ev : ∀ p ∈ D, y.event p.1 = some p.2 := fun p hp => (T.mem _ _ (T.new p hp).1).mpr hp
  refine ⟨fun i e h1 h2 => ?_, fun p hp => ?_, List.pairwise_append.mpr ⟨?_, ?_, fun p hp q hq => ?_⟩⟩
  · by_cases hi : i < x.size
    · exact List.mem_append_left _ (h.1 i e (by rw [← L.event i hi]; exact h1) h2)
    · exact List.mem_append_right _ ((T.mem i e (Nat.le_of_not_lt hi)).mp h1)
  · rcases List.mem_append.mp hp with hp | hp
    · exact ⟨L.old (h.2.1 p hp).1, (h.2.1 p hp).2⟩
    · exact ⟨ev p hp, Or.inl ⟨(T.new p hp).2.1, owing_hw (T.new p hp).2.2⟩⟩
  · exact h.2.2.imp_of_mem fun hp hq h1 => (L.hb (L.lt (h.2.1 _ hp).1) (L.lt (h.2.1 _ hq).1)).mpr h1
  · refine T.up.imp_of_mem fun {p q} hp hq h1 => ?_
    have hp' := T.new p hp
    have hq' := T.new q hq
    rcases hw.poTotal p.1 q.1 p.2 q.2 (Nat.ne_of_lt h1) (ev p hp) (ev q hq) (hp'.2.1.trans hq'.2.1.symm)
      (owing_hw hp'.2.2) (owing_hw hq'.2.2) with h2 | h2
    · exact .po h2
    · exact absurd (hw.hbForward _ _ (.po h2)) (Nat.lt_asymm h1)
  · have hq' := T.new q hq
    obtain ⟨h1, h2⟩ := h.2.1 p hp
    have hlt : p.1 < q.1 := Nat.lt_of_lt_of_le (L.lt h1) hq'.1
    rcases h2 with h2 | h2
    · rcases hw.poTotal p.1 q.1 p.2 q.2 (Nat.ne_of_lt hlt) (L.old h1) (ev q hq) (h2.1.trans hq'.2.1.symm) h2.2
        (owing_hw hq'.2.2) with h3 | h3
      · exact .po h3
      · exact absurd (hw.hbForward _ _ (.po h3)) (Nat.lt_asymm hlt)
    · exact hw.crashOut p.1 q.1 (h2.imp (fun h => by rw [L.old h1, h]) fun h => by rw [L.old h1, h])
        ⟨_, ev q hq⟩ hlt

/-- What the events of a program context keep to, besides the code. -/
def Kept.Inside (x : Execution) (c : Ctx) (evs : List (Nat × Ev)) : Prop :=
  (c ≠ 0 → ∀ p ∈ evs, p.2 ≠ .crash ∧ p.2 ≠ .crashWarm → ∃ s c₀ d,
    x.event s = some (.spawn c₀ c d) ∧ Hb x s p.1 ∧ ¬ x.CrashBetween s p.1) ∧
  (∀ j c₀ hs shp, x.event j = some (.preempt c₀ c hs shp) → ∀ p ∈ evs, j < p.1 →
    (∃ m, p.2 = .recv c m) ∨ p.2 = .crash ∨ p.2 = .crashWarm ∨ (∃ k, j < k ∧
      k < p.1 ∧ (x.event k = some .crash ∨ x.event k = some .crashWarm)) ∨
    (∃ c' d, p.2 = .clockJump c' d) ∨ p.2 = .resetDev c) ∧
  ∀ j c₀ hs shp, x.event j = some (.preempt c₀ c hs shp) → ∀ p ∈ evs, p.1 < j →
    (∀ q ∈ evs, p.1 < q.1 → q.1 < j → ∃ m, q.2 = .recv c m) →
    (∃ m, p.2 = .recv c m) ∨ p.2 = .crash ∨ p.2 = .crashWarm ∨ (∃ cell w, p.2 = .touch c cell w) ∨
    (∃ pc n cell w sc ds, p.2 = .spec c pc n cell w sc ds) ∨ (∃ pc r v h, p.2 = .glitch c pc r v h) ∨
    (∃ pc r v h npc, p.2 = .glitchPc c pc r v h npc) ∨
    p.2 = .resetDev c ∨ ∃ c' d, p.2 = .clockJump c' d

theorem Later.inside (L : Later x y) {d : Ctx} {evs : List (Nat × Ev)} (he : x.EventsOf d evs)
    (h : Kept.Inside x d evs) : Kept.Inside y d evs := by
  refine ⟨fun h1 p hp h2 => ?_, fun j c₀ hs shp h1 p hp h2 => ?_, fun j c₀ hs shp h1 => ?_⟩
  · obtain ⟨s, c₀, e, h3, h4, h5⟩ := h.1 h1 p hp h2
    have hp := L.lt (he.2.1 p hp).1
    exact ⟨s, c₀, e, L.old h3, (L.hb (L.lt h3) hp).mpr h4, fun h => h5 ((L.crashB (L.lt h3) hp).mp h)⟩
  · simp only [L.ev]
    exact h.2.1 j c₀ hs shp (L.ev.mp h1) p hp h2
  · exact h.2.2 j c₀ hs shp (L.ev.mp h1)

/-- The new events keep to it too, where the context is started and has not ended since the last crash. -/
theorem Later.inside_own (L : Later x y) (T : Tail x y c D) (hs : x.StartedThisStart c) (hn : x.NotEnded c)
    {evs : List (Nat × Ev)} (he : x.EventsOf c evs) (h : Kept.Inside x c evs) : Kept.Inside y c (evs ++ D) := by
  have h' := L.inside he h
  refine ⟨fun h1 p hp h2 => ?_, fun j c₀ hs shp h1 p hp h2 => ?_, fun j c₀ hs shp h1 p hp h2 h3 => ?_⟩
  · rcases List.mem_append.mp hp with hp | hp
    · exact h'.1 h1 p hp h2
    · obtain ⟨s, c₀, d, h3, h4⟩ := hs.resolve_left h1
      have hp' := T.new p hp
      have hsp := Nat.lt_of_lt_of_le (L.lt h3) hp'.1
      refine ⟨s, c₀, d, L.old h3, .sw (Or.inr (Or.inr (Or.inl ⟨c₀, c, d, p.2, hsp, L.old h3,
        (T.mem _ _ hp'.1).mpr hp, hp'.2.1, owing_hw hp'.2.2⟩))), ?_⟩
      rintro ⟨k, h5, h6, _⟩
      rw [L.ev, L.ev] at h5
      exact h5.elim (h4 k (L.forward _ _ h6)).1 (h4 k (L.forward _ _ h6)).2
  · rcases List.mem_append.mp hp with hp | hp
    · exact h'.2.1 j c₀ hs shp h1 p hp h2
    · obtain ⟨k, h3, h4⟩ := hn j shp (Or.inr ⟨c₀, hs, shp, L.ev.mp h1⟩)
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨k, h3, Nat.lt_of_lt_of_le (L.ltc h4) (T.new p hp).1, ?_⟩)))
      rw [L.ev, L.ev]
      exact h4
  · rcases List.mem_append.mp hp with hp | hp
    · exact h'.2.2 j c₀ hs shp h1 p hp h2 fun q hq => h3 q (List.mem_append_left _ hq)
    · exact absurd (Nat.lt_of_le_of_lt (T.new p hp).1 h2) (Nat.lt_asymm (L.lt (L.ev.mp h1)))

end

/-- Where a context stands at the end of its events, it has not ended if no end of it stands without a later crash. -/
theorem not_stopped {x : Execution} {c : Ctx} {evs : List (Nat × Ev)} (hx : x.WellFormed) (he : x.EventsOf c evs)
    (hn : x.NotEnded c) : ¬ StoppedIn c evs := by
  rintro ⟨pre, i, shp, tail, rfl, ht⟩
  obtain ⟨k, h1, h2⟩ := hn i shp (Or.inl (he.2.1 _ (List.mem_append_right _ List.mem_cons_self)).1)
  obtain ⟨e, h3, h4⟩ : ∃ e, x.event k = some e ∧ (e = .crash ∨ e = .crashWarm) :=
    h2.elim (fun h => ⟨_, h, Or.inl rfl⟩) fun h => ⟨_, h, Or.inr rfl⟩
  have h5 := he.1 k e h3 (Or.inr h4)
  rcases List.mem_append.mp h5 with h5 | h5
  · have := (List.pairwise_append.mp he.2.2).2.2 _ h5 _ List.mem_cons_self
    exact absurd (hx.hbForward _ _ this) (Nat.lt_asymm h1)
  · rcases List.mem_cons.mp h5 with h5 | h5
    · cases h5
      exact Nat.lt_irrefl _ h1
    · exact h4.elim (ht _ h5).1 (ht _ h5).2.1

end Gabbro.Core.Axiomatic
