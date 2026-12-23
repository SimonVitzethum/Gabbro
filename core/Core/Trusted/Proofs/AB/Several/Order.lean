module

public import Core.Trusted.Proofs.AB.Several.Track

/-
  Happens-before of a tracked run is happens-before of the execution (`Track.hb`), and a run without a race leaves no
  race in the execution (`Track.ordered`).
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {x : Execution} {n : Nat} {run : Run} {ix : List Nat}

/-- A synchronisation of the run is one of the execution, or lies inside one instruction. -/
theorem Track.sync (T : Track x n run ix) (hh : x.handoff = canonicalHandoff x.event)
    (hP : ∀ i e, x.event i = some e → e.Shared) {i j a b : Nat} (h : stepSync run i j) (ha : ix[i]? = some a)
    (hb : ix[j]? = some b) : a = b ∨ Hb x a b := by
  obtain ⟨hij, h⟩ := h
  rcases Nat.lt_or_eq_of_le (T.le ha hb hij) with hab | hab
  swap
  · exact .inl hab
  refine .inr (.sw ?_)
  have none : ∀ {k : Nat} {st : Step}, run[k]? = some st → st.tracked = false → False := fun h1 h2 => by
    rw [T.tracked h1] at h2; cases h2
  rcases h with ⟨c, c', l, r, h1, h2, h3⟩ | ⟨c, c', d, s, h1, h2, h3⟩ | ⟨c, c', shp, h1, h2, -⟩ | ⟨-, h1 | h1⟩ |
    ⟨h1 | h1, -⟩ | ⟨_, _, _, h1, -⟩ | ⟨_, _, _, _, _, _, _, _, h1, -⟩ | ⟨c, c', l, h1, h2⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, h1, -, -, h2, -⟩ | ⟨_, _, _, _, h1, -⟩ | ⟨_, _, _, _, h1, -⟩ |
    ⟨_, _, _, _, _, _, _, _, -, h1, -⟩ | ⟨_, _, _, _, _, _, h1, -⟩ | ⟨_, _, _, _, _, _, _, _, h1, -⟩ |
    ⟨_, _, _, _, _, _, _, h1, -⟩ | ⟨_, _, _, _, h1, -⟩ | ⟨_, _, _, _, h1, -⟩ | ⟨_, _, _, _, _, h1, -⟩ |
    ⟨_, _, _, _, _, _, h1, -⟩ | ⟨_, _, _, _, _, h1, -⟩
  -- a lock from a release to the next acquisition
  · obtain ⟨_, h4, h5⟩ := T.does h1 ha id
    obtain ⟨_, h6, h7⟩ := T.does h2 hb id
    cases h5
    cases h7
    refine .inr (.inl ?_)
    rw [hh]
    refine ⟨hab, .inl ⟨c, c', l, r, h4, h6, fun k h8 h9 c'' r' => ⟨fun h => ?_, fun h => ?_⟩⟩⟩ <;>
    · obtain ⟨k', _, h10, h11, h12⟩ := T.event k _ (Nat.lt_trans h9 (T.below b (List.mem_of_getElem? hb))) h rfl
      cases h12
      have h13 := h3 k' (T.lt ha h11 h8) (T.lt h11 hb h9) c'' r'
      first | exact h13.1 h10 | exact h13.2 h10
  -- a start to the steps of the started context
  · obtain ⟨_, h4, h5⟩ := T.does h1 ha id
    cases h5
    obtain ⟨e, h6, h7, -, h8, -⟩ := T.step j s b h2 hb
    exact .inr (.inr (.inl ⟨c, c', d, e, hab, h4, h6, h7.symm.trans h3, h8⟩))
  -- an end to a join
  · obtain ⟨_, h4, h5⟩ := T.does h1 ha id
    obtain ⟨_, h6, h7⟩ := T.does h2 hb id
    cases h5
    cases h7
    exact .inr (.inr (.inr (.inl ⟨c, c', shp, h4, h6, hab⟩)))
  · exact (none h1 rfl).elim
  · exact (none h1 rfl).elim
  · exact (none h1 rfl).elim
  · exact (none h1 rfl).elim
  · exact (none h1 rfl).elim
  · exact (none h1 rfl).elim
  -- two waits for one lock
  · obtain ⟨_, h4, h5⟩ := T.does h1 ha id
    obtain ⟨_, h6, h7⟩ := T.does h2 hb id
    cases h5
    cases h7
    refine .inr (.inl ?_)
    rw [hh]
    exact ⟨hab, .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨c, c', l, h4, h6⟩))))))⟩
  -- a releasing write to an acquiring read: no access is atomic
  · obtain ⟨_, h4, h5⟩ := T.does h1 ha id
    cases h5 with
    | access _ _ _ _ h6 =>
      rw [← h6, (hP _ _ h4).1] at h2
      cases h2
  all_goals exact (none h1 rfl).elim

/-- Happens-before of the run is happens-before of the execution. -/
theorem Track.hb (T : Track x n run ix) (hw : x.WellFormed) (hh : x.handoff = canonicalHandoff x.event)
    (hP : ∀ i e, x.event i = some e → e.Shared) {i j : Nat} (h : StepHb run i j) :
    ∀ {a b : Nat}, ix[i]? = some a → ix[j]? = some b → a = b ∨ Hb x a b := by
  induction h with
  | @po i j s t h1 h2 h3 h4 h5 h6 =>
    intro a b ha hb
    rcases Nat.lt_or_eq_of_le (T.le ha hb h1) with hab | hab
    · obtain ⟨e, h7, h8, -, h9, -⟩ := T.step i s a h2 ha
      obtain ⟨e', h10, h11, -, h12, -⟩ := T.step j t b h3 hb
      exact .inr (hw.hbSame h7 h10 (h8.symm.trans (h4.trans h11)) h9 h12 hab)
    · exact .inl hab
  | sync h1 => exact fun ha hb => T.sync hh hP h1 ha hb
  | @trans i j k h1 h2 ih1 ih2 =>
    intro a b ha hb
    have hk : k < ix.length := (List.getElem?_eq_some_iff.mp hb).1
    have hj := List.getElem?_eq_getElem (l := ix) (Nat.lt_trans (stepHb_lt h2) hk)
    rcases ih1 ha hj with rfl | h3
    · exact ih2 hj hb
    · rcases ih2 hj hb with h4 | h4
      · rw [← h4]
        exact .inr h3
      · exact .inr (.trans h3 h4)

/-- Two accesses of different contexts to one word, one of which writes, are ordered in the execution as the race
    freedom of the run orders them. -/
theorem Track.ordered (T : Track x n run ix) (hw : x.WellFormed) (hh : x.handoff = canonicalHandoff x.event)
    (hP : ∀ i e, x.event i = some e → e.Shared) {init : State} (hr : ∀ i j, ¬ StepRace init run i j) {a b : Nat}
    {h h' : Handle} {e e' : Event} {u u' : Option Nat} {d d' : Nat} (ha : x.event a = some (.access h e u d))
    (hb : x.event b = some (.access h' e' u' d')) (hab : a < b) (hbn : b < n) (hc : e.ctx ≠ e'.ctx)
    (hl : e.loc = e'.loc) (hk : e.kind.writes = true ∨ e'.kind.writes = true) : Hb x a b := by
  obtain ⟨i, _, h1, h2, h3⟩ := T.event a _ (Nat.lt_trans hab hbn) ha rfl
  obtain ⟨j, _, h4, h5, h6⟩ := T.event b _ hbn hb rfl
  cases h3 with
  | access c1 c2 c3 c4 c5 =>
    cases h6 with
    | access g1 g2 g3 g4 g5 =>
      refine Classical.byContradiction fun hn => hr i j (.inl ⟨_, _, _, _, _, _, _, _, _, _, h1, h4,
        ⟨c4.symm.trans (hl.trans g4), fun h => hc (by rw [c2, g2, ← c1, ← g1, h]), ?_⟩, .inl ?_, fun h => ?_,
        fun h => ?_⟩)
      · rw [← c3, ← g3]; exact hk
      · rw [← c5, (hP _ _ ha).1]; rfl
      · rcases T.hb hw hh hP h h2 h5 with h7 | h7
        · exact absurd hab (by rw [h7]; exact Nat.lt_irrefl _)
        · exact hn h7
      · rcases T.hb hw hh hP h h5 h2 with h7 | h7
        · exact absurd hab (by rw [h7]; exact Nat.lt_irrefl _)
        · exact absurd (hw.hbForward _ _ h7) (Nat.not_lt.mpr (Nat.le_of_lt hab))

end Gabbro.Core.Axiomatic
