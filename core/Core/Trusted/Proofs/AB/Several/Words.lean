module

public import Core.Trusted.Proofs.AB.Several.Order
public import Core.Trusted.Proofs.AB.Several.Turn

/-
  The words of A beside an execution of B with several contexts (`Words`): each holds what the last write of it before
  an index wrote. Where the accesses of each word are ordered, a read of B returns that value (`Words.read`): the update
  it names, and the coherence of B, leave no other.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

/-- The word `l` holds `v` before event `n`: the value of its last write by index, or zero where there is none. -/
def Execution.Last (x : Execution) (n l v : Nat) : Prop :=
  (∃ w e, w < n ∧ x.event w = some e ∧ e.Sets l v ∧
    ∀ w' e' v', w < w' → w' < n → x.event w' = some e' → ¬ e'.Sets l v') ∨
  (v = 0 ∧ ∀ w' e' v', w' < n → x.event w' = some e' → ¬ e'.Sets l v')

/-- The words stand as the writes before event `n` left them. -/
def Words (x : Execution) (n : Nat) (word : Nat → Nat) : Prop := ∀ l, x.Last n l (word l)

variable {x : Execution} {n : Nat} {word : Nat → Nat}

theorem Words.start (x : Execution) : Words x 0 (fun _ => 0) :=
  fun _ => .inr ⟨rfl, fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩

theorem Words.keep (W : Words x n word) {e : Ev} (he : x.event n = some e) (h : ∀ l v, ¬ e.Sets l v) :
    Words x (n + 1) word := by
  intro l
  have h1 : ∀ w' e' v', w' = n → x.event w' = some e' → ¬ e'.Sets l v' := by
    rintro w' e' v' rfl h2
    cases he.symm.trans h2
    exact h l v'
  rcases W l with ⟨w, e₀, h2, h3, h4, h5⟩ | ⟨h2, h3⟩
  · refine .inl ⟨w, e₀, Nat.lt_succ_of_lt h2, h3, h4, fun w' e' v' h6 h7 h8 => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp h7 with h9 | h9
    · exact h5 w' e' v' h6 h9 h8
    · exact h1 w' e' v' h9 h8
  · refine .inr ⟨h2, fun w' e' v' h7 h8 => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp h7 with h9 | h9
    · exact h3 w' e' v' h9 h8
    · exact h1 w' e' v' h9 h8

/-- Each word an event sets is what it left there, and the others are as before. -/
theorem Words.renew (W : Words x n word) {e : Ev} (he : x.event n = some e) {word' : Nat → Nat}
    (h : ∀ l, e.Sets l (word' l) ∨ (word' l = word l ∧ ∀ v, ¬ e.Sets l v)) : Words x (n + 1) word' := by
  intro l
  rcases h l with h | ⟨h, hl⟩
  · exact .inl ⟨n, _, Nat.lt_succ_self n, he, h, fun _ _ _ h1 h2 => absurd h2 (Nat.not_lt.mpr h1)⟩
  · rw [h]
    have h1 : ∀ w' e' v', w' = n → x.event w' = some e' → ¬ e'.Sets l v' := by
      rintro w' e' v' rfl h2 h3
      cases he.symm.trans h2
      exact hl v' h3
    rcases W l with ⟨w, e₀, h2, h3, h4, h5⟩ | ⟨h2, h3⟩
    · refine .inl ⟨w, e₀, Nat.lt_succ_of_lt h2, h3, h4, fun w' e' v' h6 h7 h8 => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h7 with h9 | h9
      · exact h5 w' e' v' h6 h9 h8
      · exact h1 w' e' v' h9 h8
    · refine .inr ⟨h2, fun w' e' v' h7 h8 => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h7 with h9 | h9
      · exact h3 w' e' v' h9 h8
      · exact h1 w' e' v' h9 h8

theorem Words.put (W : Words x n word) {h : Handle} {e : Event} {u : Option Nat} {d : Nat}
    (he : x.event n = some (.access h e u d)) (hk : e.kind.writes = true) :
    Words x (n + 1) (upd word e.loc e.value) := by
  refine W.renew he fun l => ?_
  show Ev.Sets l (if l = e.loc then e.value else word l) _ ∨ (if l = e.loc then e.value else word l) = word l ∧ _
  by_cases hl : l = e.loc
  · rw [if_pos hl]
    exact .inl ⟨hk, hl.symm, rfl⟩
  · rw [if_neg hl]
    exact .inr ⟨rfl, fun _ h => hl h.2.1.symm⟩

/-- An event that sets a word is one that concerns it. -/
theorem Ev.Sets.on {e : Ev} {l v : Nat} (h : e.Sets l v) : e.On l := by
  cases e <;> first | exact h.elim | exact h.2.1 | exact h.1

/-- An event that sets a word updates it. -/
theorem Ev.Sets.updates {e : Ev} {l v : Nat} (h : e.Sets l v) (hd : x.durRegion = none) (he : x.event n = some e) :
    x.Updates n l := by
  cases e with
  | access h' ev a' d' => exact .inl (.inl ⟨h', ev, a', d', he, h.1, h.2.1⟩)
  | alloc =>
    refine .inr (.inl (.inl ⟨_, _, _, _, _, _, _, _, _, _, _, he, h.1.1, h.1.2, ?_⟩))
    rintro ⟨_, _, _, _, _, _, _, _, _, _, _, h1, -⟩
    rw [hd] at h1
    cases h1
  | _ => exact h.elim

/-- The source a plain execution names left the value it says in the word. -/
theorem Runtime.source (hr : Runtime x) (hP : ∀ i e, x.event i = some e → e.Shared) {j i : Nat} {h : Handle} {e : Event}
    {a : Option Nat} {d v : Nat} (he : x.event j = some (.access h e a d)) (hs : e.rf = some i)
    (hv : x.UpdateValue i e.loc v) : ∃ e', x.event i = some e' ∧ e'.Sets e.loc v ∧ i < j := by
  rcases hr.readsFrom j h e a d i he hs with ⟨h', e', a', d', h1, h2, h3, h4, -⟩ | ⟨h1, h2, -⟩ | ⟨_, h1, -⟩ |
    ⟨_, _, _, _, h1, -⟩ | ⟨_, _, _, _, h1, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, h1, -⟩ | ⟨h1, -⟩
  · refine ⟨_, h1, ⟨h2, h3, ?_⟩, h4⟩
    rcases hv with ⟨_, _, _, _, h5, h6⟩ | ⟨⟨_, _, _, _, _, _, _, _, _, _, _, h5⟩ | ⟨_, _, h5⟩, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, h5, -⟩ | ⟨_, h5, -⟩ | ⟨_, h5⟩ | ⟨_, _, _, _, h5, -⟩ | ⟨_, _, _, _, h5, -⟩ |
      ⟨_, _, h5, -⟩
    · cases h1.symm.trans h5
      exact h6
    · cases h1.symm.trans h5
    · cases h1.symm.trans h5
    · cases h1.symm.trans h5
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, h5, -⟩ := h5
      cases h1.symm.trans h5
    all_goals cases h1.symm.trans h5
  · rcases h1 with ⟨_, _, _, _, _, _, _, _, _, _, _, h1, h3, h4, -⟩ | ⟨_, _, h1, -⟩
    swap
    · exact (hP _ _ h1).elim
    refine ⟨_, h1, ⟨⟨h3, h4⟩, ?_⟩, h2⟩
    rcases hv with ⟨_, _, _, _, h5, h6⟩ | ⟨-, h5⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, h5, -⟩ | ⟨_, h5, -⟩ | ⟨_, h5⟩ | ⟨_, _, _, _, h5, -⟩ | ⟨_, _, _, _, h5, -⟩ |
      ⟨_, _, h5, -⟩
    · cases h1.symm.trans h5
    · exact h5
    · cases h1.symm.trans h5
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, h5, -⟩ := h5
      cases h1.symm.trans h5
    all_goals cases h1.symm.trans h5
  · exact (hP _ _ h1).elim
  · exact (hP _ _ h1).elim
  · exact (hP _ _ h1).elim
  · exact (hP _ _ h1).elim
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, h1, -⟩ := h1
    exact (hP _ _ h1).elim

/-- A read returns the value the last change of its word before it left there. -/
theorem Words.read (W : Words x n word) (hr : Runtime x) (hu : x.Up) (hP : ∀ i e, x.event i = some e → e.Shared)
    (hO : x.Ordered (n + 1)) (hd : x.durRegion = none) {h : Handle} {e : Event} {a : Option Nat} {d v : Nat}
    (he : x.event n = some (.access h e a d)) (hk : e.kind = .read) (hv : ReadValue x e.loc e.rf v) :
    v = word e.loc := by
  have hk' : e.kind ≠ .write := by rw [hk]; exact nofun
  have calm : ∀ u, x.SurelySurvives u e.loc n := fun u k h1 => absurd h1 (hu k)
  -- a change of the word before the read is ordered with it
  have before : ∀ w e', w < n → x.event w = some e' → ∀ v', e'.Sets e.loc v' → x.Updates w e.loc ∧ Hb x w n :=
    fun w e' h1 h2 v' h3 => ⟨h3.updates hd h2, hO w n _ _ _ h1 (Nat.lt_succ_self n) h2 he h3.on rfl (.inl ⟨_, h3⟩)⟩
  cases hs : e.rf with
  | none =>
    rw [hs] at hv
    have hz : v = 0 := by
      refine Eq.trans hv ?_
      unfold Execution.seedVal
      rw [hd]
    rcases W e.loc with ⟨w, e', h1, h2, h3, -⟩ | ⟨h1, -⟩
    · obtain ⟨h4, h5⟩ := before w e' h1 h2 _ h3
      exact absurd (calm w) (hr.fresh n h e a d he hk' hs w h4 h5)
    · rw [hz, h1]
  | some r =>
    rw [hs] at hv
    obtain ⟨e', h1, h2, h3⟩ := hr.source hP he hs hv
    rcases W e.loc with ⟨w, e₀, h6, h7, h8, h9⟩ | ⟨-, h6⟩
    · rcases Nat.lt_trichotomy r w with h10 | rfl | h10
      · -- a later change lies between: coherence refuses the source
        obtain ⟨h11, h12⟩ := before w e₀ h6 h7 _ h8
        have h13 : Hb x r w := hO r w _ _ _ h10 (Nat.lt_succ_of_lt h6) h1 h7 h2.on h8.on (.inl ⟨_, h2⟩)
        exact absurd (calm w) ((hr.coherent n h e a d r he hs).2 w h11 h13 h12)
      · cases h1.symm.trans h7
        cases e' with
        | access => exact h2.2.2.symm.trans h8.2.2
        | alloc => exact h2.2.trans h8.2.symm
        | _ => exact h2.elim
      · exact absurd h2 (h9 r _ _ h10 h3 h1)
    · exact absurd h2 (h6 r _ _ h3 h1)

end Gabbro.Core.Axiomatic
