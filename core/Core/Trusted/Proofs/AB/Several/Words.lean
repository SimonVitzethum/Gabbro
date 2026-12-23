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

/-- The event writes the value `v` to the word `l`. -/
def Ev.Sets (l v : Nat) : Ev → Prop
  | .access _ e _ _ => e.kind.writes = true ∧ e.loc = l ∧ e.value = v
  | _ => False

/-- The word `l` holds `v` before event `n`: the value of its last write by index, or zero where there is none. -/
def Execution.Last (x : Execution) (n l v : Nat) : Prop :=
  (∃ w e, w < n ∧ x.event w = some e ∧ e.Sets l v ∧
    ∀ w' e' v', w < w' → w' < n → x.event w' = some e' → ¬ e'.Sets l v') ∨
  (v = 0 ∧ ∀ w' e' v', w' < n → x.event w' = some e' → ¬ e'.Sets l v')

/-- The words stand as the writes before event `n` left them. -/
def Words (x : Execution) (n : Nat) (word : Nat → Nat) : Prop := ∀ l, x.Last n l (word l)

/-- Before event `n` two accesses of one word, one of which writes, are ordered as their indices. -/
def Execution.Ordered (x : Execution) (n : Nat) : Prop :=
  ∀ a b h e u d h' e' u' d', a < b → b < n → x.event a = some (.access h e u d) →
    x.event b = some (.access h' e' u' d') → e.loc = e'.loc → (e.kind.writes = true ∨ e'.kind.writes = true) → Hb x a b

variable {x : Execution} {n : Nat} {word : Nat → Nat}

theorem Track.orders {run : Run} {ix : List Nat} (T : Track x n run ix) (hw : x.WellFormed)
    (hh : x.handoff = canonicalHandoff x.event) (hP : ∀ i e, x.event i = some e → e.Shared) {init : State}
    (hr : ∀ i j, ¬ StepRace init run i j) : x.Ordered n := by
  intro a b h e u d h' e' u' d' h1 h2 h3 h4 h5 h6
  by_cases hc : e.ctx = e'.ctx
  · exact hw.hbSame h3 h4 hc rfl rfl h1
  · exact T.ordered hw hh hP hr h3 h4 h1 h2 hc h5 h6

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

theorem Words.put (W : Words x n word) {h : Handle} {e : Event} {u : Option Nat} {d : Nat}
    (he : x.event n = some (.access h e u d)) (hk : e.kind.writes = true) :
    Words x (n + 1) (upd word e.loc e.value) := by
  intro l
  show x.Last (n + 1) l (if l = e.loc then e.value else word l)
  by_cases hl : l = e.loc
  · rw [if_pos hl]
    exact .inl ⟨n, _, Nat.lt_succ_self n, he, ⟨hk, hl.symm, rfl⟩, fun _ _ _ h1 h2 =>
      absurd h2 (Nat.not_lt.mpr h1)⟩
  · rw [if_neg hl]
    have h1 : ∀ w' e' v', w' = n → x.event w' = some e' → ¬ e'.Sets l v' := by
      rintro w' e' v' rfl h2 h3
      cases he.symm.trans h2
      exact hl h3.2.1.symm
    rcases W l with ⟨w, e₀, h2, h3, h4, h5⟩ | ⟨h2, h3⟩
    · refine .inl ⟨w, e₀, Nat.lt_succ_of_lt h2, h3, h4, fun w' e' v' h6 h7 h8 => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h7 with h9 | h9
      · exact h5 w' e' v' h6 h9 h8
      · exact h1 w' e' v' h9 h8
    · refine .inr ⟨h2, fun w' e' v' h7 h8 => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h7 with h9 | h9
      · exact h3 w' e' v' h9 h8
      · exact h1 w' e' v' h9 h8

/-- The source a plain execution names is a plain write of the word. -/
theorem Runtime.source (hr : Runtime x) (hP : ∀ i e, x.event i = some e → e.Shared) {j i : Nat} {h : Handle} {e : Event}
    {a : Option Nat} {d : Nat} (he : x.event j = some (.access h e a d)) (hs : e.rf = some i) :
    ∃ h' e' a' d', x.event i = some (.access h' e' a' d') ∧ e'.kind.writes = true ∧ e'.loc = e.loc ∧ i < j := by
  rcases hr.readsFrom j h e a d i he hs with ⟨h', e', a', d', h1, h2, h3, h4, -⟩ | ⟨h1, -⟩ | ⟨_, h1, -⟩ |
    ⟨_, _, _, _, h1, -⟩ | ⟨_, _, _, _, h1, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, h1, -⟩ | ⟨h1, -⟩
  · exact ⟨h', e', a', d', h1, h2, h3, h4⟩
  · rcases h1 with ⟨_, _, _, _, _, _, _, _, _, _, _, h1, -⟩ | ⟨_, _, h1, -⟩ <;> exact (hP _ _ h1).elim
  · exact (hP _ _ h1).elim
  · exact (hP _ _ h1).elim
  · exact (hP _ _ h1).elim
  · exact (hP _ _ h1).elim
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, h1, -⟩ := h1
    exact (hP _ _ h1).elim

/-- What an access of a plain execution gives its word. -/
theorem Execution.value_of (hP : ∀ i e, x.event i = some e → e.Shared) {i l v : Nat} {h : Handle} {e : Event}
    {a : Option Nat} {d : Nat} (he : x.event i = some (.access h e a d)) (hv : x.UpdateValue i l v) : e.value = v := by
  rcases hv with ⟨_, _, _, _, h1, h2⟩ | ⟨⟨_, _, _, _, _, _, _, _, _, _, _, h1⟩ | ⟨_, _, h1⟩, -⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, h1, -⟩ | ⟨_, h1, -⟩ | ⟨_, h1⟩ | ⟨_, _, _, _, h1, -⟩ | ⟨_, _, _, _, h1, -⟩ |
    ⟨_, _, h1, -⟩
  · cases he.symm.trans h1
    exact h2
  · cases he.symm.trans h1
  · cases he.symm.trans h1
  · cases he.symm.trans h1
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, h1, -⟩ := h1
    cases he.symm.trans h1
  · cases he.symm.trans h1
  · cases he.symm.trans h1
  · cases he.symm.trans h1
  · cases he.symm.trans h1

/-- A read returns the value the last write of its word before it left there. -/
theorem Words.read (W : Words x n word) (hr : Runtime x) (hu : x.Up) (hP : ∀ i e, x.event i = some e → e.Shared)
    (hO : x.Ordered (n + 1)) (hd : x.durRegion = none) {h : Handle} {e : Event} {a : Option Nat} {d v : Nat}
    (he : x.event n = some (.access h e a d)) (hk : e.kind = .read) (hv : ReadValue x e.loc e.rf v) :
    v = word e.loc := by
  have hk' : e.kind ≠ .write := by rw [hk]; exact nofun
  have calm : ∀ u, x.SurelySurvives u e.loc n := fun u k h1 => absurd h1 (hu k)
  -- a write of the word before the read is ordered with it
  have before : ∀ w e', w < n → x.event w = some e' → ∀ v', e'.Sets e.loc v' → x.Updates w e.loc ∧ Hb x w n := by
    intro w e' h1 h2 v' h3
    cases e' with
    | access h' ev a' d' =>
      exact ⟨.inl (.inl ⟨h', ev, a', d', h2, h3.1, h3.2.1⟩),
        hO w n _ _ _ _ _ _ _ _ h1 (Nat.lt_succ_self n) h2 he h3.2.1 (.inl h3.1)⟩
    | _ => exact h3.elim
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
    obtain ⟨h', e', a', d', h1, h2, h3, h4⟩ := hr.source hP he hs
    have h5 : e'.value = v := x.value_of hP h1 hv
    rcases W e.loc with ⟨w, e₀, h6, h7, h8, h9⟩ | ⟨-, h6⟩
    · rcases Nat.lt_trichotomy r w with h10 | rfl | h10
      · -- a later write lies between: coherence refuses the source
        obtain ⟨h11, h12⟩ := before w e₀ h6 h7 _ h8
        have h13 : Hb x r w := by
          cases e₀ with
          | access g ev b k =>
            exact hO r w _ _ _ _ _ _ _ _ h10 (Nat.lt_succ_of_lt h6) h1 h7 (h3.trans h8.2.1.symm) (.inl h2)
          | _ => exact h8.elim
        exact absurd (calm w) ((hr.coherent n h e a d r he hs).2 w h11 h13 h12)
      · cases h1.symm.trans h7
        exact h5.symm.trans h8.2.2
      · exact absurd ⟨h2, h3, rfl⟩ (h9 r _ _ h10 h4 h1)
    · exact absurd ⟨h2, h3, rfl⟩ (h6 r _ _ h4 h1)

end Gabbro.Core.Axiomatic
