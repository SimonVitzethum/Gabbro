module

public import Core.Trusted.Proofs.Ideal.MoveB.Words

/-
  What the quiet event and the neighbour it passes read: neither changes a word or a cell the other reads (`Passing`),
      so
  each reads after the exchange what it read before, the label of fresh contents and of a cell included.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

open Gabbro.Core.Ref

variable {x y : Execution} {f : Nat → Nat} {m o : Nat} {c : Ctx}

/-- The words an event reads or writes by itself. -/
def Ev.words : Ev → Nat → Prop
  | .access _ e _ _, l => l = e.loc
  | .ctEq _ a b _ _ _ _, l => l = a.base ∨ l = b.base
  | .crypto _ _ (some (n, _)) _ _ _ _, l => l = n
  | _, _ => False

/-- The handles whose cells give the label of what an event reads. -/
def Ev.labels : Ev → Handle → Prop
  | .access h _ _ _, h' => h' = h
  | .ctEq _ a b _ _ _ _, h' => h' = a ∨ h' = b
  | _, _ => False

/-- Event `k` leaves the word `l` alone: no update, no fresh cell over it, no drain of it, no crash. -/
structure Leaves (x : Execution) (k l : Nat) : Prop where
  noUpdate : ¬ x.Updates k l
  noCell : ∀ d base size gen owner label kind purpose du ly shp content,
    x.event k = some (.allocFresh d base size gen owner label kind purpose du ly shp content) →
      ¬ (base ≤ l ∧ l < base + size)
  noDrain : x.event k ≠ some (.drainDev l)
  up : ¬ Fell x k

/-- Event `k` leaves the record of the cell of `h` alone. -/
structure Spares (x : Execution) (k : Nat) (h : Handle) : Prop where
  record : ∀ C, Execution.cellsStep (x.event k) C h.base = C h.base
  noCell : ∀ s ow l kd p, ¬ x.Created k h.base s h.gen ow l kd p

/-- The two neighbours leave alone what the other reads. -/
structure Passing (x : Execution) (m o : Nat) : Prop where
  word : ∀ q l, x.event m = some q → q.words l → Leaves x o l
  cell : ∀ q h, x.event m = some q → q.labels h → Spares x o h
  back : ∀ q l, x.event o = some q → q.words l → ¬ x.Updates m l
  both : ∀ l, x.Updates m l → ¬ x.Updates o l

theorem Level.wholeAt_back (L : Level x y f m o c) {u : Nat} (h : y.WholeAt u) : x.WholeAt (f u) :=
  fun hh e a d h1 => by
    have h2 := L.some_ h1
    rw [L.inv] at h2
    obtain ⟨e', a', h3, h4⟩ : ∃ e' a', y.event u = some (.access hh e' a' d) ∧ e'.part = e.part := ⟨_, _, h2, rfl⟩
    exact h4 ▸ h _ _ _ _ h3

/-- Fresh contents before an event are so at its new place, when the events before it stay before it, but for some that
    leave the word alone. -/
theorem Level.freshIn (L : Level x y f m o c) {j l : Nat} (hA : ∀ u, x.FreshAt u l → u < j → f u < f j)
    (hB : ∀ k, k < f j → f k < j ∨ Leaves y k l)
    (hC : ∀ u, x.FreshAt u l → x.Updates m l → f u < f m → u < m) (h : x.FreshIn j l) : y.FreshIn (f j) l := by
  obtain ⟨u, h1, h2, h3, h4⟩ := h
  obtain ⟨h5, h6⟩ := L.freshAt h1
  have between : ∀ {k}, f u < k → k < f j → Leaves y k l ∨ (f k = m ∨ u < f k ∧ f k < j) := by
    intro k a1 a2
    rcases hB k a2 with a3 | a3
    · by_cases a4 : f k = m
      · exact Or.inr (Or.inl a4)
      · rw [← L.inv k] at a1
        exact Or.inr (Or.inr ⟨(L.lt_iff h6 a4).mp a1, a3⟩)
    · exact Or.inl a3
  refine ⟨f u, h5, hA u h1 h2, fun k a1 a2 => ?_, fun w a1 a2 => ⟨fun a3 aw a4 => ?_, ?_, ?_⟩⟩
  · rcases between a1 a2 with a3 | a3 | ⟨a3, a4⟩
    · exact ⟨fun h => a3.up (Or.inl h), fun h => a3.up (Or.inr h)⟩
    · exact ⟨fun h => (L.back h rfl rfl).2 a3, fun h => (L.back h rfl rfl).2 a3⟩
    · exact ⟨fun h => (h3 _ a3 a4).1 (L.back h rfl rfl).1, fun h => (h3 _ a3 a4).2 (L.back h rfl rfl).1⟩
  · rcases hB w a2 with a5 | a5
    · have a6 : u < f w := by
        rcases Nat.lt_trichotomy u (f w) with a6 | a6 | a6
        · exact a6
        · rw [a6, L.inv] at a1; exact (Nat.lt_irrefl _ a1).elim
        · by_cases a7 : f w = m
          · have a8 := L.inv w
            rw [a7] at a8
            have a9 := hC u h1 (by rw [← a7]; exact L.updates_back a4) (by rw [a8]; exact a1)
            omega
          · have a8 := (L.lt_iff a7 h6).mpr a6
            rw [L.inv] at a8
            omega
      exact (h4 _ a6 a5).1 (fun l' a7 => a3 l' (by have := L.same rfl a7; rw [L.inv] at this; exact this))
        (L.wholeAt_back aw) (L.updates_back a4)
    · exact a5.noUpdate a4
  · intro d b s g ow lb kd p du ly sh n a3
    obtain ⟨a4, a5⟩ := L.back a3 rfl rfl
    rcases between a1 a2 with a6 | a6 | ⟨a6, a7⟩
    · exact a6.noCell _ _ _ _ _ _ _ _ _ _ _ _ a3
    · exact (a5 a6).elim
    · exact (h4 _ a6 a7).2.1 _ _ _ _ _ _ _ _ _ _ _ _ a4
  · intro l' a3 a4 w' hh ee b1 b2 b3 b4
    obtain ⟨a5, a5'⟩ := L.back a3 rfl rfl
    obtain ⟨b5, b6⟩ := L.back b1 rfl rfl
    rcases between a1 a2 with a6 | a6 | ⟨a6, a7⟩
    · exact (a6.noDrain (a4 ▸ a3)).elim
    · exact (a5' a6).elim
    · rw [← L.inv w'] at b4
      have b7 := b4
      rw [← L.inv w] at b7
      obtain ⟨k, d1, d2, d3⟩ := (h4 _ a6 a7).2.2 l' a5 a4 _ _ _ b5 b2 b3 ((L.lt_iff b6 a5').mp b7)
      have hk : k ≠ m := by
        rcases d3 with d3 | d3 | ⟨d, d3⟩ | ⟨_, _, v, d3, -⟩ <;> exact L.ne d3 rfl
      have d4 := (L.lt_iff b6 hk).mpr d1
      have d5 := (L.lt_iff hk a5').mpr d2
      rw [L.inv] at d4 d5
      refine ⟨f k, d4, d5, d3.imp (L.same rfl) (Or.imp (L.same rfl) (Or.imp (fun ⟨d, d3⟩ => ⟨d, L.same rfl d3⟩)
        fun ⟨h', e', v, d3, d6, d7, d8⟩ => ⟨h', e', v, L.same rfl d3, d6, d7, ?_⟩))⟩
      have d9 := (L.queued l hh ee b6 hk).2
      rw [L.inv] at d9
      exact d9.trans d8

namespace Exchanged

/-- The quiet event at its new place leaves a word alone that it does not update. -/
theorem quiet_leaves (K : Exchanged x y f m o c) {l : Nat} (h : ¬ x.Updates m l) : Leaves y o l := by
  obtain ⟨q, h1, h2, -⟩ := K.quiet
  have h3 := K.some_ h1
  rw [K.at_m] at h3
  have h4 : (q.recite (cite f m)).still = true := (Ev.recite_still _ _).trans h2
  have no : ∀ {e : Ev}, e.still = false → y.event o ≠ some e := fun h5 h6 => by
    cases h3.symm.trans h6
    exact Bool.false_ne_true (h5.symm.trans h4)
  exact ⟨fun h5 => h (by have h6 := K.level.updates_back h5; rw [K.at_o] at h6; exact h6),
    fun _ _ _ _ _ _ _ _ _ _ _ _ h5 => (no rfl h5).elim, no rfl, fun h5 => h5.elim (no rfl) (no rfl)⟩

theorem freshIn (K : Exchanged x y f m o c) (hb : ∀ l, x.Updates m l → ¬ x.Updates o l) {j l : Nat}
    (h1 : j = m → Leaves x o l) (h2 : j = o → ¬ x.Updates m l) : y.FreshIn (f j) l ↔ x.FreshIn j l := by
  obtain ⟨hmo, hfm, hfo, hf⟩ := K.places
  have fresh : ∀ {u}, x.FreshAt u l → x.Updates u l := fun h => Or.inr (Or.inr (Or.inl h))
  constructor
  · intro h
    have h3 := K.level.symm.freshIn (j := f j) (l := l) (fun u h4 h5 => ?_) (fun k h4 => ?_) (fun u h4 h5 h6 => ?_) h
    · rw [K.inv] at h3; exact h3
    · rw [← K.inv u] at h5
      refine (K.lt _ _ (fun ⟨h6, _⟩ => ?_) fun ⟨h6, h7⟩ => ?_).mp h5 |> fun h8 => by rw [K.inv]; exact h8
      · obtain ⟨h7, h8⟩ := K.level.symm.freshAt h4
        exact h8 (by rw [← h6, K.inv])
      · exact (h1 h7).noUpdate (h6 ▸ fresh (K.level.symm.freshAt h4).1)
    · rw [K.inv] at h4
      by_cases h5 : k = o ∧ j = m
      · exact Or.inr (h5.1 ▸ h1 h5.2)
      · exact Or.inl (K.lt_of h5 h4)
    · have h7 := (K.level.symm.freshAt h4).1
      have h8 : x.Updates m l := by have h9 := K.level.updates_back h5; rw [K.inv] at h9; exact h9
      rw [K.inv] at h6
      by_cases h9 : f u = o
      · exact (hb l h8 (h9 ▸ fresh h7)).elim
      · obtain ⟨h10, h11⟩ := K.before h6 h9
        rw [K.inv] at h10
        rw [hfm, h10]
        exact h11
  · refine K.level.freshIn (fun u h4 h5 => K.lt_of (fun ⟨h6, h7⟩ => (h1 h7).noUpdate (h6 ▸ fresh h4)) h5) (fun k h4 =>
      ?_)
      fun u h4 h5 h6 => ?_
    · by_cases h5 : f k = m ∧ j = o
      · refine Or.inr ?_
        rw [← K.inv k, h5.1, hfm]
        exact K.quiet_leaves (h2 h5.2)
      · by_cases h6 : f k = o ∧ j = m
        · rw [← K.inv k, h6.1, h6.2, hfm, hfo] at h4
          omega
        · rw [← K.inv k] at h4
          exact Or.inl ((K.lt _ _ h5 h6).mp h4)
    · rw [hfm] at h6
      have h7 := hf (f u) (by omega) (by omega)
      rw [K.inv] at h7
      omega

theorem wordLabel (K : Exchanged x y f m o c) (hb : ∀ l, x.Updates m l → ¬ x.Updates o l) {j l : Nat} (lb : Nat)
    (h1 : j = m → Leaves x o l) (h2 : j = o → ¬ x.Updates m l) : y.wordLabel (f j) l lb = x.wordLabel j l lb := by
  unfold Execution.wordLabel
  have h := K.freshIn hb h1 h2
  by_cases h3 : x.FreshIn j l
  · rw [if_pos h3, if_pos (h.mpr h3)]
  · rw [if_neg h3, if_neg fun h4 => h3 (h.mp h4)]

/-- The label of a cell the neighbour leaves alone. -/
theorem cellLabel (K : Exchanged x y f m o c) {h : Handle} {j lb : Nat} (hs : j = m → Spares x o h)
    (hc : x.CellLabel j h lb) : y.CellLabel (f j) h lb := by
  by_cases hj : j = m
  · obtain ⟨hmo, hfm, hfo, hf⟩ := K.places
    have S := hs hj
    have h1 : x.cellsAt m h.base = x.cellsAt o h.base := by rw [hmo]; exact S.record _
    have h2 : y.cellsAt o h.base = x.cellsAt o h.base := by
      have h3 := congrFun (K.cells (k := o) (by omega)) h.base
      rw [hfo, hmo] at h3
      rw [← h3]
      obtain ⟨q, h4, h5, -⟩ := K.quiet
      have h6 := K.some_ h4
      rw [hfm] at h6
      show _ = Execution.cellsStep (y.event o) (y.cellsAt o) h.base
      rw [h6]
      cases q <;> first | rfl | cases h5
    have h3 := h2.trans h1.symm
    rw [hj] at hc ⊢
    rw [hfm]
    rcases hc with ⟨a, s, ow, k, p, st, h4, h5, h6⟩ | ⟨h4, h5⟩
    · obtain ⟨h7, h8⟩ := K.before h4 fun h => S.noCell _ _ _ _ _ (h ▸ h5)
      have h9 := (K.level.created h5).1
      rw [h7] at h9
      exact Or.inl ⟨a, s, ow, k, p, st, h8, h9, by rw [h3]; exact h6⟩
    · refine Or.inr ⟨fun a s ow l k p st ⟨h7, h8, h9⟩ => ?_, h5⟩
      have h10 := (K.level.symm.created h8).1
      rw [hf a (by omega) (by omega)] at h10
      exact h4 a s ow l k p st ⟨by omega, h10, by rw [← h3]; exact h9⟩
  · exact K.level.cellLabel hj hc

end Exchanged

end Gabbro.Core.Axiomatic
