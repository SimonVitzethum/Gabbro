module

public import Core.Trusted.Proofs.Model.CheckSound2

/-
  The records of a `Book` keep covering the reference state: after a step that keeps every per-step
  guarantee, the updated records cover the state after it.
-/

@[expose] public section

namespace Gabbro.Core.Model

open Gabbro.Core.Ref

theorem upd_map_ne {f : Loc → Option Cell} {g : Cell → Cell} {a b : Loc}
    (h : upd f a ((f a).map g) b ≠ none) : f b ≠ none := by
  intro hn
  apply h
  unfold upd
  split
  · next he =>
      subst he
      rw [hn]
      rfl
  · exact hn

/-- A cell present after a step was present before, or the step allocated it. -/
theorem cells_apply {s : State} {r : Step} {b : Loc} (h : (Step.apply s r).cells b ≠ none) :
    s.cells b ≠ none ∨ ∃ c size label kind purpose dur, r = .alloc c b size label kind purpose dur := by
  cases r with
  | alloc c base size label kind purpose dur =>
      by_cases hb : b = base
      · subst hb
        exact Or.inr ⟨c, size, label, kind, purpose, dur, rfl⟩
      · left
        have he : (Step.apply s (.alloc c base size label kind purpose dur)).cells b = s.cells b := by
          simp only [Step.apply, State.charge, upd, if_neg hb]
        rwa [he] at h
  | free c via dur =>
      exact Or.inl (upd_map_ne (g := fun (cell : Cell) => { cell with state := .freed }) h)
  | quarantine c via =>
      exact Or.inl (upd_map_ne (g := fun (cell : Cell) => { cell with state := .quarantined }) h)
  | revoke c via =>
      exact Or.inl (upd_map_ne (g := fun (cell : Cell) => { cell with state := .quarantined }) h)
  | takeBack c via =>
      exact Or.inl (upd_map_ne (g := fun (cell : Cell) => { cell with state := .quarantined }) h)
  | _ => exact Or.inl h

/-- A lock held after a step was held before, or the step acquired it. -/
theorem locks_apply {s : State} {r : Step} {l : Lock} (h : (Step.apply s r).locks l ≠ none) :
    s.locks l ≠ none ∨ ∃ c rank, r = .lockAcquire c l rank := by
  cases r with
  | lockAcquire c l0 rank =>
      by_cases hl : l = l0
      · subst hl
        exact Or.inr ⟨c, rank, rfl⟩
      · left
        have he : (Step.apply s (.lockAcquire c l0 rank)).locks l = s.locks l := by
          simp only [Step.apply, upd, if_neg hl]
        rwa [he] at h
  | lockRelease c l0 =>
      left
      by_cases hl : l = l0
      · subst hl
        exact absurd (by simp only [Step.apply, upd, if_pos rfl, ↓reduceIte]) h
      · have he : (Step.apply s (.lockRelease c l0)).locks l = s.locks l := by
          simp only [Step.apply, upd, if_neg hl]
        rwa [he] at h
  | _ => exact Or.inl h

/-- A word that differs from its durable image after a step differed before, or lies in a range the step
    adds to the records. -/
theorem dirty_apply {s : State} {k : Book} {r : Step} {l : Loc}
    (h : (Step.apply s r).word l ≠ (Step.apply s r).durable l) :
    s.word l ≠ s.durable l ∨ ∃ rng ∈ (k.update r).dirty, rng.1 ≤ l ∧ l < rng.1 + rng.2 := by
  cases r with
  | alloc c base size label kind purpose dur =>
      by_cases hin : base ≤ l ∧ l < base + size
      · exact Or.inr ⟨(base, size), List.Mem.head _, hin.1, hin.2⟩
      · left
        have hw : (Step.apply s (.alloc c base size label kind purpose dur)).word l = s.word l := by
          simp only [Step.apply, State.charge, if_neg hin]
        rwa [hw] at h
  | access c via ev authBy dur =>
      by_cases hl : l = ev.loc
      · subst hl
        exact Or.inr ⟨(ev.loc, 1), List.Mem.head _, Nat.le_refl _, Nat.lt_succ_self _⟩
      · left
        have hw : (Step.apply s (.access c via ev authBy dur)).word l = s.word l := by
          simp only [Step.apply, State.charge]
          split
          · simp only [upd, if_neg hl]
          · rfl
        rwa [hw] at h
  | erase c via =>
      by_cases hl : l = via.loc
      · subst hl
        exact Or.inr ⟨(via.loc, 1), List.Mem.head _, Nat.le_refl _, Nat.lt_succ_self _⟩
      · left
        have hw : (Step.apply s (.erase c via)).word l = s.word l := by
          simp only [Step.apply, upd, if_neg hl]
        rwa [hw] at h
  | takeBack c via =>
      by_cases hl : l = via.loc
      · subst hl
        exact Or.inr ⟨(via.loc, 1), List.Mem.head _, Nat.le_refl _, Nat.lt_succ_self _⟩
      · left
        have hw : (Step.apply s (.takeBack c via)).word l = s.word l := by
          simp only [Step.apply, upd, if_neg hl]
        rwa [hw] at h
  | persist c via =>
      left
      by_cases hin : via.loc ≤ l ∧ l < via.loc + ((s.cells via.loc).elim 1 fun cell => cell.size)
      · exact (h (by simp only [Step.apply, if_pos hin])).elim
      · have hd : (Step.apply s (.persist c via)).durable l = s.durable l := by
          simp only [Step.apply, if_neg hin]
        rwa [hd] at h
  | crash => exact absurd rfl h
  | _ => exact Or.inl h

/-- The records stay a cover of the reference state across a step that keeps every guarantee. -/
theorem bookInv_step {budget : Domain → Option Nat} {d : Nat} {s : State} {k : Book} {r : Step}
    (hinv : BookInv budget s k) (hg : stepGuarantees d budget s r) :
    BookInv budget (Step.apply s r) (k.update r) := by
  refine ⟨?_, ?_, ?_, hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  · intro b hb
    rcases cells_apply hb with hold | ⟨c, size, label, kind, purpose, dur, rfl⟩
    · have := hinv.cells b hold
      cases r <;> first | exact this | exact List.Mem.tail _ this
    · exact List.Mem.head _
  · intro l hl
    rcases locks_apply hl with hold | ⟨c, rank, rfl⟩
    · have := hinv.locks l hold
      cases r <;> first | exact this | exact List.Mem.tail _ this
    · exact List.Mem.head _
  · intro l hl
    rcases dirty_apply hl with hold | ⟨rng, hmem, hlo, hhi⟩
    · obtain ⟨rng, hmem, hlo, hhi⟩ := hinv.dirty l hold
      refine ⟨rng, ?_, hlo, hhi⟩
      cases r <;> first | exact hmem | exact List.Mem.tail _ hmem
    · exact ⟨rng, hmem, hlo, hhi⟩

end Gabbro.Core.Model
