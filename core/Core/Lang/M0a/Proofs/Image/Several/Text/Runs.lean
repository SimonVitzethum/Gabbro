module

public import Core.Lang.M0a.Proofs.Image.Several.Text.Team

/-
  The books at the start of the machine (`Book.first`).
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

variable {os : Os} {W : Sites}

/-- The books at the start of the machine: the first thread owns every byte the image was loaded with but those of the
    locks, and nobody was in a queue. -/
noncomputable def Book.first (os : Os) (W : Sites) : Book :=
  ⟨handed (fun _ => none) (fun b => Covered os.loaded b ∧ ∀ l, ¬ W.Of l b) (some 0), fun _ => ⟨0, [], false, none⟩,
    fun _ => [], (· = 0), fun _ => none⟩

theorem first_in {b : Nat} (h : Covered os.loaded b ∧ ∀ l, ¬ W.Of l b) : (Book.first os W).own b = some 0 := if_pos h

theorem first_out {b : Nat} (h : ¬ (Covered os.loaded b ∧ ∀ l, ¬ W.Of l b)) : (Book.first os W).own b = none :=
  if_neg h

/-- Books of a start fit every state whose memory is zero and whose only thread is the first one. -/
theorem first_book : (Book.first os W).Fresh W where
  ring _ := ⟨rfl, rfl, rfl⟩
  pend _ := rfl
  done _ := rfl
  own b k h := by
    by_cases h1 : Covered os.loaded b ∧ ∀ l, ¬ W.Of l b
    · exact (Option.some.inj ((first_in h1).symm.trans h)).symm
    · cases (first_out h1).symm.trans h
  locks l b h := first_out fun h1 => h1.2 l h

/-- Where memory is zero, it holds the words of locks nobody was at. -/
theorem first_words {m : Bytes} (h : ∀ b, m b = 0) (l : Nat) : Words W l ((Book.first os W).ring l) m :=
  ⟨wordOf_empty h, wordOf_empty h⟩

/-- The start of the machine fits its books. -/
theorem first_fresh (h : ∀ b, (SState.start os).mem b = 0) : Fresh W (Book.first os W) (SState.start os) where
  book := first_book
  live k := by
    show k = 0 ↔ ∃ t : Thread, (if k = 0 then some _ else none) = some t ∧ t.done = false
    by_cases hk : k = 0
    · rw [if_pos hk]
      exact ⟨fun _ => ⟨_, rfl, rfl⟩, fun _ => hk⟩
    · rw [if_neg hk]
      exact ⟨fun h => absurd h hk, fun ⟨_, h, _⟩ => nomatch h⟩
  empty k := by
    by_cases hk : k = 0
    · subst hk
      rfl
    · rw [bufOf, show (SState.start os).threads k = none from if_neg hk]
      rfl
  words := first_words h

end Gabbro.Core.S.Ledger
