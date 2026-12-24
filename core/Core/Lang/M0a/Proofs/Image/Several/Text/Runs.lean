module

public import Core.Lang.M0a.Proofs.Image.Several.Text.Team

/-
  The books at the start of the machine (`Book.first`).
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

variable {os : Os} {f : Nat → Nat}

/-- The books at the start of the machine: the first thread owns every byte the image was loaded with, and no lock is
    shared. -/
noncomputable def Book.first (os : Os) (f : Nat → Nat) : Book :=
  ⟨handed (fun _ => none) (Covered os.loaded) (some 0), fun l => ⟨false, f l, [], false, none⟩, fun _ => [], (· = 0),
    fun _ => none⟩

theorem first_in {b : Nat} (h : Covered os.loaded b) : (Book.first os f).own b = some 0 := if_pos h

theorem first_out {b : Nat} (h : ¬ Covered os.loaded b) : (Book.first os f).own b = none := if_neg h

/-- The start of the machine fits its books. -/
theorem first_fresh : Fresh (Book.first os f) (SState.start os) where
  shared _ := rfl
  pend _ := rfl
  done _ := rfl
  own b k h := by
    by_cases h1 : Covered os.loaded b
    · exact (Option.some.inj ((first_in h1).symm.trans h)).symm
    · cases (first_out h1).symm.trans h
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

end Gabbro.Core.S.Ledger
