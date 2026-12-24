module

public import Core.Lang.M0a.Proofs.Image.Cast.Parts

/-
  The book of the locks of images whose words are apart (`Cast.sites`): its tails, nodes and places are those of the
  images, and a number the program has no lock for gets a word behind all others.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core.S.Ledger (Sites InWord word_same)

variable {Z : Cast} {l m : Nat}

/-- The word of the tail of a lock. -/
def Cast.tailOf (Z : Cast) (l : Nat) : Nat := if l ∈ Z.locks then Z.latch (.tail l) else Z.top + l

/-- The word is a node of the lock. -/
def Cast.NodeOf (Z : Cast) (l m : Nat) : Prop :=
  l ∈ Z.locks ∧ (m = Z.latch (.free l) ∨ ∃ c, Z.Has (.first c l) ∧ m = Z.latch (.first c l))

theorem Cast.NodeOf.is (h : Z.NodeOf l m) : ∃ x, Z.Has x ∧ m = Z.latch x ∧ x.lock = l ∧ (∀ k, x ≠ .tail k) ∧
    ∀ k, x ≠ .cell k := by
  obtain ⟨h0, h | ⟨c, h1, h⟩⟩ := h
  · exact ⟨.free l, h0, h, rfl, nofun, nofun⟩
  · exact ⟨.first c l, h1, h, rfl, nofun, nofun⟩

section sites

variable (one : ∀ x y, Z.Has x → Z.Has y → Z.latch x = Z.latch y → x = y) (low : ∀ x, Z.Has x → Z.latch x < Z.top)

include one low in
theorem tailOf_has {x : Latch} (hx : Z.Has x) (h : Z.tailOf l = Z.latch x) : x = .tail l := by
  rw [Cast.tailOf] at h
  split at h
  · rename_i hl
    exact (one (.tail l) x hl hx h).symm
  · exact absurd (low x hx) (by rw [← h]; exact Nat.not_lt_of_le (Nat.le_add_right _ _))

/-- The sites of the locks. -/
def Cast.sites : Sites where
  tail := Z.tailOf
  node := Z.NodeOf
  keeps l b := l ∈ Z.locks ∧ InWord (Z.latch (.cell l)) b
  rank := id
  tail_one l l' h := by
    by_cases h1 : l' ∈ Z.locks
    · cases tailOf_has one low (x := .tail l') h1 (h.trans (if_pos h1))
      rfl
    · by_cases h2 : l ∈ Z.locks
      · cases tailOf_has one low (x := .tail l) h2 (h.symm.trans (if_pos h2))
        rfl
      · rw [Cast.tailOf, Cast.tailOf, if_neg h1, if_neg h2] at h
        exact Nat.add_left_cancel h
  node_one l l' w h h' := by
    obtain ⟨x, h1, rfl, rfl, _⟩ := h.is
    obtain ⟨y, h2, h3, rfl, _⟩ := h'.is
    rw [one x y h1 h2 h3]
  node_tail l l' h := by
    obtain ⟨x, h1, h2, _, h3, _⟩ := h.is
    exact h3 _ (tailOf_has one low h1 h2)
  keeps_one l l' b h h' := by
    cases one (.cell l) (.cell l') h.1 h'.1 (word_same h.2 h'.2)
    rfl
  keeps_tail l l' b h h' := nomatch tailOf_has one low (x := .cell l) h.1 (word_same h' h.2)
  keeps_node l l' w b h h' hb := by
    obtain ⟨x, h1, rfl, _, _, h2⟩ := h'.is
    exact h2 l (one (.cell l) x h.1 h1 (word_same h.2 hb)).symm

end sites

end Gabbro.Core.Lang.M0a.OnS
