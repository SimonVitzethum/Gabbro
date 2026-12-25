module

public import Core.Lang.M0a.Proofs.Image.Several.Book

/-
  Where the locks of a program are (`nearSites`): a program has some locks, and the numbers it has no lock for name
  words no address reaches, because the book gives every number two words of its own.
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

variable (A : Nat → Prop) [DecidablePred A] (n t : Nat → Nat) {l w b : Nat}

/-- The word that counts who entered lock `l`, and the word that counts who left it. -/
def nextOf (l : Nat) : Nat := if A l then n l else 2 ^ 61 + 2 * l

def turnOf (l : Nat) : Nat := if A l then t l else 2 ^ 61 + 2 * l + 1

variable {A n t}

theorem word_of (h : w = nextOf A n l ∨ w = turnOf A t l) :
    A l ∧ (w = n l ∨ w = t l) ∨ ¬ A l ∧ (w = 2 ^ 61 + 2 * l ∨ w = 2 ^ 61 + 2 * l + 1) := by
  rw [nextOf, turnOf] at h
  split at h
  · exact .inl ⟨by assumption, h⟩
  · exact .inr ⟨by assumption, h⟩

theorem word_far (h : w = 2 ^ 61 + 2 * l ∨ w = 2 ^ 61 + 2 * l + 1) : 2 ^ 61 ≤ w := by
  rcases h with rfl | rfl
  · exact Nat.le_add_right _ _
  · exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)

theorem far_one {l l' : Nat} (h : w = 2 ^ 61 + 2 * l ∨ w = 2 ^ 61 + 2 * l + 1)
    (h' : w = 2 ^ 61 + 2 * l' ∨ w = 2 ^ 61 + 2 * l' + 1) : l = l' := by
  have half : ∀ {l}, w = 2 ^ 61 + 2 * l ∨ w = 2 ^ 61 + 2 * l + 1 → (w - 2 ^ 61) / 2 = l := fun h => by
    rcases h with rfl | rfl
    · rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ Nat.two_pos]
    · rw [Nat.add_assoc, Nat.add_sub_cancel_left, Nat.mul_add_div Nat.two_pos]
      rfl
  exact (half h).symm.trans (half h')

theorem byte_far (h : 2 ^ 61 ≤ w) (hb : InWord w b) : 2 ^ 64 ≤ b :=
  Nat.le_trans (Nat.le_of_eq (Nat.pow_add 2 3 61)) (Nat.le_trans (Nat.mul_le_mul_left 8 h) hb.1)

/-- The sites of the locks `A`, whose words are `n` and `t`, that keep the bytes `K`. -/
def nearSites (A : Nat → Prop) [DecidablePred A] (n t : Nat → Nat) (K : Nat → Nat → Prop) (rank : Nat → Nat)
    (low : ∀ l, A l → n l < 2 ^ 61 ∧ t l < 2 ^ 61) (ne : ∀ l, A l → n l ≠ t l)
    (one : ∀ l l' w, A l → A l' → w = n l ∨ w = t l → w = n l' ∨ w = t l' → l = l')
    (keeps_one : ∀ l l' b, K l b → K l' b → l = l') (keeps_low : ∀ l b, K l b → b < 2 ^ 64)
    (keeps_word : ∀ l l' w b, K l b → A l' → w = n l' ∨ w = t l' → ¬ InWord w b) : Sites where
  next := nextOf A n
  turn := turnOf A t
  keeps := K
  rank := rank
  next_turn l h := by
    rcases word_of (.inl h.symm : turnOf A t l = nextOf A n l ∨ turnOf A t l = turnOf A t l) with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [nextOf, turnOf, if_pos h1, if_pos h1] at h
      exact ne l h1 h
    · rw [nextOf, turnOf, if_neg h1, if_neg h1] at h
      exact absurd h (Nat.ne_of_lt (Nat.lt_succ_self _))
  word_one l l' w h h' := by
    have near : ∀ {l}, A l → w = n l ∨ w = t l → ¬ 2 ^ 61 ≤ w := fun {l} h1 h2 => by
      rcases h2 with rfl | rfl
      · exact Nat.not_le_of_lt (low l h1).1
      · exact Nat.not_le_of_lt (low l h1).2
    rcases word_of h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases word_of h' with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact one l l' w h1 h3 h2 h4
    · exact absurd (word_far h4) (near h1 h2)
    · exact absurd (word_far h2) (near h3 h4)
    · exact far_one h2 h4
  keeps_one := keeps_one
  keeps_word l l' w b h h' hb := by
    rcases word_of h' with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact keeps_word l l' w b h h3 h4 hb
    · exact Nat.not_lt_of_le (byte_far (word_far h4) hb) (keeps_low l b h)

end Gabbro.Core.S.Ledger
