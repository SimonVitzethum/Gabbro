module

public import Core.Lang.M0a.Proofs.Image.Cast.Parts

/-
  The book of the locks of images whose words are apart (`Cast.sites`): its words and places are those of the images,
  and a number the program has no lock for gets words no address reaches.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS

open Gabbro.Core.S.Ledger (Sites InWord word_same nearSites)

/-- The sites of the locks. -/
def Cast.sites (Z : Cast) (one : ∀ x y, Z.Has x → Z.Has y → Z.latch x = Z.latch y → x = y)
    (low : ∀ x, Z.Has x → Z.latch x < 2 ^ 61) : Sites :=
  have byte : ∀ {l b}, l ∈ Z.locks ∧ InWord (Z.latch (.cell l)) b → b < 2 ^ 64 := fun {l b} h =>
    Nat.lt_of_lt_of_le h.2.2 ((Nat.mul_le_mul_left 8 (low (.cell l) h.1) : 8 * (Z.latch (.cell l) + 1) ≤ _).trans
      (Nat.le_of_eq (Nat.pow_add 2 3 61).symm))
  nearSites (· ∈ Z.locks) (fun l => Z.latch (.next l)) (fun l => Z.latch (.turn l))
    (fun l b => l ∈ Z.locks ∧ InWord (Z.latch (.cell l)) b) id (fun l h => ⟨low (.next l) h, low (.turn l) h⟩)
    (fun l h h1 => nomatch one (.next l) (.turn l) h h h1)
    (fun l l' w h h' h1 h2 => by
      rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
      · cases one (.next l) (.next l') h h' h2
        rfl
      · cases one (.next l) (.turn l') h h' h2
      · cases one (.turn l) (.next l') h h' h2
      · cases one (.turn l) (.turn l') h h' h2
        rfl)
    (fun l l' b h h' => by
      cases one (.cell l) (.cell l') h.1 h'.1 (word_same h.2 h'.2)
      rfl)
    (fun _ _ h => byte h)
    fun l l' w b h h' h1 h2 => by
      cases word_same h.2 h2
      rcases h1 with h1 | h1
      · cases one (.cell l) (.next l') h.1 h' h1
      · cases one (.cell l) (.turn l') h.1 h' h1

end Gabbro.Core.Lang.M0a.OnS
