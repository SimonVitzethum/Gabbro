module

public import Core.Lang.M0a.Proofs.Image.Live.Crew.Reached

/-
  A run driven by one thread (`Going.drives`): as long as the thread is ripe and each of its steps, with an answer of
  the host that can be chosen, keeps what is wanted along the way, the run comes to the aim.
-/

@[expose] public section

namespace Gabbro.Core.S.Ledger

variable {Γ : Type} {tr : STrace} {img : SImage} {os : Os} {hw : SHw} {W : Sites} {G : Trail Γ} {tag : Γ → Nat}
  {R : Rates Γ} {S : Nat → Sight} {D : Nat → Deal} {B : Book} {s s' : SState} {e : SEv} {k : Nat} {g : Γ}

/-- What is said of a run with its ranks at its last state. -/
abbrev RunSays (Γ : Type) : Type 1 := STrace → Rates Γ → (Nat → Sight) → Book → SState → Prop

/-- The step `e` of thread `k` takes a run on with `I`, or to `A`, whatever the ranks behind it. -/
def Pulls (img : SImage) (os : Os) (hw : SHw) (W : Sites) (G : Trail Γ) (tag : Γ → Nat) (k : Nat) (I A : RunSays Γ)
    (tr : STrace) (R : Rates Γ) (S : Nat → Sight) (B : Book) (s : SState) (e : SEv) : Prop :=
  ∃ s', SStep img.code os hw s e s' ∧ Tame e ∧ ((∃ p, e = .drain k p) ∨ ∃ w, howOf os e = some (k, w)) ∧
    ∀ R' S' D' B', Reached (tr ++ [(s, e)]) img os hw W G tag R' S' D' B' s' →
      Carried G img os s e s' R.tale S S' R'.tale → Booked tr img os W B s e B' s' →
      I (tr ++ [(s, e)]) R' S' B' s' ∨ A (tr ++ [(s, e)]) R' S' B' s'

/-- **A ripe thread takes the run to the aim `A`**, when `I` holds along the way and lets the thread go on. -/
theorem Going.drives (H : Going img os hw W G tag g) {I A : RunSays Γ}
    (hr : ∀ {tr R S D B s}, Reached tr img os hw W G tag R S D B s → I tr R S B s → Ripe img os W R s S k)
    (hn : ∀ {tr R S D B s}, Reached tr img os hw W G tag R S D B s → I tr R S B s →
      ∃ e, Pulls img os hw W G tag k I A tr R S B s e) :
    ∀ {tr R S D B s}, Reached tr img os hw W G tag R S D B s → I tr R S B s →
      ∃ tr' R' S' D' B' s', Reached tr' img os hw W G tag R' S' D' B' s' ∧ A tr' R' S' B' s' := by
  suffices h : ∀ (f : Nat → Option Ordinal.{0}) {tr R S D B s}, Reached tr img os hw W G tag R S D B s → R.of s = f →
      I tr R S B s → ∃ tr' R' S' D' B' s', Reached tr' img os hw W G tag R' S' D' B' s' ∧ A tr' R' S' B' s' by
    intro tr R S D B s h1
    exact h _ h1 rfl
  intro f
  induction f using (Drops.wf (α := Ordinal.{0}) (2 ^ 64 - 1)).induction with
  | _ f ih =>
    suffices h : ∀ (n : Nat) {tr R S D B s}, Reached tr img os hw W G tag R S D B s → R.of s = f → I tr R S B s →
        far R s S k = n → ∃ tr' R' S' D' B' s', Reached tr' img os hw W G tag R' S' D' B' s' ∧ A tr' R' S' B' s' by
      intro tr R S D B s h1 h2 h3
      exact h _ h1 h2 h3 rfl
    intro n
    induction n using Nat.strongRecOn with
    | ind n ihn =>
      intro tr R S D B s h1 h2 h3 h5
      have h4 := hr h1 h3
      obtain ⟨e, s', h6, h7, h8, h9⟩ := hn h1 h3
      obtain ⟨R', S', D', B', h10, h11, h12, h13⟩ := h1.next H h6 h7
      rcases h9 R' S' D' B' h10 h12 h13 with h14 | h14
      · rcases h11 with h11 | ⟨rfl, h11⟩
        · exact ih _ (h2 ▸ h11) h10 rfl h14
        · obtain ⟨_, g2, g3, g4, g5⟩ := h1.rated.stays h6 h7 h10.rated h11 h4
          have g6 : far R' s' S' k < n := by
            rw [← h5]
            rcases h8 with h8 | h8
            · exact Nat.add_lt_add_of_lt_of_le (g4 h8) g3
            · exact Nat.add_lt_add_of_le_of_lt g2 (g5 h8)
          refine ihn _ g6 h10 ?_ h14 rfl
          rw [← h2]
          funext i
          by_cases h15 : Up s i
          · rw [Rates.of_up h15, Rates.of_up ((h11.up i).mpr h15)]
          · rw [Rates.of_down h15, Rates.of_down fun h16 => h15 ((h11.up i).mp h16)]
      · exact ⟨_, R', S', D', B', s', h10, h14⟩

end Gabbro.Core.S.Ledger
