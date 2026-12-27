module

public import Core.Trusted.Proofs.Platform.S.Satisfiable.SatisfiableSteps

/-
  The memory of a region on S is that region's until it is given back or a crash ends the start (`Stands`): while the
  region is live (`LiveAt.stands`), and, once it is revoked, up to a wipe of it (`Wipes.stands`).
-/

@[expose] public section

namespace Gabbro.Core.S

variable {img : SImage} {tr : STrace}

/-- One step makes one region. -/
theorem Allocates.same {c b s l b' s' l' : Nat} (h : Allocates tr img c b s l) (h' : Allocates tr img c b' s' l') :
    b = b' ∧ s = s' ∧ l = l' := by
  obtain ⟨_, _, _, h⟩ := h
  obtain ⟨_, _, _, h'⟩ := h'
  cases h.symm.trans h'
  exact ⟨rfl, rfl, rfl⟩

theorem FreesFrom.ends {c f b : Nat} (h : FreesFrom tr img c f b) : EndsRegion tr img f b := by
  rcases h.2.1 with h | h
  · exact Or.inl ⟨_, h⟩
  · exact Or.inr (Or.inr h)

/-- The memory of the region allocated at `c` is still that region's at `i`: no crash lies between, and every step that
    gives it back is `i` or comes after it. -/
structure Stands (tr : STrace) (img : SImage) (c b i : Nat) : Prop where
  lt : c < i
  calm : ¬ CrashBetween tr c i
  kept : ∀ f, FreesFrom tr img c f b → f = i ∨ SHb tr img i f

theorem LiveAt.stands {c i b s l : Nat} (h : LiveAt tr img c i) (ha : Allocates tr img c b s l) :
    Stands tr img c b i := by
  obtain ⟨b', s', l', h1, h2, h3, h4⟩ := h
  obtain ⟨rfl, -, -⟩ := ha.same h1
  exact ⟨shb_lt h2, h3, fun f h5 => h4 f h5.1 h5.ends h5.2.2⟩

/-- The memory a wipe overwrites is still the revoked region's. -/
theorem Wipes.stands {i : Nat} {a : SAccess} (h : Wipes tr img i a) : ∃ c base size label,
    Allocates tr img c base size label ∧ base ≤ a.addr ∧ a.addr + 8 ≤ base + size ∧ Mapped tr img c ∧
      Stands tr img c base i := by
  obtain ⟨-, -, -, c, b, s, l, r, h1, h2, h3, h0, h4, h5, h6, h7, -, h8⟩ := h
  have h9 := h7.stands h1
  refine ⟨c, b, s, l, h1, h2, h3, h0, Nat.lt_trans h9.lt (shb_lt h5), fun ⟨d, sd, d1, d2, d3⟩ => ?_,
    fun f h => .inr (h8 f h)⟩
  rcases Nat.lt_trichotomy d r with g | rfl | g
  · exact h9.calm ⟨d, sd, d1, g, d3⟩
  · unfold STrace.op at h4
    rw [d3] at h4; cases h4
  · exact h6 ⟨d, sd, g, d2, d3⟩

end Gabbro.Core.S
