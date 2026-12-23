module

public import Core.Trusted.Axiomatic.OfEvents

/-
  A hand-over on B orders what its receiver does, never what the hardware does: of the events of the hardware only a
  crash comes after a grant or a share for it, as on A.
-/

@[expose] public section

namespace Gabbro.Core.Axiomatic

theorem handed_to_hardware {ev : Nat → Option Ev} {i j : Nat} {e : Ev} (h : canonicalHandoff ev i j)
    (hi : (∃ c d hd a shp, ev i = some (.grant c d hd a shp)) ∨ ∃ c d hd shp, ev i = some (.share c d hd shp))
    (hj : ev j = some e) (he : e.ofHw = true) : e = .crash ∨ e = .crashWarm := by
  have no : ∀ {f : Ev}, ev i = some f → (∀ c d hd a shp, f ≠ .grant c d hd a shp) →
      (∀ c d hd shp, f ≠ .share c d hd shp) → False := fun h1 h2 h3 => by
    rcases hi with ⟨_, _, _, _, _, hi⟩ | ⟨_, _, _, _, hi⟩
    · exact h2 _ _ _ _ _ (Option.some.inj (h1.symm.trans hi))
    · exact h3 _ _ _ _ (Option.some.inj (h1.symm.trans hi))
  have hw : ∀ {f : Ev}, ev j = some f → f.ofHw = false → False := fun h1 h2 => by
    rw [Option.some.inj (h1.symm.trans hj), he] at h2
    cases h2
  rcases h.2 with ⟨_, _, _, _, h1, _⟩ | ⟨_, _, _, _, _, _, _, h2, _, h3⟩ | ⟨_, h1⟩ | ⟨_, _, _, _, _, _, h2, _, h3⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, _⟩ | ⟨_, _, _, h1, _⟩ | ⟨h1, _⟩ | ⟨_, _, _, h1, _⟩
  · exact (no h1 nofun nofun).elim
  · exact (hw h2 h3).elim
  · exact h1.imp (fun h => Option.some.inj (hj.symm.trans h)) fun h => Option.some.inj (hj.symm.trans h)
  · exact (hw h2 h3).elim
  · exact (no h1 nofun nofun).elim
  · exact (no h1 nofun nofun).elim
  · exact h1.elim (fun h1 => (no h1 nofun nofun).elim) fun h1 => (no h1 nofun nofun).elim
  · exact (no h1 nofun nofun).elim

end Gabbro.Core.Axiomatic
