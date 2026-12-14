module

public import Core.Trusted.Platform.IdealA

/-
  The premise of `RefinesIdealA` comes from the memory-safety leg: a step that keeps
  `memorySafeAt` keeps the usable-cap discipline. An access goes through a usable handle
  (held, of the live cell's generation) inside the cell's extent, and a comparison through
  two usable handles of cells of positive size, so a run of an accepted program, which keeps
  `MemorySafe` by the goal, is a path of `RefinesIdealA`'s premise; nothing is owed beyond
  the leg the goal already states.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- A step whose reference step keeps memory safety keeps the usable-cap discipline. -/
theorem usableCapStep_of_memorySafeAt {u : CSys} {l : Option (CEv × Bool)}
    (h : ∀ (c : Ctx) (r : Option Step) (vis : Bool) (d cell w : Nat) (rd b : Bool) (st : Step),
      l = some (.act c r vis d cell w rd, b) → r = some st → memorySafeAt u.ref st) :
    UsableCapStep u l := by
  intro c r vis d cell w rd b hl
  refine ⟨?_, ?_⟩
  · intro cap ev a du hr
    obtain ⟨⟨hheld, cl, hcl, hlive, hgen⟩, _, cl', hcl', hlo, hhi, -⟩ :=
      h c r vis d cell w rd b _ hl hr
    rw [hcl] at hcl'
    cases hcl'
    exact ⟨hheld, cl, hcl, hgen.symm, hlive, hlo, hhi⟩
  · intro ca cb du hr
    obtain ⟨⟨ha, c1, e1, l1, g1⟩, ⟨hb, c2, e2, l2, g2⟩, ⟨c3, e3, s3⟩, ⟨c4, e4, s4⟩⟩ :=
      h c r vis d cell w rd b _ hl hr
    rw [e1] at e3
    cases e3
    rw [e2] at e4
    cases e4
    exact ⟨⟨ha, c1, e1, g1.symm, l1, s3⟩, ⟨hb, c2, e2, g2.symm, l2, s4⟩⟩

end Gabbro.Core.Ref
