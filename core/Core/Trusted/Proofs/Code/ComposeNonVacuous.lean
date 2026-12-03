module

public import Core.Trusted.Runs.Compose
public import Core.Trusted.Proofs.Code.ProbRefutable

/-
  The composition leg is not degenerate: dual sessions on a link can be declared, a message against the
  session breaks the session walk, and two programs without links keep the leg.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- Declarations that speak the one-message session on channel `0`, answered on question `0`, as `side`. -/
def sessionDecl (side : Bool) : Decl :=
  { probDecl [] with session := fun ch => if ch = 0 then some (0, side, [(0, false, 0, 1)]) else none }

/-- The premises of the composition leg hold jointly with a link: the two sides declare dual sessions. -/
theorem dualSessions_erfuellbar :
    DualSessions (sessionDecl false) (sessionDecl true) [⟨0, 0, 0, 0, 0, 0⟩] := by
  intro l hl
  rw [List.mem_singleton] at hl
  subst hl
  exact ⟨_, rfl, rfl⟩

/-- A message the session does not allow breaks the walk: side `true` may not speak first. -/
theorem walksSession_refutable : walksSession [(0, false, 0, 1)] 0 [(true, 0)] = false := rfl

/-- Two programs without links keep the composition leg. -/
theorem pairKept_unlinked (code₁ code₂ : Code) (decl₁ decl₂ : Decl) (hw₁ hw₂ : Hw) (u₁ u₂ : CSys) :
    PairKept code₁ code₂ decl₁ decl₂ hw₁ hw₂ [] u₁ u₂ := by
  intro state label _ _
  refine ⟨fun l hl => (nomatch hl), fun _ _ _ hex => ?_⟩
  obtain ⟨n, c₁, c₂, h⟩ := hex
  obtain ⟨_, _, _, _, w, hw, _⟩ := (h n (Nat.le_refl _)).1
  cases hw

end Gabbro.Core.Ref
