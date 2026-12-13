module

public import Core.Trusted.Runs.Compose
public import Core.Trusted.Proofs.Code.ProbRefutable

/-
  The composition leg is not degenerate: dual sessions on a link can be declared, a message against the
  session breaks the session walk, and programs without links keep the leg.
-/

@[expose] public section

namespace Gabbro.Core.Ref

/-- Declarations that speak the one-message session on channel `0`, answered on question `0`, as `side`. -/
def sessionDecl (side : Bool) : Decl :=
  { probDecl [] with session := fun ch => if ch = 0 then some (0, side, [(0, false, 0, 1)]) else none }

/-- The premises of the composition leg hold jointly with a link: two programs declare dual sessions. -/
theorem dualSessions_erfuellbar :
    DualSessions (fun k => sessionDecl (k == 1)) 2 [⟨0, 1, 0, 0, 0, 0, 0, 0⟩] := by
  refine ⟨fun l hl => ?_, fun k x y hx hy _ => ?_, ⟨fun l hl ts hts t ht t' ht' _ _ _ => ?_, ?_⟩⟩
  · rw [List.mem_singleton] at hl
    subst hl
    exact ⟨by decide, by decide, by decide, _, rfl, rfl⟩
  · by_cases hk0 : k = 0
    · subst hk0
      have ho : Wiring.out [⟨0, 1, 0, 0, 0, 0, 0, 0⟩] 0 = [⟨0, 1, 0, 0⟩] := rfl
      rw [ho] at hx hy
      rw [List.mem_singleton] at hx hy
      rw [hx, hy]
    · by_cases hk1 : k = 1
      · subst hk1
        have ho : Wiring.out [⟨0, 1, 0, 0, 0, 0, 0, 0⟩] 1 = [⟨0, 0, 0, 0⟩] := rfl
        rw [ho] at hx hy
        rw [List.mem_singleton] at hx hy
        rw [hx, hy]
      · have ho : Wiring.out [⟨0, 1, 0, 0, 0, 0, 0, 0⟩] k = [] := by
          have h0 : (0 : Nat) ≠ k := fun h => hk0 h.symm
          have h1 : (1 : Nat) ≠ k := fun h => hk1 h.symm
          unfold Wiring.out
          simp only [List.filterMap_cons, List.filterMap_nil, h0, h1, if_false, Option.toList_none,
            List.append_nil]
        rw [ho] at hx
        cases hx
  · rw [List.mem_singleton] at hl
    subst hl
    have hts' : ts = [(0, false, 0, 1)] := by
      change some (0, false, [(0, false, 0, 1)]) = some (0, false, ts) at hts
      injection hts with hts
      cases hts
      rfl
    subst hts'
    rw [List.mem_singleton] at ht ht'
    rw [ht, ht']
  · intro k₁ k₂ x y hx hy hp _ _
    have hout : ∀ k (w : Wire), w ∈ Wiring.out [⟨0, 1, 0, 0, 0, 0, 0, 0⟩] k →
        (k = 0 ∧ w = ⟨0, 1, 0, 0⟩) ∨ (k = 1 ∧ w = ⟨0, 0, 0, 0⟩) := by
      intro k w hw
      by_cases hk0 : k = 0
      · subst hk0
        have ho : Wiring.out [⟨0, 1, 0, 0, 0, 0, 0, 0⟩] 0 = [⟨0, 1, 0, 0⟩] := rfl
        rw [ho, List.mem_singleton] at hw
        exact Or.inl ⟨rfl, hw⟩
      · by_cases hk1 : k = 1
        · subst hk1
          have ho : Wiring.out [⟨0, 1, 0, 0, 0, 0, 0, 0⟩] 1 = [⟨0, 0, 0, 0⟩] := rfl
          rw [ho, List.mem_singleton] at hw
          exact Or.inr ⟨rfl, hw⟩
        · have ho : Wiring.out [⟨0, 1, 0, 0, 0, 0, 0, 0⟩] k = [] := by
            have h0 : (0 : Nat) ≠ k := fun h => hk0 h.symm
            have h1 : (1 : Nat) ≠ k := fun h => hk1 h.symm
            unfold Wiring.out
            simp only [List.filterMap_cons, List.filterMap_nil, h0, h1, if_false, Option.toList_none,
              List.append_nil]
          rw [ho] at hw
          cases hw
    rcases hout k₁ x hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hout k₂ y hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact absurd hp (by decide)
    · exact absurd hp (by decide)
    · exact ⟨rfl, rfl⟩

/-- A message the session does not allow breaks the walk: side `true` may not speak first. -/
theorem walksSession_refutable : walksSession [(0, false, 0, 1)] 0 [(true, 0)] = false := rfl

/-- Programs without links keep the composition leg. -/
theorem systemKept_unlinked (codes : Nat → Code) (decls : Nat → Decl) (hws : Nat → Hw) (n : Nat)
    (u₀ : Nat → CSys) : SystemKept codes decls hws n [] u₀ := by
  intro state label _ _
  refine ⟨fun _ t k j c m _ hd => ?_, fun l hl => (nomatch hl), fun _ _ _ hex => ?_, fun _ m _ g hg hwait => ?_⟩
  · revert hd
    unfold deliver
    split
    · intro hd; cases hd
    · intro hd; cases hd
  · obtain ⟨t₀, g, hg, h⟩ := hex
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil g hg
    obtain ⟨_, _, hst⟩ := h p hp
    obtain ⟨_, _, _, _, _, _, _, x, hx, _⟩ := hst.2 t₀ (Nat.le_refl _)
    cases hx
  · obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil g hg
    obtain ⟨_, _, _, _, _, _, _, _, x, hx, _⟩ := hwait p hp
    cases hx

end Gabbro.Core.Ref
