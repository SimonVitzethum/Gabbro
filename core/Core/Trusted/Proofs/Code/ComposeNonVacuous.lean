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

/-- A wire feeds its question only at its own `dst`: the other context of the same program is not fed. -/
theorem feeds_dst_refutable : ¬ Wiring.Feeds [⟨0, 1, 0, 0, 0, 0, 0, 0⟩] 0 1 1 0 := by
  rintro ⟨x, hx, -, hdst, -⟩
  have ho : Wiring.out [⟨0, 1, 0, 0, 0, 0, 0, 0⟩] 0 = [⟨0, 1, 0, 0⟩] := rfl
  rw [ho, List.mem_singleton] at hx
  subst hx
  change (0 : Nat) = 1 at hdst
  cases hdst

/-- Satisfiable: a context waits on the question a wire feeds to it (`dst` itself), with nothing new to take. -/
theorem waitsOn_erfuellbar : ∃ (w : Wiring) (code : Code) (k k' : Nat) (u : CSys) (c : Ctx),
    WaitsOn w code k k' u c := by
  have ho : Wiring.out [⟨0, 1, 0, 0, 0, 0, 0, 0⟩] 0 = [⟨0, 1, 0, 0⟩] := rfl
  refine ⟨[⟨0, 1, 0, 0, 0, 0, 0, 0⟩], { instr := fun _ => some (.take 0 0), entry := fun _ => 0 }, 1, 0,
    { ref := { State.empty (fun _ => 0) with started := fun _ => true },
      ctl := fun _ => Ctl.init { instr := fun _ => some (.take 0 0), entry := fun _ => 0 } 0,
      uarch := fun _ => 0, timeline := [] }, 0, ?_⟩
  exact ⟨0, 0, rfl, rfl, Or.inl rfl, Or.inl ⟨⟨0, 1, 0, 0⟩, by rw [ho]; exact List.mem_cons_self, rfl, rfl, rfl⟩⟩

/-- Satisfiable: a context the wire's `dst` spawned in this start polls the same question and waits on it. -/
theorem waitsOnSpawn_erfuellbar : ∃ (w : Wiring) (code : Code) (k k' : Nat) (u : CSys) (c : Ctx),
    WaitsOn w code k k' u c := by
  have ho : Wiring.out [⟨0, 1, 0, 0, 0, 0, 0, 0⟩] 0 = [⟨0, 1, 0, 0⟩] := rfl
  refine ⟨[⟨0, 1, 0, 0, 0, 0, 0, 0⟩], { instr := fun _ => some (.take 0 0), entry := fun _ => 0 }, 1, 0,
    { ref := { State.empty (fun _ => 0) with started := fun _ => true, spawner := fun _ => some 0 },
      ctl := fun _ => Ctl.init { instr := fun _ => some (.take 0 0), entry := fun _ => 0 } 1,
      uarch := fun _ => 0, timeline := [] }, 1, ?_⟩
  exact ⟨0, 0, rfl, rfl, Or.inl rfl, Or.inr ⟨⟨0, 1, 0, 0⟩, by rw [ho]; exact List.mem_cons_self, rfl, rfl, rfl⟩⟩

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
    obtain ⟨_, _, _, _, _, _, _, hfeed⟩ := hst.2 t₀ (Nat.le_refl _)
    rcases hfeed with ⟨x, hx, _⟩ | ⟨x, hx, _⟩ <;> cases hx
  · obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil g hg
    obtain ⟨_, _, _, _, _, _, _, _, hfeed⟩ := hwait p hp
    rcases hfeed with ⟨x, hx, _⟩ | ⟨x, hx, _⟩ <;> cases hx

end Gabbro.Core.Ref
