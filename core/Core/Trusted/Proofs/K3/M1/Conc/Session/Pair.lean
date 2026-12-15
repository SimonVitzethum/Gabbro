module

public import Core.Trusted.Proofs.K3.M1.Conc.Session.Rows
public import Core.Trusted.Goal.StatementNonVacuous

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The session pair as a system (assignment K3-W5): the two texts `p_sessA`/`p_sessB` on the
  one bidirectional link `⟨0,1,0,0,0,0,0,0⟩` (channel `0`, question `0`, context `0` at both
  ends). The link is ranked, its sessions are dual over the self-loop transitions
  `[(0,false,0,0),(0,true,0,0)]`, and its labels flow (`0` into `0`); the wire computation
  is the `WaitsGroup` pattern over the two elaborated texts.
-/

/-- The one link of the session pair. -/
def sessLink : Link := ⟨0, 1, 0, 0, 0, 0, 0, 0⟩

/-- The wiring of the session pair: the one bidirectional link. -/
def sessWiring : Wiring := [sessLink]

/-- The program list of the session pair. -/
def sessPair : List String := [p_sessA, p_sessB]

/-- The wire out of program `0` resp. `1` on the one link of the session pair. -/
theorem sessWiring_out : ∀ k (x : Wire), x ∈ Wiring.out sessWiring k →
    (k = 0 ∧ x = ⟨0, 1, 0, 0⟩) ∨ (k = 1 ∧ x = ⟨0, 0, 0, 0⟩) := by
  intro k w hw
  by_cases hk0 : k = 0
  · subst hk0
    have ho : Wiring.out sessWiring 0 = [⟨0, 1, 0, 0⟩] := rfl
    rw [ho, List.mem_singleton] at hw
    exact Or.inl ⟨rfl, hw⟩
  · by_cases hk1 : k = 1
    · subst hk1
      have ho : Wiring.out sessWiring 1 = [⟨0, 0, 0, 0⟩] := rfl
      rw [ho, List.mem_singleton] at hw
      exact Or.inr ⟨rfl, hw⟩
    · have ho : Wiring.out sessWiring k = [] := by
        have h0 : (0 : Nat) ≠ k := fun hh => hk0 hh.symm
        have h1 : (1 : Nat) ≠ k := fun hh => hk1 hh.symm
        simp only [sessWiring, sessLink, Wiring.out, List.filterMap_cons, List.filterMap_nil,
          h0, h1, if_false, Option.toList_none, List.append_nil]
      rw [ho] at hw
      cases hw

/-- The one link is nonempty. -/
theorem sessWiring_ne : sessWiring ≠ [] := by
  show ([sessLink] : Wiring) ≠ []
  exact List.cons_ne_nil _ _

/-- The one link is ranked: caller `0` below callee `1`. -/
theorem sessWiring_ranked : sessWiring.Ranked := by
  show ∃ rank : Nat → Nat, ∀ l ∈ sessWiring, rank l.a < rank l.b
  refine ⟨fun k => k, ?_⟩
  intro l hl
  simp only [sessWiring, List.mem_singleton] at hl
  subst hl
  show (0 : Nat) < 1
  omega

/-- The `getD` of the session pair at `0` and `1`. -/
theorem sessPair_getD : ∀ k, k < 2 → sessPair.getD k "" = if k = 0 then p_sessA else p_sessB := by
  intro k hk
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · rfl
  · simp only [sessPair, List.getD_cons_succ]
    rfl

/-- The declarations of the pair at index `0` and `1` are the two session declarations. -/
theorem sessPair_decl0 {M : CodeModel} :
    (fun k => M.decl (sessPair.getD k "")) 0 =
      Decl.ofText p_sessA := rfl

/-- The declarations of the pair at index `1`. -/
theorem sessPair_decl1 {M : CodeModel} :
    (fun k => M.decl (sessPair.getD k "")) 1 =
      Decl.ofText p_sessB := rfl

/-- The two session texts declare dual sessions on the link, with labels flowing, under any
    model (its declarations are read from the texts). -/
theorem sessPair_dual {M : CodeModel} :
    DualSessions (fun k => M.decl (sessPair.getD k "")) 2 sessWiring := by
  have hA0 : (M.decl p_sessA).session 0 =
      some (0, false, [(0, false, 0, 0), (0, true, 0, 0)]) := pSessA_decl
  have hB0 : (M.decl p_sessB).session 0 =
      some (0, true, [(0, false, 0, 0), (0, true, 0, 0)]) := pSessB_decl
  refine ⟨fun l hl => ?_, fun k x y hx hy _ => ?_, fun l hl ts hts t ht t' ht' _ _ _ => ?_,
    fun k₁ k₂ x y hx hy hp _ _ => ?_, fun l hl => ?_⟩
  · simp only [sessWiring, List.mem_singleton] at hl
    subst hl
    refine ⟨?_, ?_, ?_, ?_, ?_, [(0, false, 0, 0), (0, true, 0, 0)], ?_, ?_⟩
    · show (0 : Nat) < 2
      omega
    · show (1 : Nat) < 2
      omega
    · show (0 : Nat) ≠ 1
      omega
    · show (M.decl p_sessA).outside 0 = false
      exact pSessA_declSess.1 0
    · show (M.decl p_sessB).outside 0 = false
      exact pSessB_declSess.1 0
    · exact hA0
    · exact hB0
  · rcases sessWiring_out k x hx with ⟨hkx, rfl⟩ | ⟨hkx, rfl⟩ <;>
      rcases sessWiring_out k y hy with ⟨hky, rfl⟩ | ⟨hky, rfl⟩
    · rfl
    · omega
    · omega
    · rfl
  · simp only [sessWiring, List.mem_singleton] at hl
    subst hl
    have hts' : ts = [(0, false, 0, 0), (0, true, 0, 0)] := by
      change (Decl.ofText p_sessA).session 0 = some (0, false, ts) at hts
      rw [pSessA_decl] at hts
      have h2 := Option.some.inj hts
      simp only [Prod.mk.injEq] at h2
      exact h2.2.2.symm
    subst hts'
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ht ht'
    rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl <;> rfl
  · rcases sessWiring_out k₁ x hx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases sessWiring_out k₂ y hy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact absurd hp (show ¬ (1 : Nat) = 0 by omega)
    · exact absurd hp (show ¬ (0 : Nat) = 1 by omega)
    · exact ⟨rfl, rfl⟩
  · simp only [sessWiring, List.mem_singleton] at hl
    subst hl
    refine ⟨?_, ?_⟩
    · show Flows 0 ((M.decl p_sessB).qlabel 0)
      have hql : (M.decl p_sessB).qlabel 0 = 0 := pSessB_declSess.2.2.2.1 0
      rw [hql]
      rfl
    · show Flows 0 ((M.decl p_sessA).qlabel 0)
      have hql : (M.decl p_sessA).qlabel 0 = 0 := pSessA_declSess.2.2.2.1 0
      rw [hql]
      rfl

/-- The links of the session pair flow labels. -/
theorem sessPair_linksFlow {M : CodeModel} :
    LinksFlow (fun k => M.decl (sessPair.getD k "")) sessWiring :=
  sessPair_dual.2.2.2.2

end Gabbro.Core.Goal.M1.Session
