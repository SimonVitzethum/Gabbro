module

public import Core.Trusted.Proofs.Bridge.Memory.CellInv

/-
  An admitted step keeps `CellInv`.
-/

@[expose] public section

namespace Gabbro.Core.Bridge

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Model (Book admitted admittedStep Program Sys holds_of_decide BookInv optAllB_sound)

theorem cellInv_step {P : List Ev} {rd : Reader} {k : Book} {r : Step} {d : Nat} {budget : Domain → Option Nat}
    (hc : CellInv P rd k) (hb : BookInv budget rd.state k) (hg : stepGuarantees d budget rd.state r)
    (hadm : admitted k rd.state r = true) :
    CellInv (P ++ [rd.event r]) (rd.next P.length r) (k.update r) := by
  have notAlloc : ∀ b, (∃ cell, rd.state.cells b = some cell) →
      ∀ c size label kind purpose dur, r ≠ .alloc c b size label kind purpose dur := by
    intro b ⟨cell, hcell⟩ c size label kind purpose dur hr
    subst hr
    exact (adm_alloc hadm).1 (hb.cells b (by rw [hcell]; exact Option.some_ne_none _))
  have hlen : P.length < (P ++ [rd.event r]).length := by
    rw [len_append_one]
    exact Nat.lt_succ_self _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a c b sz g o l pu du kd ha
    rcases get_append_cases ha with ⟨_, ha'⟩ | ⟨_, heq⟩
    · obtain ⟨cell, hcell, h1, h2, h3, h4, h5, h6⟩ := hc.ofEvent a c b sz g o l pu du kd ha'
      obtain ⟨cell', hc', hs⟩ := cells_keep hcell (notAlloc b ⟨cell, hcell⟩)
      exact ⟨cell', hc', hs.1.trans h1, hs.2.1.trans h2, hs.2.2.1.trans h3, hs.2.2.2.1.trans h4,
        by rw [hs.2.2.2.2.1]; exact h5, hs.2.2.2.2.2.trans h6⟩
    · obtain ⟨label, kind, purpose, rfl, rfl, rfl, rfl, hgen, hown⟩ := event_eq_alloc heq.symm
      exact ⟨_, cells_alloc, rfl, hgen.symm, hown.symm, rfl, rfl, rfl⟩
  · intro b cell' hc'
    by_cases hab : ∃ c size label kind purpose dur, r = .alloc c b size label kind purpose dur
    · obtain ⟨c, size, label, kind, purpose, dur, rfl⟩ := hab
      have hc2 : (Step.apply rd.state (.alloc c b size label kind purpose dur)).cells b = some cell' := hc'
      rw [cells_alloc] at hc2
      cases hc2
      exact ⟨P.length, c, dur, hlen, get_append_len⟩
    · have hr : ∀ c size label kind purpose dur, r ≠ .alloc c b size label kind purpose dur :=
        fun c size label kind purpose dur h => hab ⟨c, size, label, kind, purpose, dur, h⟩
      obtain ⟨cell0, hc0, hs⟩ := cells_back hc' hr
      obtain ⟨a, c, du, ha, hev⟩ := hc.toEvent b cell0 hc0
      refine ⟨a, c, du, Nat.lt_trans ha hlen, ?_⟩
      rw [get_append_lt ha, hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2]
      exact hev
  · intro a a' c c' b sz sz' h1 h2
    obtain ⟨g, o, l, kd, pu, du, h1⟩ := h1
    obtain ⟨g', o', l', kd', pu', du', h2⟩ := h2
    rcases get_append_cases h1 with ⟨_, h1'⟩ | ⟨rfl, heq⟩ <;>
      rcases get_append_cases h2 with ⟨_, h2'⟩ | ⟨rfl, heq'⟩
    · exact hc.once a a' c c' b sz sz' ⟨g, o, l, kd, pu, du, h1'⟩ ⟨g', o', l', kd', pu', du', h2'⟩
    · obtain ⟨label, kind, purpose, hr, _⟩ := event_eq_alloc heq'.symm
      obtain ⟨cell, hcell, _⟩ := hc.ofEvent a c b sz g o l pu du kd h1'
      exact absurd hr (notAlloc b ⟨cell, hcell⟩ c' sz' label kind purpose du')
    · obtain ⟨label, kind, purpose, hr, _⟩ := event_eq_alloc heq.symm
      obtain ⟨cell, hcell, _⟩ := hc.ofEvent a' c' b sz' g' o' l' pu' du' kd' h2'
      exact absurd hr (notAlloc b ⟨cell, hcell⟩ c sz label kind purpose du)
    · rfl
  · intro a a' c c' b b' sz sz' hne h1 h2
    obtain ⟨g, o, l, kd, pu, du, h1⟩ := h1
    obtain ⟨g', o', l', kd', pu', du', h2⟩ := h2
    rcases get_append_cases h1 with ⟨_, h1'⟩ | ⟨rfl, heq⟩ <;>
      rcases get_append_cases h2 with ⟨_, h2'⟩ | ⟨rfl, heq'⟩
    · exact hc.disj a a' c c' b b' sz sz' hne ⟨g, o, l, kd, pu, du, h1'⟩ ⟨g', o', l', kd', pu', du', h2'⟩
    · obtain ⟨label, kind, purpose, rfl, _⟩ := event_eq_alloc heq'.symm
      obtain ⟨cell, hcell, hsz, _⟩ := hc.ofEvent a c b sz g o l pu du kd h1'
      have hmem := hb.cells b (by rw [hcell]; exact Option.some_ne_none _)
      have := (adm_alloc hadm).2.1 b hmem cell hcell
      rw [hsz] at this
      exact this
    · obtain ⟨label, kind, purpose, rfl, _⟩ := event_eq_alloc heq.symm
      obtain ⟨cell, hcell, hsz, _⟩ := hc.ofEvent a' c' b' sz' g' o' l' pu' du' kd' h2'
      have hmem := hb.cells b' (by rw [hcell]; exact Option.some_ne_none _)
      have := (adm_alloc hadm).2.1 b' hmem cell hcell
      rw [hsz] at this
      exact this.symm
    · exact absurd rfl hne
  · intro x cap hcap
    rcases held_back hcap (adm_grant hadm hg) with ⟨cap0, hm0, hloc, _⟩ |
        ⟨c, base, size, label, kind, purpose, dur, rfl, rfl, hloc, _⟩
    · obtain ⟨a, sz, hat⟩ := hc.creator x cap0 hm0
      rw [← hloc]
      exact ⟨a, sz, allocAt_append hat⟩
    · rw [hloc]
      exact ⟨P.length, size, _, _, _, _, _, _, get_append_len⟩

end Gabbro.Core.Bridge
