module

public import Core.Trusted.Proofs.Bridge.Memory.Hold.Hold9

/-
  `HoldInv` across a grant to oneself and across a protect, which keeps every handle since all handles of
  `Ref` already have no additional rights.
-/

@[expose] public section

namespace Gabbro.Core.Bridge

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Model (Book admitted admittedStep Program Sys holds_of_decide BookInv usableB_sound)

/-- `HoldInv` across a step whose event gives and takes exactly the handle of `cp` to and from `c`, ends
    nothing, keeps the cells and adds at most `cp` to the handles of `c`. -/
theorem holdInv_regive {P : List Ev} {rd : Reader} {k : Book} {r : Step} {d : Nat}
    {budget : Domain → Option Nat} (hh : HoldInv P rd) (hc : CellInv P rd k)
    (hg : stepGuarantees d budget rd.state r) (hadm : admitted k rd.state r = true) {c : Ctx} {cp : Cap}
    (hcp : cp ∈ rd.state.held c)
    (hheld : ∀ x cap, cap ∈ (rd.next P.length r).state.held x ↔ cap ∈ rd.state.held x ∨ (x = c ∧ cap = cp))
    (hcells : (rd.next P.length r).state.cells = rd.state.cells)
    (hgive : (XL (P ++ [rd.event r])).Gives c (toHandle cp) P.length)
    (ngive : ∀ x h, (XL (P ++ [rd.event r])).Gives x h P.length → x = c ∧ h.base = cp.loc ∧ h.gen = cp.gen)
    (nlose : ∀ x h, (XL (P ++ [rd.event r])).Loses x h P.length → x = c ∧ h = toHandle cp)
    (nend : ∀ b gen, ¬ (XL (P ++ [rd.event r])).Ends P.length b gen) :
    HoldInv (P ++ [rd.event r]) (rd.next P.length r) := by
  obtain ⟨huses, hwraps⟩ := usesWraps_step hh hc hg hadm
  have hlen : P.length < (P ++ [rd.event r]).length := by rw [len_append_one]; exact Nat.lt_succ_self _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, huses, hwraps⟩
  · intro x cap hm
    rcases (hheld x cap).mp hm with hm' | ⟨_, rfl⟩
    · exact hh.full x cap hm'
    · exact hh.full c cap hcp
  · intro x cap hm hl
    rw [hcells] at hl
    by_cases hxc : x = c ∧ cap = cp
    · obtain ⟨rfl, rfl⟩ := hxc
      refine ⟨P.length, hlen, hgive, ?_⟩
      intro l hgl hli
      rw [len_append_one] at hli
      exact absurd hli (by omega)
    · have hm' : cap ∈ rd.state.held x := by
        rcases (hheld x cap).mp hm with h1 | h1
        · exact h1
        · exact absurd h1 hxc
      refine hh_step (hh.held x cap hm' hl) ?_
      intro hlos
      obtain ⟨hx, hcap⟩ := nlose x _ hlos
      exact hxc ⟨hx, toHandle_inj hcap⟩
  · intro x h hH
    obtain ⟨g, hgi, hgv, hno⟩ := hH
    rw [len_append_one] at hgi
    rcases lt_succ_cases hgi with hgl | rfl
    · rcases hh.back x h (hh_back hgl hgv hno) with ⟨cap, hm, h1, h2⟩ | ⟨f, hf, hend⟩
      · exact Or.inl ⟨cap, (hheld x cap).mpr (Or.inl hm), h1, h2⟩
      · exact Or.inr ⟨f, by rw [len_append_one]; exact Nat.lt_succ_of_lt hf, ends_lift hend⟩
    · obtain ⟨rfl, h1, h2⟩ := ngive x h hgv
      exact Or.inl ⟨cp, (hheld x cp).mpr (Or.inr ⟨rfl, rfl⟩), h1.symm, h2.symm⟩
  · intro b cell hcell
    rw [hcells] at hcell
    constructor
    · intro hl
      exact noEnd_step ((hh.live b cell hcell).mp hl) (nend b cell.gen)
    · intro hne
      apply (hh.live b cell hcell).mpr
      intro f hf hend
      exact hne f (by rw [len_append_one]; exact Nat.lt_succ_of_lt hf) (ends_lift hend)
  · intro f b gen hend
    have hfl : f < (P ++ [rd.event r]).length := by
      rcases hend with ⟨_, _, _, hev, _⟩ | ⟨_, _, hev, _⟩ | ⟨_, _, hev, _⟩ | ⟨_, _, hev, _⟩ <;>
        exact lt_of_get_some hev
    rw [len_append_one] at hfl
    rcases lt_succ_cases hfl with hl | rfl
    · obtain ⟨e, a, sz, he, hat⟩ := hh.endsBy f b gen (ends_back hl hend)
      exact ⟨e, a, sz, get_append_of_some he, allocAt_append hat⟩
    · exact absurd hend (nend b gen)
  · intro x h g hgv
    have hgl : g < (P ++ [rd.event r]).length := by
      rcases hgv with ⟨_, _, _, _, _, _, hev, _⟩ | ⟨_, _, hev⟩ | ⟨_, hev, _⟩ <;> exact lt_of_get_some hev
    rw [len_append_one] at hgl
    rcases lt_succ_cases hgl with hl | rfl
    · obtain ⟨a, sz, hat⟩ := hh.givesBy x h g (gives_back hl hgv)
      exact ⟨a, sz, allocAt_append hat⟩
    · obtain ⟨rfl, h1, _⟩ := ngive x h hgv
      obtain ⟨a, sz, hat⟩ := hc.creator x cp hcp
      rw [h1]
      exact ⟨a, sz, allocAt_append hat⟩

end Gabbro.Core.Bridge
