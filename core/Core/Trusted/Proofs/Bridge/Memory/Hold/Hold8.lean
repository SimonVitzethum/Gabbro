module

public import Core.Trusted.Proofs.Bridge.Memory.Hold.Hold7

/-
  `HoldInv` across the four steps that end a cell.
-/

@[expose] public section

namespace Gabbro.Core.Bridge

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Model (Book admitted admittedStep Program Sys holds_of_decide BookInv usableB_sound)

theorem holdInv_free {P : List Ev} {rd : Reader} {k : Book} {d : Nat} {budget : Domain → Option Nat}
    {c : Ctx} {via : Cap} {dur : Nat} (hh : HoldInv P rd) (hc : CellInv P rd k)
    (hg : stepGuarantees d budget rd.state (.free c via dur)) (hadm : admitted k rd.state (.free c via dur) = true) :
    HoldInv (P ++ [rd.event (.free c via dur)]) (rd.next P.length (.free c via dur)) := by
  obtain ⟨ng, nl, ne⟩ := endEvent_props (P := P) (e := rd.event (.free c via dur)) (c := c) (via := via)
    (Or.inl ⟨dur, rfl⟩)
  exact holdInv_ending hh hc hg hadm hg.1.1 (st := .freed) (fun h => by cases h) rfl
    (fun _ _ h => h) (fun _ _ h => Or.inl h) ng nl ne rfl

theorem holdInv_quarantine {P : List Ev} {rd : Reader} {k : Book} {d : Nat} {budget : Domain → Option Nat}
    {c : Ctx} {via : Cap} (hh : HoldInv P rd) (hc : CellInv P rd k)
    (hg : stepGuarantees d budget rd.state (.quarantine c via))
    (hadm : admitted k rd.state (.quarantine c via) = true) :
    HoldInv (P ++ [rd.event (.quarantine c via)]) (rd.next P.length (.quarantine c via)) := by
  obtain ⟨ng, nl, ne⟩ := endEvent_props (P := P) (e := rd.event (.quarantine c via)) (c := c) (via := via)
    (Or.inr (Or.inl rfl))
  exact holdInv_ending hh hc hg hadm hg.1 (st := .quarantined) (fun h => by cases h) rfl
    (fun _ _ h => h) (fun _ _ h => Or.inl h) ng nl ne rfl

theorem holdInv_takeBack {P : List Ev} {rd : Reader} {k : Book} {d : Nat} {budget : Domain → Option Nat}
    {c : Ctx} {via : Cap} (hh : HoldInv P rd) (hc : CellInv P rd k)
    (hg : stepGuarantees d budget rd.state (.takeBack c via))
    (hadm : admitted k rd.state (.takeBack c via) = true) :
    HoldInv (P ++ [rd.event (.takeBack c via)]) (rd.next P.length (.takeBack c via)) := by
  obtain ⟨ng, nl, ne⟩ := endEvent_props (P := P) (e := rd.event (.takeBack c via)) (c := c) (via := via)
    (Or.inr (Or.inr (Or.inl rfl)))
  exact holdInv_ending hh hc hg hadm hg.1 (st := .quarantined) (fun h => by cases h) rfl
    (fun _ _ h => h) (fun _ _ h => Or.inl h) ng nl ne rfl

theorem holdInv_revoke {P : List Ev} {rd : Reader} {k : Book} {d : Nat} {budget : Domain → Option Nat}
    {c : Ctx} {via : Cap} (hh : HoldInv P rd) (hc : CellInv P rd k)
    (hg : stepGuarantees d budget rd.state (.revoke c via))
    (hadm : admitted k rd.state (.revoke c via) = true) :
    HoldInv (P ++ [rd.event (.revoke c via)]) (rd.next P.length (.revoke c via)) := by
  obtain ⟨ng, nl, ne⟩ := endEvent_props (P := P) (e := rd.event (.revoke c via)) (c := c) (via := via)
    (Or.inr (Or.inr (Or.inr rfl)))
  refine holdInv_ending hh hc hg hadm hg.1 (st := .quarantined) (fun h => by cases h) rfl ?_ ?_ ng nl ne rfl
  · intro x cap hm
    have hm' : cap ∈ upd rd.state.held c ((rd.state.held c).filter fun y => decide (y ≠ via)) x := hm
    rcases mem_upd_list hm' with ⟨rfl, hf⟩ | ⟨_, hf⟩
    · exact (List.mem_filter.mp hf).1
    · exact hf
  · intro x cap hm
    by_cases hx : x = c
    · subst hx
      by_cases hcv : cap = via
      · exact Or.inr ⟨rfl, hcv⟩
      · left
        show cap ∈ upd rd.state.held x ((rd.state.held x).filter fun y => decide (y ≠ via)) x
        unfold upd
        rw [if_pos rfl]
        exact List.mem_filter.mpr ⟨hm, decide_eq_true hcv⟩
    · left
      show cap ∈ upd rd.state.held c ((rd.state.held c).filter fun y => decide (y ≠ via)) x
      unfold upd
      rw [if_neg hx]
      exact hm

end Gabbro.Core.Bridge
