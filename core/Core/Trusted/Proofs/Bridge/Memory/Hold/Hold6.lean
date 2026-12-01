module

public import Core.Trusted.Proofs.Bridge.Memory.Hold.Hold5

/-
  `HoldInv` across a step that ends the cell of a usable handle: a free, a quarantine, a take-back or a
  revoke. The cell leaves the live state, the event ends it in B and takes the handle away, and at most
  that handle leaves the handles of its context.
-/

@[expose] public section

namespace Gabbro.Core.Bridge

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Model (Book admitted admittedStep Program Sys holds_of_decide BookInv usableB_sound)

theorem holdInv_ending {P : List Ev} {rd : Reader} {k : Book} {r : Step} {d : Nat}
    {budget : Domain → Option Nat} (hh : HoldInv P rd) (hc : CellInv P rd k)
    (hg : stepGuarantees d budget rd.state r) (hadm : admitted k rd.state r = true)
    {c : Ctx} {via : Cap} {st : CellState} (hus : Usable rd.state c via) (hst : st ≠ .live)
    (hcells : (rd.next P.length r).state.cells =
      upd rd.state.cells via.loc ((rd.state.cells via.loc).map fun (cell : Cell) => { cell with state := st }))
    (hheld : ∀ x cap, cap ∈ (rd.next P.length r).state.held x → cap ∈ rd.state.held x)
    (hheld2 : ∀ x cap, cap ∈ rd.state.held x → cap ∈ (rd.next P.length r).state.held x ∨ (x = c ∧ cap = via))
    (ngive : ∀ x h, ¬ (XL (P ++ [rd.event r])).Gives x h P.length)
    (nlose : ∀ x h, (XL (P ++ [rd.event r])).Loses x h P.length → x = c ∧ h = toHandle via)
    (nend : ∀ b gen, (XL (P ++ [rd.event r])).Ends P.length b gen ↔ b = via.loc ∧ gen = via.gen)
    (ectx : (rd.event r).ctx = c) :
    HoldInv (P ++ [rd.event r]) (rd.next P.length r) := by
  obtain ⟨hmem, cell0, hcell0, hlive0, hgen0⟩ := hus
  obtain ⟨huses, hwraps⟩ := usesWraps_step hh hc hg hadm
  have hcellsAt : ∀ b, (rd.next P.length r).state.cells b =
      if b = via.loc then (rd.state.cells via.loc).map (fun (cell : Cell) => { cell with state := st })
      else rd.state.cells b := by
    intro b
    rw [hcells]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, huses, hwraps⟩
  · intro x cap hm
    exact hh.full x cap (hheld x cap hm)
  · intro x cap hm ⟨cell, hcell, hl, hgc⟩
    rw [hcellsAt] at hcell
    split at hcell
    · rw [hcell0] at hcell
      cases hcell
      exact absurd hl hst
    · next hne =>
        refine hh_step (hh.held x cap (hheld x cap hm) ⟨cell, hcell, hl, hgc⟩) ?_
        intro hlos
        obtain ⟨_, hh'⟩ := nlose x _ hlos
        exact hne (congrArg Handle.base hh')
  · intro x h hH
    obtain ⟨g, hgi, hgv, hno⟩ := hH
    rw [len_append_one] at hgi
    rcases lt_succ_cases hgi with hgl | rfl
    · rcases hh.back x h (hh_back hgl hgv hno) with ⟨cap, hm, h1, h2⟩ | ⟨f, hf, hend⟩
      · rcases hheld2 x cap hm with hm' | ⟨rfl, rfl⟩
        · exact Or.inl ⟨cap, hm', h1, h2⟩
        · refine Or.inr ⟨P.length, by rw [len_append_one]; exact Nat.lt_succ_self _, ?_⟩
          rw [← h1, ← h2]
          exact (nend _ _).mpr ⟨rfl, rfl⟩
      · exact Or.inr ⟨f, by rw [len_append_one]; exact Nat.lt_succ_of_lt hf, ends_lift hend⟩
    · exact absurd hgv (ngive x h)
  · intro b cell hcell
    rw [hcellsAt] at hcell
    split at hcell
    · next hb =>
        subst hb
        rw [hcell0] at hcell
        cases hcell
        constructor
        · intro hl
          exact absurd hl hst
        · intro hne
          exact absurd ((nend _ _).mpr ⟨rfl, hgen0.symm⟩)
            (hne P.length (by rw [len_append_one]; exact Nat.lt_succ_self _))
    · next hne =>
        constructor
        · intro hl
          refine noEnd_step ((hh.live b cell hcell).mp hl) ?_
          intro hend
          exact hne ((nend b cell.gen).mp hend).1
        · intro hn
          apply (hh.live b cell hcell).mpr
          intro f hf hend
          exact hn f (by rw [len_append_one]; exact Nat.lt_succ_of_lt hf) (ends_lift hend)
  · intro f b gen hend
    have hfl : f < (P ++ [rd.event r]).length := by
      rcases hend with ⟨_, _, _, hev, _⟩ | ⟨_, _, hev, _⟩ | ⟨_, _, hev, _⟩ | ⟨_, _, hev, _⟩ <;>
        exact lt_of_get_some hev
    rw [len_append_one] at hfl
    rcases lt_succ_cases hfl with hl | rfl
    · obtain ⟨e, a, sz, he, hat⟩ := hh.endsBy f b gen (ends_back hl hend)
      exact ⟨e, a, sz, get_append_of_some he, allocAt_append hat⟩
    · obtain ⟨hb, _⟩ := (nend b gen).mp hend
      subst hb
      obtain ⟨a, sz, hat⟩ := hc.creator c via hmem
      refine ⟨rd.event r, a, sz, get_append_len, ?_⟩
      rw [ectx]
      exact allocAt_append hat
  · intro x h g hgv
    have hgl : g < (P ++ [rd.event r]).length := by
      rcases hgv with ⟨_, _, _, _, _, _, hev, _⟩ | ⟨_, _, hev⟩ | ⟨_, hev, _⟩ <;> exact lt_of_get_some hev
    rw [len_append_one] at hgl
    rcases lt_succ_cases hgl with hl | rfl
    · obtain ⟨a, sz, hat⟩ := hh.givesBy x h g (gives_back hl hgv)
      exact ⟨a, sz, allocAt_append hat⟩
    · exact absurd hgv (ngive x h)

end Gabbro.Core.Bridge
