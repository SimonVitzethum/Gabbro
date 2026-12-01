module

public import Core.Trusted.Proofs.Bridge.Memory.Hold.Hold8

/-
  `HoldInv` across the end of a context and across a grant to oneself.
-/

@[expose] public section

namespace Gabbro.Core.Bridge

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Model (Book admitted admittedStep Program Sys holds_of_decide BookInv usableB_sound)

/-- `HoldInv` across a step that changes no handle and no cell and whose event gives nothing, ends
    nothing, and takes no handle of a live cell that `Ref` holds. -/
theorem holdInv_quiet {P : List Ev} {rd : Reader} {k : Book} {r : Step} {d : Nat}
    {budget : Domain → Option Nat} (hh : HoldInv P rd) (hc : CellInv P rd k)
    (hg : stepGuarantees d budget rd.state r) (hadm : admitted k rd.state r = true)
    (hheld : (rd.next P.length r).state.held = rd.state.held)
    (hcells : (rd.next P.length r).state.cells = rd.state.cells)
    (ngive : ∀ x h, ¬ (XL (P ++ [rd.event r])).Gives x h P.length)
    (nend : ∀ b gen, ¬ (XL (P ++ [rd.event r])).Ends P.length b gen)
    (nlose : ∀ x cap, cap ∈ rd.state.held x →
      (∃ cell, rd.state.cells cap.loc = some cell ∧ cell.state = .live ∧ cap.gen = cell.gen) →
      ¬ (XL (P ++ [rd.event r])).Loses x (toHandle cap) P.length) :
    HoldInv (P ++ [rd.event r]) (rd.next P.length r) := by
  obtain ⟨huses, hwraps⟩ := usesWraps_step hh hc hg hadm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, huses, hwraps⟩
  · intro c cap hm
    rw [hheld] at hm
    exact hh.full c cap hm
  · intro c cap hm hl
    rw [hheld] at hm
    rw [hcells] at hl
    exact hh_step (hh.held c cap hm hl) (nlose c cap hm hl)
  · intro c h hH
    obtain ⟨g, hgi, hgv, hno⟩ := hH
    rw [len_append_one] at hgi
    rcases lt_succ_cases hgi with hgl | rfl
    · rcases hh.back c h (hh_back hgl hgv hno) with ⟨cap, hm, h1, h2⟩ | ⟨f, hf, hend⟩
      · rw [hheld]
        exact Or.inl ⟨cap, hm, h1, h2⟩
      · exact Or.inr ⟨f, by rw [len_append_one]; exact Nat.lt_succ_of_lt hf, ends_lift hend⟩
    · exact absurd hgv (ngive c h)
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
  · intro c h g hgv
    have hgl : g < (P ++ [rd.event r]).length := by
      rcases hgv with ⟨_, _, _, _, _, _, hev, _⟩ | ⟨_, _, hev⟩ | ⟨_, hev, _⟩ <;> exact lt_of_get_some hev
    rw [len_append_one] at hgl
    rcases lt_succ_cases hgl with hl | rfl
    · obtain ⟨a, sz, hat⟩ := hh.givesBy c h g (gives_back hl hgv)
      exact ⟨a, sz, allocAt_append hat⟩
    · exact absurd hgv (ngive c h)

theorem holdInv_endCtx {P : List Ev} {rd : Reader} {k : Book} {d : Nat} {budget : Domain → Option Nat}
    {c : Ctx} (hh : HoldInv P rd) (hc : CellInv P rd k) (hg : stepGuarantees d budget rd.state (.endCtx c))
    (hadm : admitted k rd.state (.endCtx c) = true) :
    HoldInv (P ++ [rd.event (.endCtx c)]) (rd.next P.length (.endCtx c)) := by
  have hP : (P ++ [rd.event (.endCtx c)])[P.length]? = some (Ev.endCtx c) := get_append_len
  refine holdInv_quiet hh hc hg hadm rfl rfl ?_ ?_ ?_
  · intro x h hgv
    rcases hgv with ⟨_, _, _, _, _, _, hev, _⟩ | ⟨_, _, hev⟩ | ⟨_, hev, _⟩ <;>
      have hx := Option.some.inj (hP.symm.trans hev) <;> cases hx
  · intro b gen hend
    rcases hend with ⟨_, _, _, hev, _⟩ | ⟨_, _, hev, _⟩ | ⟨_, _, hev, _⟩ | ⟨_, _, hev, _⟩ <;>
      have hx := Option.some.inj (hP.symm.trans hev) <;> cases hx
  · intro x cap hm ⟨cell, hcell, hl, hgc⟩ hlos
    have hx : x = c := by
      rcases hlos with ⟨_, _, hev⟩ | ⟨_, hev⟩ | hev | hev | hev | ⟨_, hev⟩ | hev <;>
        have hx := Option.some.inj (hP.symm.trans hev) <;> first | (cases hx; done) | (cases hx; rfl)
    subst hx
    exact hg.2.2.1 cap hm cell hcell hgc hl

end Gabbro.Core.Bridge
