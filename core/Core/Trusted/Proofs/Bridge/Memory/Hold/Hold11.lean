module

public import Core.Trusted.Proofs.Bridge.Memory.Hold.Hold10

/-
  `HoldInv` across a grant to oneself and across a protect.
-/

@[expose] public section

namespace Gabbro.Core.Bridge

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Model (Book admitted admittedStep Program Sys holds_of_decide BookInv usableB_sound)

theorem holdInv_grant {P : List Ev} {rd : Reader} {k : Book} {d0 : Nat} {budget : Domain → Option Nat}
    {c dd : Ctx} {cp : Cap} {a : Option Msg} (hh : HoldInv P rd) (hc : CellInv P rd k)
    (hg : stepGuarantees d0 budget rd.state (.grant c dd cp a))
    (hadm : admitted k rd.state (.grant c dd cp a) = true) :
    HoldInv (P ++ [rd.event (.grant c dd cp a)]) (rd.next P.length (.grant c dd cp a)) := by
  obtain ⟨hcd, hcp⟩ := adm_grant hadm hg c dd cp a rfl
  subst hcd
  have hP : (P ++ [rd.event (.grant c c cp a)])[P.length]? =
      some (Ev.grant c c (toHandle cp) (a.bind rd.answerIndex)) := get_append_len
  refine holdInv_regive hh hc hg hadm hcp ?_ rfl ?_ ?_ ?_ ?_
  · intro x cap
    show cap ∈ upd (upd rd.state.held c ((rd.state.held c).filter fun y => decide (y ≠ cp))) c
      (cp :: rd.state.held c) x ↔ _
    unfold upd
    by_cases hx : x = c
    · subst hx
      rw [if_pos rfl]
      constructor
      · intro hm
        rcases List.mem_cons.mp hm with h1 | h1
        · exact Or.inr ⟨rfl, h1⟩
        · exact Or.inl h1
      · rintro (h1 | ⟨_, rfl⟩)
        · exact List.Mem.tail _ h1
        · exact List.Mem.head _
    · rw [if_neg hx, if_neg hx]
      constructor
      · exact Or.inl
      · rintro (h1 | ⟨h1, _⟩)
        · exact h1
        · exact absurd h1 hx
  · exact Or.inr (Or.inl ⟨c, _, hP⟩)
  · intro x h hgv
    rcases hgv with ⟨_, _, _, _, _, _, hev, _⟩ | ⟨_, _, hev⟩ | ⟨_, hev, _⟩ <;>
      have hx := Option.some.inj (hP.symm.trans hev)
    · cases hx
    · cases hx
      exact ⟨rfl, rfl, rfl⟩
    · cases hx
  · intro x h hlos
    rcases hlos with ⟨_, _, hev⟩ | ⟨_, hev⟩ | hev | hev | hev | ⟨_, hev⟩ | hev <;>
      have hx := Option.some.inj (hP.symm.trans hev) <;> cases hx
    exact ⟨rfl, rfl⟩
  · intro b gen hend
    rcases hend with ⟨_, _, _, hev, _⟩ | ⟨_, _, hev, _⟩ | ⟨_, _, hev, _⟩ | ⟨_, _, hev, _⟩ <;>
      have hx := Option.some.inj (hP.symm.trans hev) <;> cases hx

theorem held_protect {s : State} {c : Ctx} {via : Cap} (h0 : ∀ cap ∈ s.held c, cap.rights = 0) :
    (Step.apply s (.protect c via 0)).held = s.held := by
  funext x
  show upd s.held c ((s.held c).map fun cap =>
    if cap.loc = via.loc ∧ cap.gen = via.gen then { cap with rights := 0 } else cap) x = s.held x
  unfold upd
  split
  · next hx =>
      subst hx
      rw [List.map_congr_left (g := id), List.map_id]
      intro cap hm
      split
      · show { cap with rights := 0 } = cap
        rw [← h0 cap hm]
      · rfl
  · rfl

theorem holdInv_protect {P : List Ev} {rd : Reader} {k : Book} {d0 : Nat} {budget : Domain → Option Nat}
    {c : Ctx} {via : Cap} {rights : Nat} (hh : HoldInv P rd) (hc : CellInv P rd k)
    (hg : stepGuarantees d0 budget rd.state (.protect c via rights))
    (hadm : admitted k rd.state (.protect c via rights) = true) :
    HoldInv (P ++ [rd.event (.protect c via rights)]) (rd.next P.length (.protect c via rights)) := by
  have hus : Usable rd.state c via := hg.1
  have hvia0 := (hh.full c via hus.1).1
  have hr0 : rights = 0 := by
    obtain ⟨old, hold, _, _, hland⟩ := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [(hh.full c old hold).1] at hland
    exact hland.symm.trans (Nat.and_zero rights)
  subst hr0
  have hP : (P ++ [rd.event (.protect c via 0)])[P.length]? = some (Ev.protect c (toHandle via) 0) :=
    get_append_len
  have hheld' : (rd.next P.length (.protect c via 0)).state.held = rd.state.held :=
    held_protect fun cap hm => (hh.full c cap hm).1
  refine holdInv_regive hh hc hg hadm hus.1 ?_ rfl ?_ ?_ ?_ ?_
  · intro x cap
    rw [hheld']
    constructor
    · exact Or.inl
    · rintro (h1 | ⟨rfl, rfl⟩)
      · exact h1
      · exact hus.1
  · refine Or.inr (Or.inr ⟨toHandle via, ?_, rfl, rfl, rfl⟩)
    show _ = some (Ev.protect c (toHandle via) via.rights)
    rw [hvia0]
    exact hP
  · intro x h hgv
    rcases hgv with ⟨_, _, _, _, _, _, hev, _⟩ | ⟨_, _, hev⟩ | ⟨h0, hev, hb, hgn, _⟩ <;>
      have hx := Option.some.inj (hP.symm.trans hev)
    · cases hx
    · cases hx
    · injection hx with hx1 hx2 _
      subst hx1
      subst hx2
      exact ⟨rfl, hb.symm, hgn.symm⟩
  · intro x h hlos
    rcases hlos with ⟨_, _, hev⟩ | ⟨_, hev⟩ | hev | hev | hev | ⟨_, hev⟩ | hev <;>
      have hx := Option.some.inj (hP.symm.trans hev) <;> cases hx
    exact ⟨rfl, rfl⟩
  · intro b gen hend
    rcases hend with ⟨_, _, _, hev, _⟩ | ⟨_, _, hev, _⟩ | ⟨_, _, hev, _⟩ | ⟨_, _, hev, _⟩ <;>
      have hx := Option.some.inj (hP.symm.trans hev) <;> cases hx

end Gabbro.Core.Bridge
