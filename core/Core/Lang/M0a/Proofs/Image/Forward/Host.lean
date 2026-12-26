module

public import Core.Trusted.Proofs.Platform.Refusals
public import Core.Lang.M0a.Proofs.Image.Forward.Follow

/-
  The host of the forward direction: it keeps the contract of every accepted text, and may answer as a run of A did.
-/

@[expose] public section

namespace Gabbro.Core.Lang.M0a.OnS.Forward

open Gabbro.Core Gabbro.Core.Ref Gabbro.Core.Goal

/-- It may give any place, refuse, answer any word, and takes memory back. -/
theorem willing {I : Img} (c : S.OsContract) (hs : I.waits → c.signals = true) : Willing I (S.refusingOs c) where
  maps := fun hist args view mapped b n h1 h2 h3 => by
    have h4 := fits_maps.mpr h2
    refine .inl ⟨rfl, ?_⟩
    rw [if_neg (nofun : (2 : Nat) ≠ 0), if_neg (nofun : (2 : Nat) ≠ 1), if_pos rfl]
    refine .inl ⟨8 * b, h4.2.1, h4.1, by rw [h1]; exact h4.2.2, fun a l h => ?_, rfl⟩
    rw [h1]
    exact h3 (a, l) h
  refuses := fun _ _ _ _ => .inr ⟨.inl ⟨rfl, rfl⟩, rfl⟩
  sends := fun hist args view mapped => by
    obtain ⟨r, ps, h⟩ := S.osOk_genericOs.1.total hist 1 args view mapped
    have h1 := S.osOk_genericOs.1.answerWord _ _ _ _ _ _ _ h
    have h2 : ps = [] := h.1
    subst h2
    exact ⟨r, h1, .inl h⟩
  looks := fun hist args view mapped w hw _ => by
    refine .inl ⟨rfl, ?_⟩
    rw [if_neg (nofun : (9 : Nat) ≠ 0), if_neg (nofun : (9 : Nat) ≠ 1), if_neg (nofun : (9 : Nat) ≠ 2),
      if_neg (nofun : (9 : Nat) ≠ 3), if_neg (nofun : (9 : Nat) ≠ 5), if_pos rfl]
    exact hw
  gives := fun hist args view mapped => by
    refine .inl ⟨rfl, ?_⟩
    rw [if_neg (nofun : (10 : Nat) ≠ 0), if_neg (nofun : (10 : Nat) ≠ 1), if_neg (nofun : (10 : Nat) ≠ 2),
      if_neg (nofun : (10 : Nat) ≠ 3), if_neg (nofun : (10 : Nat) ≠ 5), if_neg (nofun : (10 : Nat) ≠ 9),
      if_neg (nofun : (10 : Nat) ≠ 12)]
  ends := fun hist args view mapped => ⟨0, Nat.two_pow_pos 64, .inl ⟨rfl, by
    rw [if_neg (nofun : (4 : Nat) ≠ 0), if_neg (nofun : (4 : Nat) ≠ 1), if_neg (nofun : (4 : Nat) ≠ 2),
      if_neg (nofun : (4 : Nat) ≠ 3), if_neg (nofun : (4 : Nat) ≠ 5), if_neg (nofun : (4 : Nat) ≠ 9),
      if_neg (nofun : (4 : Nat) ≠ 12)]⟩⟩
  leaves := fun _ => rfl
  wakes := fun _ _ _ _ _ hw => .inl ⟨rfl, by rw [if_pos rfl]; exact hw⟩
  breaks := hs

variable {p : Prog} (M : CodeModel) (ho : M.ownMemory = ownMemory)

/-- The host for a text. -/
abbrev hostOf (t : String) : S.Os := S.refusingOs (M.scontract t)

/-- It keeps the contract of the text. -/
theorem hostOf_ok (hp : p.Accepted) : S.OsOk (M.scontract p.text) (hostOf M p.text) := by
  have hz : osOfText p.text = 0 := by
    have hd := hp.headed
    exact foldl_keep fun d h => by have := hd d h; cases d <;> first | exact this.elim | rfl
  exact S.osOk_refusingOs (by rw [CodeModel.scontract, contractOf, hz]; rfl)
      (by rw [CodeModel.scontract, contractOf, hz]; rfl)
    (by rw [CodeModel.scontract, contractOf, hz]; rfl)

end Gabbro.Core.Lang.M0a.OnS.Forward
