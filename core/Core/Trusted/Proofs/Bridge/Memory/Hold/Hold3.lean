module

public import Core.Trusted.Proofs.Bridge.Memory.Hold.Hold2

/-
  Building blocks for keeping `HoldInv`: what a usable handle of `Ref` gives in B, which handle every use
  or grant of an admitted step goes through, and how holding extends by a step that takes nothing.
-/

@[expose] public section

namespace Gabbro.Core.Bridge

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Model (Book admitted admittedStep Program Sys holds_of_decide BookInv)

/-- A usable handle of `Ref` is held in B, its cell has not ended, and its context allocated it before. -/
theorem usable_obl {P : List Ev} {rd : Reader} {k : Book} {c : Ctx} {via : Cap} (hh : HoldInv P rd)
    (hc : CellInv P rd k) (hu : Usable rd.state c via) :
    HH P c (toHandle via) P.length ∧ NoEndBefore P via.loc via.gen P.length ∧
      ∃ a sz o l kd pu du, a < P.length ∧ P[a]? = some (Ev.alloc c via.loc sz via.gen o l kd pu du) := by
  obtain ⟨hmem, cell, hcell, hlive, hgen⟩ := hu
  refine ⟨hh.held c via hmem ⟨cell, hcell, hlive, hgen⟩, ?_, ?_⟩
  · rw [hgen]
    exact (hh.live via.loc cell hcell).mp hlive
  · obtain ⟨a, sz, g, o, l, kd, pu, du, hev⟩ := hc.creator c via hmem
    obtain ⟨cellX, hcX, _, hg, _⟩ := hc.ofEvent a c via.loc sz g o l pu du kd hev
    rw [hcell] at hcX
    cases hcX
    refine ⟨a, sz, o, l, kd, pu, du, lt_of_get_some hev, ?_⟩
    rw [hgen, hg]
    exact hev

/-- Holding extends across an appended event that does not take the handle. -/
theorem hh_step {P : List Ev} {e : Ev} {c : Ctx} {h : Handle} (hh : HH P c h P.length)
    (hno : ¬ (XL (P ++ [e])).Loses c h P.length) : HH (P ++ [e]) c h (P ++ [e]).length := by
  obtain ⟨g, hgi, hgv, hnl⟩ := hh_lift (e := e) (Nat.le_refl _) hh
  refine ⟨g, by rw [len_append_one]; exact Nat.lt_succ_of_lt hgi, hgv, ?_⟩
  intro l hgl hli hlos
  rw [len_append_one] at hli
  rcases lt_succ_cases hli with hl | rfl
  · exact hnl l hgl hl hlos
  · exact hno hlos

/-- No end before the new length, from none before the old one and none at the appended event. -/
theorem noEnd_step {P : List Ev} {e : Ev} {b gen : Nat} (hn : NoEndBefore P b gen P.length)
    (hno : ¬ (XL (P ++ [e])).Ends P.length b gen) : NoEndBefore (P ++ [e]) b gen (P ++ [e]).length := by
  intro f hf hend
  rw [len_append_one] at hf
  rcases lt_succ_cases hf with hl | rfl
  · exact hn f hl (ends_back hl hend)
  · exact hno hend

theorem noEnd_lift {P : List Ev} {e : Ev} {b gen i : Nat} (hi : i ≤ P.length) (hn : NoEndBefore P b gen i) :
    NoEndBefore (P ++ [e]) b gen i :=
  fun f hf hend => hn f hf (ends_back (Nat.lt_of_lt_of_le hf hi) hend)

/-- Every use or grant of an admitted step goes through a usable handle of its context. -/
theorem uses_usable {rd : Reader} {k : Book} {r : Step} {d : Nat} {budget : Domain → Option Nat}
    (hg : stepGuarantees d budget rd.state r) (hadm : admitted k rd.state r = true) {c : Ctx} {h : Handle}
    (hu : (rd.event r).Uses c h ∨ ∃ dd a, rd.event r = .grant c dd h a) :
    ∃ via, Usable rd.state c via ∧ h = toHandle via := by
  have hacc := adm_access hadm
  have hms := hg.1
  rcases hu with hu | ⟨dd, a, he⟩
  · cases r with
    | access c0 via ev ab dur =>
        obtain ⟨rfl, hc⟩ := hu
        have h1 : ev.ctx = c0 := hacc c0 via ev ab dur rfl
        have h2 : c = c0 := hc.symm.trans h1
        subst h2
        exact ⟨via, hms.1, rfl⟩
    | free c0 via dur =>
        obtain ⟨rfl, rfl⟩ := hu
        exact ⟨via, hms.1, rfl⟩
    | quarantine c0 via =>
        obtain ⟨rfl, rfl⟩ := hu
        exact ⟨via, hms, rfl⟩
    | protect c0 via rights =>
        obtain ⟨rfl, rfl⟩ := hu
        exact ⟨via, hms, rfl⟩
    | crypto c0 key nonce purpose algo dur =>
        obtain ⟨rfl, rfl⟩ := hu
        exact ⟨key, hms, rfl⟩
    | wrap c0 key dest =>
        obtain ⟨rfl, rfl⟩ := hu
        exact ⟨key, hms.1, rfl⟩
    | erase c0 via =>
        obtain ⟨rfl, rfl⟩ := hu
        exact ⟨via, hms, rfl⟩
    | persist c0 via =>
        obtain ⟨rfl, rfl⟩ := hu
        exact ⟨via, hms, rfl⟩
    | revoke c0 via =>
        obtain ⟨rfl, rfl⟩ := hu
        exact ⟨via, hms, rfl⟩
    | takeBack c0 via =>
        obtain ⟨rfl, rfl⟩ := hu
        exact ⟨via, hms, rfl⟩
    | _ => exact False.elim hu
  · cases r with
    | grant c0 d0 cap ab =>
        simp only [Reader.event, Ev.grant.injEq] at he
        obtain ⟨rfl, rfl, rfl, _⟩ := he
        exact ⟨cap, hg.2.2.2.2.2.2.1, rfl⟩
    | _ => cases he

end Gabbro.Core.Bridge
