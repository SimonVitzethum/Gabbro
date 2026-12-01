module

public import Core.Trusted.Proofs.Bridge.Memory.Hold.Hold14

/-
  `HExt` across admitted steps.
-/

@[expose] public section

namespace Gabbro.Core.Bridge

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Model (Book admitted admittedStep Program Sys holds_of_decide BookInv usableB_sound
  optB_sound)

theorem event_eq_protect {rd : Reader} {r : Step} {c rr : Nat} {h : Handle} (heq : rd.event r = Ev.protect c h rr) :
    ∃ via, r = .protect c via rr ∧ h = toHandle via := by
  cases r with
  | protect c0 via r0 =>
      simp only [Reader.event, Ev.protect.injEq] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      exact ⟨via, rfl, rfl⟩
  | _ => cases heq

theorem event_eq_devicePhase {rd : Reader} {r : Step} {c dev ph : Nat} (heq : rd.event r = Ev.devicePhase c dev ph) :
    r = .devicePhase c dev ph := by
  cases r with
  | devicePhase c0 d0 p0 =>
      simp only [Reader.event, Ev.devicePhase.injEq] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      rfl
  | _ => cases heq

/-- The context of an end, read from the allocation of the cell it ends, is the context that holds the
    handle the cell was given by. -/
theorem end_ctx {P : List Ev} {rd : Reader} {k : Book} (hh : HoldInv P rd) (hc : CellInv P rd k)
    {c : Ctx} {h : Handle} {g f : Nat} (hgv : (XL P).Gives c h g) (hend : (XL P).Ends f h.base h.gen) :
    ∃ e, P[f]? = some e ∧ e.ctx = c := by
  obtain ⟨e, a, sz, he, hat⟩ := hh.endsBy f h.base h.gen hend
  obtain ⟨a', sz', hat'⟩ := hh.givesBy c h g hgv
  have hsame := hc.once a a' e.ctx c h.base sz sz' hat hat'
  subst hsame
  obtain ⟨g1, o1, l1, k1, p1, d1, h1⟩ := hat
  obtain ⟨g2, o2, l2, k2, p2, d2, h2⟩ := hat'
  have h12 := Option.some.inj (h1.symm.trans h2)
  injection h12 with hctx
  exact ⟨e, he, hctx⟩

theorem hext_step {P : List Ev} {rd : Reader} {k : Book} {r : Step} {d0 : Nat} {budget : Domain → Option Nat}
    (hh : HoldInv P rd) (hc : CellInv P rd k) (hx : HExt P) (hg : stepGuarantees d0 budget rd.state r)
    (hadm : admitted k rd.state r = true) : HExt (P ++ [rd.event r]) := by
  have hlast : (P ++ [rd.event r])[P.length]? = some (rd.event r) := get_append_len
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i c dd h a hi
    rcases get_append_cases hi with ⟨_, hi'⟩ | ⟨_, heq⟩
    · exact hx.selfGrant i c dd h a hi'
    · obtain ⟨cap, ab, rfl, _⟩ := event_eq_grant heq.symm
      exact (adm_grant hadm hg c dd cap ab rfl).1
  · intro i c hi h hH
    rcases get_append_cases hi with ⟨hil, hi'⟩ | ⟨rfl, heq⟩
    · obtain ⟨f, hf, hend, e, he, hec⟩ := hx.leak i c hi' h (hh_append (Nat.le_of_lt hil) hH)
      exact ⟨f, hf, ends_lift hend, e, get_append_of_some he, hec⟩
    · have hr := event_eq_endCtx heq.symm
      subst hr
      have hH' := hh_append (Nat.le_refl _) hH
      obtain ⟨g, _, hgv, _⟩ := id hH'
      obtain ⟨cell, hcell, hcg⟩ := gives_cell hh hc hgv
      have hfind : ∃ f, f < P.length ∧ (XL P).Ends f h.base h.gen := by
        rcases hh.back c h hH' with ⟨cap, hm, h1, h2⟩ | hends
        · have hnl : cell.state ≠ .live := by
            refine hg.2.2.1 cap hm cell (by rw [h1]; exact hcell) ?_
            rw [h2, hcg]
          by_contra hno
          apply hnl
          apply (hh.live h.base cell hcell).mpr
          intro f hf hend
          rw [hcg] at hend
          exact hno ⟨f, hf, hend⟩
        · exact hends
      obtain ⟨f, hf, hend⟩ := hfind
      obtain ⟨e, he, hec⟩ := end_ctx hh hc hgv hend
      exact ⟨f, hf, ends_lift hend, e, get_append_of_some he, hec⟩
  · intro i c h rr hi
    rcases get_append_cases hi with ⟨hil, hi'⟩ | ⟨rfl, heq⟩
    · obtain ⟨h0, hH, hb, hgn, hl⟩ := hx.shrink i c h rr hi'
      exact ⟨h0, hh_lift (Nat.le_of_lt hil) hH, hb, hgn, hl⟩
    · obtain ⟨via, rfl, rfl⟩ := event_eq_protect heq.symm
      obtain ⟨hmem, cellU, hcU, hlive, hgen⟩ := (hg.1 : Usable rd.state c via)
      obtain ⟨old, hold, hloc, hgo, hland⟩ := hg.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hH := hh.held c old hold ⟨cellU, by rw [hloc]; exact hcU, hlive, by rw [hgo]; exact hgen⟩
      exact ⟨toHandle old, hh_lift (Nat.le_refl _) hH, hloc, hgo, hland⟩
  · intro i c dev ph hi
    rcases get_append_cases hi with ⟨hil, hi'⟩ | ⟨rfl, heq⟩
    · obtain ⟨h, hH, hb, hw, a, sz, o, l, pu, du, c', ha⟩ := hx.device i c dev ph hi'
      exact ⟨h, hh_lift (Nat.le_of_lt hil) hH, hb, hw, a, sz, o, l, pu, du, c', get_append_of_some ha⟩
    · have hr := event_eq_devicePhase heq.symm
      subst hr
      have hs := adm_step hadm
      simp only [admittedStep, List.any_eq_true, Bool.and_eq_true] at hs
      obtain ⟨cap, hcap, hu, hlw⟩ := hs
      have hlw' := holds_of_decide hlw
      have hus := usableB_sound hu
      obtain ⟨_, cellU, hcU, hlive, hgen⟩ := hus
      have hH := hh.held c cap hcap ⟨cellU, hcU, hlive, hgen⟩
      obtain ⟨cap', _, cell', hc', hkind, hloc', _⟩ := hg.2.2.2.2.2.2.2.2.2.1
      have hsame : cellU = cell' := by
        have h1 := hcU
        rw [hlw'.1, ← hloc'] at h1
        exact Option.some.inj (h1.symm.trans hc')
      subst hsame
      obtain ⟨a, c2, du, _, hev⟩ := hc.toEvent cap.loc cellU hcU
      refine ⟨toHandle cap, hh_lift (Nat.le_refl _) hH, hlw'.1, hlw'.2, a, cellU.size, cellU.owner, cellU.label,
        cellU.purpose, du, c2, ?_⟩
      rw [get_append_lt (lt_of_get_some hev)]
      show P[a]? = some (Ev.alloc c2 dev cellU.size cap.gen cellU.owner cellU.label .device cellU.purpose du)
      rw [hlw'.1] at hev
      have hk : toKind cellU.kind = CellKind.device := by rw [hkind]; rfl
      rw [hgen, ← hk]
      exact hev

end Gabbro.Core.Bridge
