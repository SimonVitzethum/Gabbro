module

public import Core.Trusted.Proofs.Bridge.Control.Crash

/-
  `CrInv` across admitted steps, and crash consistency in the reading of every admitted run.
-/

@[expose] public section

namespace Gabbro.Core.Bridge

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic
open Gabbro.Core.Model (Book admitted admittedStep Program Sys holds_of_decide BookInv)

theorem crInv_step {P : List Ev} {rd : Reader} {k : Book} {r : Step} {d0 : Nat} {budget : Domain → Option Nat}
    {e0 : Ctx → Nat} {m0 : Nat → List Ctx} (hci : CrInv P rd) (hw : WInv e0 m0 P rd k) (hc : CellInv P rd k)
    (hg : stepGuarantees d0 budget rd.state r) (hadm : admitted k rd.state r = true) :
    CrInv (P ++ [rd.event r]) (rd.next P.length r) := by
  have hlast : (P ++ [rd.event r])[P.length]? = some (rd.event r) := get_append_len
  have hlen : (P ++ [rd.event r]).length = P.length + 1 := len_append_one
  refine ⟨?_, ?_, ?_⟩
  · intro w l hwl
    obtain ⟨hh, ee, a, dd, hwe, hwr, hloc⟩ := hwl
    rcases get_append_cases hwe with ⟨hwlt, hwe'⟩ | ⟨rfl, heq⟩
    · rcases hci.open_ w l ⟨hh, ee, a, dd, hwe', hwr, hloc⟩ with hu | ⟨p, hp, hpa⟩
      · rcases unp_step rd.state r l hu with hu' | ⟨c, via, rfl, h1, h2⟩
        · exact Or.inl hu'
        · right
          obtain ⟨_, cell, hcell, _, hgen⟩ := (hg.1 : Usable rd.state c via)
          obtain ⟨n, c', du, _, hev⟩ := hc.toEvent via.loc cell hcell
          rw [hcell] at h2
          refine ⟨P.length, by rw [hlen]; exact Nat.lt_succ_self _, hwlt, c, toHandle via, hlast, n, cell.size,
            cell.owner, cell.label, toKind cell.kind, cell.purpose, c', du, ?_, h1, h2⟩
          show (P ++ [rd.event (.persist c via)])[n]? =
            some (Ev.alloc c' via.loc cell.size via.gen cell.owner cell.label (toKind cell.kind) cell.purpose du)
          rw [hgen]
          exact get_append_of_some hev
      · exact Or.inr ⟨p, by rw [hlen]; exact Nat.lt_succ_of_lt hp, persistAt_append hpa⟩
    · obtain ⟨c, via, ev, ab, rfl, _, hl', hk', _⟩ := event_access_full heq.symm
      left
      rw [← hloc, hl']
      exact unp_write rd.state c via ev ab dd (by rw [← hk']; exact hwr)
  · intro i hi w l hwl hwi
    rcases get_append_cases hi with ⟨hil, hi'⟩ | ⟨rfl, heq⟩
    · obtain ⟨p, hpi, hpa⟩ := hci.crash i hi' w l (wAt_of_append (Nat.lt_trans hwi hil) hwl) hwi
      exact ⟨p, hpi, persistAt_append hpa⟩
    · have hr := event_eq_crash heq.symm
      subst hr
      have hun : rd.state.unpersisted = [] := hg.2.2.2.2.2.2.2.2.2.2.2.1.2
      rcases hci.open_ w l (wAt_of_append hwi hwl) with hu | ⟨p, hp, hpa⟩
      · rw [hun] at hu
        cases hu
      · exact ⟨p, hp, persistAt_append hpa⟩
  · intro i hi j ev hji hj
    rcases get_append_cases hi with ⟨hil, hi'⟩ | ⟨rfl, heq⟩
    · rw [get_append_lt (Nat.lt_trans hji hil)] at hj
      exact hci.zero i hi' j ev hji hj
    · have hr := event_eq_crash heq.symm
      subst hr
      have hst := adm_crash hadm
      rw [get_append_lt hji] at hj
      rcases hw.ctxStarted j ev hj with hcr | hin
      · subst hcr
        rfl
      · rw [hst] at hin
        exact List.mem_singleton.mp hin

theorem fcrInv_kept {d0 : Ctx → Nat} {m0 : Nat → List Ctx} {d : Nat} {budget : Domain → Option Nat} :
    Kept d0 m0 d budget (fun P rd k => FInv P rd k ∧ CrInv P rd) := by
  intro P rd k r hw ⟨hf, hci⟩ hb hg hadm
  exact ⟨fInv_kept P rd k r hw hf hb hg hadm, crInv_step hci hw hf.1.1.1 hg hadm⟩

theorem crInv_start (p : Program) : CrInv [] (startReader p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w l hwl
    obtain ⟨_, _, _, _, hw, _⟩ := hwl
    cases hw
  · intro i hi
    cases hi
  · intro i hi
    cases hi

/-- Crash consistency in the reading of every admitted run: every write before a crash is made durable
    by a persist between them in happens-before. -/
theorem crashConsistent_readB {p : Program} {d : Nat} {budget : Domain → Option Nat} {run : Run}
    (h : AdmRun d budget (Sys.init p).ref Book.empty run) : CrashConsistent (readB p run) := by
  obtain ⟨_, _, _, hci⟩ := kept_readB fcrInv_kept
    ⟨⟨⟨memInv_start p, holdInv_start p⟩, hext_start⟩, crInv_start p⟩ h
  obtain ⟨_, _, hw⟩ := (fInv_readB h).2
  intro i hi w l hwl hhb
  have hwi := hb_lt hw.swf hhb
  obtain ⟨pp, hpi, hwp, c, hh, hp, n, size, owner, label, kind, purpose, c', dur, hn, h1, h2⟩ :=
    hci.crash i hi w l hwl hwi
  obtain ⟨hh', e, a, dd, hwe, _, _⟩ := hwl
  have z1 : e.ctx = 0 := hci.zero i hi w _ hwi hwe
  have z2 : c = 0 := hci.zero i hi pp _ hpi hp
  exact ⟨pp, c, hh, hp, hb_po hwp hwe hp (z1.trans z2.symm), hb_po hpi hp hi z2, n, size, owner, label, kind,
    purpose, ⟨c', dur, hn⟩, h1, h2⟩

end Gabbro.Core.Bridge
