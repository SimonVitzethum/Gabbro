module

public import Core.Trusted.Proofs.K3.M1.Conc.Session2Uniq.ChainFairS
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session2

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  NV:161 (assignment K3-W5 r4): the output-first pair `p_sessC`/`p_sessB`
  has an infinite fair chain of system runs on S over the one link, with
  periodic loop traces, no crash, and every send delivered.
-/

/-- NV:161: an infinite fair chain of system runs on S of the output-first
    pair over the one link, crash-free, with every send delivered. -/
theorem k3m1_nv161 {M : CodeModel} (hE : M.elaborate = elaborateText)
    (hfC : M.srules.forms p_sessC = [p_sessC])
    (htC : M.srules.template p_sessC = sessCTemplate)
    (hfB : M.srules.forms p_sessB = [p_sessB])
    (htB : M.srules.template p_sessB = Session.sessTemplate)
    (haC : M.accepts p_sessC = true) (haB : M.accepts p_sessB = true) :
    (∃ (ps : List String) (oss : Nat → S.Os) (hws : Nat → S.SHw)
      (w : List S.SLink) (trs : Nat → Nat → S.STrace)
      (dlvs : Nat → Nat → Nat → Option Nat), w ≠ [] ∧
      (∀ p ∈ ps, M.accepts p) ∧ (∀ k, k < ps.length →
        M.hwOkS (ps.getD k "") (hws k) ∧
        S.OsOk (M.scontract (ps.getD k "")) (oss k)) ∧
      S.CallersBelow (fun k => M.simage (ps.getD k "")) w ∧
      (∀ l ∈ w, S.DualLink (fun k => M.simage (ps.getD k "")) l) ∧
      S.SysChainS (fun k => M.simage (ps.getD k "")) oss hws ps.length w trs dlvs ∧
      S.FairSysS (fun k => M.simage (ps.getD k "")) oss hws ps.length w trs dlvs ∧
      (∀ t k (i : Nat) (s : S.SState), k < ps.length →
        (trs t k)[i]? ≠ some (s, S.SEv.crash)) ∧
      (∀ t, ∀ l ∈ w, ∀ e ∈ l.ends, ∀ i v,
        S.SendsOn (M.simage (ps.getD e.1 "")) (trs t e.1) i e.2.1 v →
        ∃ t', (dlvs t' e.1 i).isSome)) := by
  obtain ⟨hwC, hwOkC, hbufC, -, -, -⟩ := sessC_hwOkS_exists hE hfC htC
  obtain ⟨hwB, hwOkB, hbufB, -, -, -⟩ := sessB_hwOkS_exists hE hfB htB
  refine ⟨sessCPair, fun _ => S.genericOs, fun k => if k = 0 then hwC else hwB,
    [Session.sessSLink], chainTrs hwC hwB, chainDlv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · exact List.cons_ne_nil _ _
  · intro p hp
    simp only [sessCPair, List.mem_cons, List.mem_singleton, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl
    · exact haC
    · exact haB
  · intro k hk
    have hk2 : k < 2 := hk
    interval_cases k
    · exact ⟨hwOkC, sessC_osOk⟩
    · exact ⟨hwOkB, Session.sess_osOk.2⟩
  · intro l hl
    rw [List.mem_singleton] at hl
    subst hl
    refine ⟨by show (0 : Nat) < 1; omega, 0, 0, [(0, false, 0, 0), (0, true, 0, 0)], ?_, ?_⟩
    · show (M.simage p_sessC).decl.session 0 =
        some (0, false, [(0, false, 0, 0), (0, true, 0, 0)])
      rw [Session.sess_simage_decl_session]
      exact pSessC_decl
    · show (M.simage p_sessB).decl.session 0 =
        some (0, true, [(0, false, 0, 0), (0, true, 0, 0)])
      rw [Session.sess_simage_decl_session]
      exact pSessB_decl
  · intro l hl
    rw [List.mem_singleton] at hl
    subst hl
    refine ⟨0, 0, false, [(0, false, 0, 0), (0, true, 0, 0)], ?_, ?_⟩
    · show (M.simage p_sessC).decl.session 0 =
        some (0, false, [(0, false, 0, 0), (0, true, 0, 0)])
      rw [Session.sess_simage_decl_session]
      exact pSessC_decl
    · show (M.simage p_sessB).decl.session 0 =
        some (0, true, [(0, false, 0, 0), (0, true, 0, 0)])
      rw [Session.sess_simage_decl_session]
      exact pSessB_decl
  · exact chainSysChainS hbufC hbufB hfC htC hfB htB
  · exact chainFairSysS hbufC hbufB hfC htC hfB htB
  · intro t k i s hk
    have hk2 : k < 2 := hk
    interval_cases k
    · exact cPref_no_crash hwC _ i s
    · exact bPref_no_crash hwB _ i s
  · intro t l hl e he i v hs
    rw [List.mem_singleton] at hl
    subst hl
    simp only [Session.sessSLink, S.SLink.ends, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at he
    have ht0 : 6 ≤ t + 26 := le_trans (by omega) (Nat.le_add_left 26 t)
    rcases he with rfl | rfl
    · have hs' : S.SendsOn (M.simage p_sessC) (cPref hwC (chainC t)) i 0 v := hs
      rcases sendsOn_cPref hs' with ⟨rfl, -, rfl⟩ | ⟨rr, rfl, -, rfl⟩
      · refine ⟨(t + 26) + 26 * (0 + 2), ?_⟩
        have hb : 5 ≤ chainB ((t + 26) + 26 * (0 + 2)) := by
          rw [chainB_add26_mul _ _ ht0]
          exact le_trans (show (5 : Nat) ≤ 13 * (0 + 2) by omega)
            (Nat.le_add_right _ _)
        show (chainDlvC (chainB ((t + 26) + 26 * (0 + 2))) 5).isSome = true
        simp only [chainDlvC, hb, ↓reduceIte, Option.isSome_some]
      · have h17le : 17 ≤ 6 + 13 * rr + 11 := by
          rw [form17]
          exact Nat.le_add_right _ _
        have hi5 : ¬ (6 + 13 * rr + 11 = 5) := by
          intro h5
          rw [h5] at h17le
          exact (by omega : ¬ (17 : Nat) ≤ 5) h17le
        have hmod : (6 + 13 * rr + 11 - 17) % 13 = 0 := by
          have e : 6 + 13 * rr + 11 - 17 = 13 * rr := by
            rw [form17, Nat.add_sub_cancel_left]
          rw [e, Nat.mul_mod_right]
        refine ⟨(t + 26) + 26 * (rr + 2), ?_⟩
        have hb : 6 + 13 * rr + 11 + 1 ≤ chainB ((t + 26) + 26 * (rr + 2)) := by
          rw [chainB_add26_mul _ _ ht0]
          have e1 : 6 + 13 * rr + 11 + 1 = 18 + 13 * rr := by
            rw [form17, Nat.add_assoc, Nat.add_comm (13 * rr) 1,
              ← Nat.add_assoc]
          have e2 : 18 + 13 * rr ≤ 13 * (rr + 2) := by
            have e3 : 13 * (rr + 2) = 26 + 13 * rr := by
              rw [Nat.mul_add, Nat.add_comm (13 * rr) (13 * 2)]
            rw [e3]
            exact Nat.add_le_add_right (by omega) _
          rw [e1]
          exact le_trans e2 (Nat.le_add_left _ _)
        show (chainDlvC (chainB ((t + 26) + 26 * (rr + 2)))
          (6 + 13 * rr + 11)).isSome = true
        simp only [chainDlvC, hi5, h17le, hmod, hb, and_true, true_and,
          ↓reduceIte, Option.isSome_some]
    · have hs' : S.SendsOn (M.simage p_sessB) (bPref hwB (chainB t)) i 0 v := hs
      rcases sendsOn_bPref hs' with ⟨rr, rfl, -, rfl⟩
      have hmod : (13 * rr + 11) % 13 = 11 := by
        rw [Nat.add_comm (13 * rr) 11, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (by omega)]
      have h11le : 11 ≤ 13 * rr + 11 := Nat.le_add_left 11 _
      refine ⟨(t + 26) + 26 * (rr + 1), ?_⟩
      have hb : 13 * rr + 11 ≤ chainC ((t + 26) + 26 * (rr + 1)) := by
        rw [chainC_add26_mul _ _ ht0]
        have e3 : 13 * (rr + 1) = 13 + 13 * rr := by
          rw [Nat.mul_add, Nat.mul_one, Nat.add_comm (13 * rr) 13]
        calc 13 * rr + 11 ≤ 13 + 13 * rr := by
              rw [Nat.add_comm (13 * rr) 11]
              exact Nat.add_le_add_right (by omega) _
          _ = 13 * (rr + 1) := e3.symm
          _ ≤ chainC (t + 26) + 13 * (rr + 1) := Nat.le_add_left _ _
      show (chainDlvB (chainC ((t + 26) + 26 * (rr + 1)))
        (13 * rr + 11)).isSome = true
      simp only [chainDlvB, hmod, h11le, hb, and_true, true_and,
        ↓reduceIte, Option.isSome_some]

end Gabbro.Core.Goal.M1.Session2
