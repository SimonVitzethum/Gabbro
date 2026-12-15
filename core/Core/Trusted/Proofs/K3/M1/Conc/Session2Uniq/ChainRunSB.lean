module

public import Core.Trusted.Proofs.K3.M1.Conc.Session2Uniq.ChainRunS
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session2

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The system runs of the block schedule on S (assignment K3-W5 r4, NV:161),
  `p_sessB` to `p_sessC` direction, the rank causality, and the chain.
-/

/-- Deliveries from `p_sessB` arrive at `p_sessC`. -/
theorem chainDlvB_recvs {M : CodeModel} {hwC hwB : S.SHw} {t i j v : Nat}
    (hd : chainDlvB (chainC t) i = some j)
    (hs : S.SendsOn (M.simage p_sessB) (bPref hwB (chainB t)) i 0 v) :
    S.RecvsOn (M.simage p_sessC) (cPref hwC (chainC t)) j 0 v := by
  rcases sendsOn_bPref hs with ⟨rr, rfl, -, rfl⟩
  have hmod : (13 * rr + 11) % 13 = 11 := by
    rw [Nat.add_comm (13 * rr) 11, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
  have h11le : 11 ≤ 13 * rr + 11 := Nat.le_add_left 11 _
  by_cases hb : 13 * rr + 11 ≤ chainC t
  · simp only [chainDlvB, hmod, h11le, hb, and_true, true_and,
      ↓reduceIte] at hd
    injection hd with hj
    subst hj
    have e : 13 * rr + 11 - 1 = 6 + 13 * rr + 4 := by
      have e1 : 13 * rr + 11 - 1 = 13 * rr + 10 := rfl
      rw [e1, form10, Nat.add_comm (13 * rr) 10]
    rw [e]
    have hlt : 6 + 13 * rr + 4 < chainC t := by
      rw [← e]
      exact Nat.lt_of_lt_of_le
        (Nat.sub_lt_of_pos_le (by omega) (Nat.le_add_left 1 _)) hb
    exact recvsOn_cPref4 hlt
  · simp only [chainDlvB, hmod, h11le, hb, and_true, true_and,
      ↓reduceIte] at hd
    cases hd

/-- Deliveries from `p_sessB` are in order. -/
theorem chainDlvB_inorder {M : CodeModel} {hwC hwB : S.SHw} {t i i' j' v v' : Nat}
    (hii' : i < i')
    (hs : S.SendsOn (M.simage p_sessB) (bPref hwB (chainB t)) i 0 v)
    (hs' : S.SendsOn (M.simage p_sessB) (bPref hwB (chainB t)) i' 0 v')
    (hd : chainDlvB (chainC t) i' = some j') :
    ∃ j, chainDlvB (chainC t) i = some j ∧ j < j' := by
  rcases sendsOn_bPref hs with ⟨a, rfl, -, rfl⟩
  rcases sendsOn_bPref hs' with ⟨b, rfl, -, rfl⟩
  have hmod : (13 * a + 11) % 13 = 11 := by
    rw [Nat.add_comm (13 * a) 11, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
  have h11le : 11 ≤ 13 * a + 11 := Nat.le_add_left 11 _
  have hmod' : (13 * b + 11) % 13 = 11 := by
    rw [Nat.add_comm (13 * b) 11, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
  have h11le' : 11 ≤ 13 * b + 11 := Nat.le_add_left 11 _
  by_cases hb : 13 * b + 11 ≤ chainC t
  · simp only [chainDlvB, hmod', h11le', hb, and_true, true_and,
      ↓reduceIte] at hd
    injection hd with hj
    subst hj
    have hb2 : 13 * a + 11 ≤ chainC t :=
      le_trans (Nat.le_of_lt hii') hb
    refine ⟨13 * a + 11 - 1,
      by simp only [chainDlvB, hmod, h11le, hb2, and_true, true_and,
        ↓reduceIte], ?_⟩
    have e1 : 13 * a + 11 - 1 = 13 * a + 10 := rfl
    have e2 : 13 * b + 11 - 1 = 13 * b + 10 := rfl
    rw [e1, e2]
    have hab : a < b := by
      by_contra hcon
      have hbale : b ≤ a := Nat.not_lt.mp hcon
      have hle1 : 13 * b + 11 ≤ 13 * a + 11 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left 13 hbale) _
      exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hle1 hii')
    exact Nat.add_lt_add_right
      ((Nat.mul_lt_mul_left (show (0 : Nat) < 13 by decide)).mpr hab) _
  · simp only [chainDlvB, hmod', h11le', hb, and_true, true_and,
      ↓reduceIte] at hd
    cases hd

/-- Every `p_sessC` receipt in the schedule is a delivered `p_sessB` send. -/
theorem chainDlvB_receipts {M : CodeModel} {hwC hwB : S.SHw} {t j v : Nat}
    (hrec : S.RecvsOn (M.simage p_sessC) (cPref hwC (chainC t)) j 0 v) :
    ∃ i, chainDlvB (chainC t) i = some j ∧
      S.SendsOn (M.simage p_sessB) (bPref hwB (chainB t)) i 0 v := by
  have hrec2 := hrec
  obtain ⟨k, l, s, nn, args, r', ps, hi, hv, hin2, -⟩ := hrec2
  have hjlt : j < chainC t := by
    by_contra hc
    have hnone : (cPref hwC (chainC t))[j]? = none :=
      List.getElem?_eq_none_iff.mpr (by
        rw [cPref_length]
        exact Nat.not_lt.mp hc)
    rw [hnone] at hi
    cases hi
  rcases recvsOn_cPref hrec with ⟨rr, rfl, -, rfl⟩
  have hmod : (13 * rr + 11) % 13 = 11 := by
    rw [Nat.add_comm (13 * rr) 11, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
  have h11le : 11 ≤ 13 * rr + 11 := Nat.le_add_left 11 _
  have hb : 13 * rr + 11 ≤ chainC t := by
    have e : (6 + 13 * rr + 4) + 1 = 11 + 13 * rr := by
      rw [form10, Nat.add_assoc, Nat.add_comm (13 * rr) 1, ← Nat.add_assoc]
    have hjlt2 : (6 + 13 * rr + 4) + 1 ≤ chainC t := hjlt
    rw [e] at hjlt2
    rwa [Nat.add_comm (13 * rr) 11]
  have hlt : 13 * rr + 11 < chainB t := by
    have hb' : 11 + 13 * rr ≤ chainC t := by
      rwa [Nat.add_comm (13 * rr) 11] at hb
    have hcc := chainC_to_chainB hb'
    have e2 : 13 * rr + 11 + 1 = 12 + 13 * rr := by
      rw [Nat.add_assoc, Nat.add_comm (13 * rr) 11, ← Nat.add_assoc,
        Nat.add_comm (11 + 1) (13 * rr)]
    show 13 * rr + 11 + 1 ≤ chainB t
    rw [e2]
    exact hcc
  refine ⟨13 * rr + 11, ?_, sendsOn_bPref11 hlt⟩
  simp only [chainDlvB, hmod, h11le, hb, and_true, true_and, ↓reduceIte]
  have e : 13 * rr + 11 - 1 = 6 + 13 * rr + 4 := by
    have e1 : 13 * rr + 11 - 1 = 13 * rr + 10 := rfl
    rw [e1, form10, Nat.add_comm (13 * rr) 10]
  rw [e]

/-- A delivered `p_sessC` send precedes its receipt in rank. -/
theorem chainRankC_deliver {M : CodeModel} {hwC hwB : S.SHw} {t i j v : Nat}
    (hd : chainDlvC (chainB t) i = some j)
    (hs : S.SendsOn (M.simage p_sessC) (cPref hwC (chainC t)) i 0 v) :
    chainRank 0 i < chainRank 1 j := by
  rcases sendsOn_cPref hs with ⟨rfl, -, rfl⟩ | ⟨rr, rfl, -, rfl⟩
  · by_cases hb : 5 ≤ chainB t
    · simp only [chainDlvC, hb, ↓reduceIte] at hd
      injection hd with hj
      subst hj
      exact chainRankC5_lt
    · simp only [chainDlvC, hb, ↓reduceIte] at hd
      cases hd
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
    by_cases hb : 6 + 13 * rr + 11 + 1 ≤ chainB t
    · simp only [chainDlvC, hi5, h17le, hmod, hb, and_true, true_and,
        ↓reduceIte] at hd
      injection hd with hj
      subst hj
      nth_rewrite 2 [show (6 + 13 * rr + 11) = 13 * (rr + 1) + 4 by
        rw [form17, form17B]]
      exact chainRankC11_lt
    · simp only [chainDlvC, hi5, h17le, hmod, hb, and_true, true_and,
        ↓reduceIte] at hd
      cases hd

/-- A delivered `p_sessB` send precedes its receipt in rank. -/
theorem chainRankB_deliver {M : CodeModel} {hwC hwB : S.SHw} {t i j v : Nat}
    (hd : chainDlvB (chainC t) i = some j)
    (hs : S.SendsOn (M.simage p_sessB) (bPref hwB (chainB t)) i 0 v) :
    chainRank 1 i < chainRank 0 j := by
  rcases sendsOn_bPref hs with ⟨rr, rfl, -, rfl⟩
  have hmod : (13 * rr + 11) % 13 = 11 := by
    rw [Nat.add_comm (13 * rr) 11, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
  have h11le : 11 ≤ 13 * rr + 11 := Nat.le_add_left 11 _
  by_cases hb : 13 * rr + 11 ≤ chainC t
  · simp only [chainDlvB, hmod, h11le, hb, and_true, true_and,
      ↓reduceIte] at hd
    injection hd with hj
    subst hj
    have e : 13 * rr + 11 - 1 = 6 + 13 * rr + 4 := by
      have e1 : 13 * rr + 11 - 1 = 13 * rr + 10 := rfl
      rw [e1, form10, Nat.add_comm (13 * rr) 10]
    rw [e]
    exact chainRankB11_lt
  · simp only [chainDlvB, hmod, h11le, hb, and_true, true_and,
      ↓reduceIte] at hd
    cases hd

/-- At every global time, the schedule traces are a system run on S. -/
theorem chainSysRun {M : CodeModel} {hwC hwB : S.SHw}
    (hbufC : hwC.bufLimit = some 0) (hbufB : hwB.bufLimit = some 0)
    (hfC : M.srules.forms p_sessC = [p_sessC])
    (htC : M.srules.template p_sessC = sessCTemplate)
    (hfB : M.srules.forms p_sessB = [p_sessB])
    (htB : M.srules.template p_sessB = Session.sessTemplate) (t : Nat) :
    S.SysRun (fun k => M.simage (sessCPair.getD k "")) (fun _ => S.genericOs)
      (fun k => if k = 0 then hwC else hwB) 2 [Session.sessSLink]
      (chainTrs hwC hwB t) (chainDlv t) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    interval_cases k
    · exact ⟨⟨cStateAt hwC (chainC t), cPref_run hbufC hfC htC _⟩,
        cPref_outsideKeeps _⟩
    · exact ⟨⟨bStateAt hwB (chainB t), bPref_run hbufB hfB htB _⟩,
        bPref_outsideKeeps _⟩
  · intro k hk
    have hk0 : ¬ k = 0 := by
      intro h
      subst h
      exact (by omega : ¬ (2 : Nat) ≤ 0) hk
    have hk1 : ¬ k = 1 := by
      intro h
      subst h
      exact (by omega : ¬ (2 : Nat) ≤ 1) hk
    refine ⟨by simp only [chainTrs, hk0, hk1, ↓reduceIte], ?_⟩
    intro i
    simp only [chainDlv, hk0, hk1, ↓reduceIte]
  · intro l hl e he
    rw [List.mem_singleton] at hl
    subst hl
    simp only [Session.sessSLink, S.SLink.ends, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · refine ⟨?_, ?_, ?_⟩
      · intro i j v hd hs
        exact chainDlvC_recvs
          (by simpa only [chainDlv, ↓reduceIte] using hd)
          (by simpa only [chainTrs, ↓reduceIte] using hs)
      · intro i i' j' v v' hii' hs hs' hd
        exact chainDlvC_inorder hii'
          (by simpa only [chainTrs, ↓reduceIte] using hs)
          (by simpa only [chainTrs, ↓reduceIte] using hs')
          (by simpa only [chainDlv, ↓reduceIte] using hd)
      · intro j v hrec
        obtain ⟨i, hd', hs'⟩ := chainDlvC_receipts
          (show S.RecvsOn (M.simage p_sessB) (bPref hwB (chainB t)) j 0 v from
            by simpa only [chainTrs, show ¬ ((1 : Nat) = 0) by omega,
              ↓reduceIte] using hrec)
        exact ⟨i, by simpa only [chainDlv, ↓reduceIte] using hd',
          by simpa only [chainTrs, ↓reduceIte] using hs'⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro i j v hd hs
        exact chainDlvB_recvs
          (by simpa only [chainDlv, show ¬ ((1 : Nat) = 0) by omega,
            ↓reduceIte] using hd)
          (by simpa only [chainTrs, show ¬ ((1 : Nat) = 0) by omega,
            ↓reduceIte] using hs)
      · intro i i' j' v v' hii' hs hs' hd
        exact chainDlvB_inorder hii'
          (by simpa only [chainTrs, show ¬ ((1 : Nat) = 0) by omega,
            ↓reduceIte] using hs)
          (by simpa only [chainTrs, show ¬ ((1 : Nat) = 0) by omega,
            ↓reduceIte] using hs')
          (by simpa only [chainDlv, show ¬ ((1 : Nat) = 0) by omega,
            ↓reduceIte] using hd)
      · intro j v hrec
        obtain ⟨i, hd', hs'⟩ := chainDlvB_receipts
          (show S.RecvsOn (M.simage p_sessC) (cPref hwC (chainC t)) j 0 v from
            by simpa only [chainTrs, ↓reduceIte] using hrec)
        exact ⟨i, by simpa only [chainDlv, show ¬ ((1 : Nat) = 0) by omega,
            ↓reduceIte] using hd',
          by simpa only [chainTrs, show ¬ ((1 : Nat) = 0) by omega,
            ↓reduceIte] using hs'⟩
  · refine ⟨chainRank, ?_, ?_⟩
    · intro k i j hk hij _
      interval_cases k
      · exact chainRankC_mono hij
      · exact chainRankB_mono hij
    · intro l hl e he i j v hd hs
      rw [List.mem_singleton] at hl
      subst hl
      simp only [Session.sessSLink, S.SLink.ends, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact chainRankC_deliver
          (by simpa only [chainDlv, ↓reduceIte] using hd)
          (by simpa only [chainTrs, ↓reduceIte] using hs)
      · exact chainRankB_deliver
          (by simpa only [chainDlv, show ¬ ((1 : Nat) = 0) by omega,
            ↓reduceIte] using hd)
          (by simpa only [chainTrs, show ¬ ((1 : Nat) = 0) by omega,
            ↓reduceIte] using hs)

/-- The schedule is an infinite chain of system runs on S. -/
theorem chainSysChainS {M : CodeModel} {hwC hwB : S.SHw}
    (hbufC : hwC.bufLimit = some 0) (hbufB : hwB.bufLimit = some 0)
    (hfC : M.srules.forms p_sessC = [p_sessC])
    (htC : M.srules.template p_sessC = sessCTemplate)
    (hfB : M.srules.forms p_sessB = [p_sessB])
    (htB : M.srules.template p_sessB = Session.sessTemplate) :
    S.SysChainS (fun k => M.simage (sessCPair.getD k "")) (fun _ => S.genericOs)
      (fun k => if k = 0 then hwC else hwB) 2 [Session.sessSLink]
      (chainTrs hwC hwB) (chainDlv) := by
  intro t
  refine ⟨chainSysRun hbufC hbufB hfC htC hfB htB t,
    fun k i j hd => chainDlv_mono_step hd, ?_⟩
  by_cases hC : chainStepC t = true
  · obtain ⟨hCrec, hBrec⟩ := chainTrs_succ_C hC
    refine ⟨0, cStepAt hwC (chainC t), by omega, hCrec, ?_⟩
    intro k' hk'
    by_cases hk1 : k' = 1
    · subst hk1
      exact hBrec
    · simp only [chainTrs, hk', hk1, ↓reduceIte]
  · have hCf : chainStepC t = false := by
      cases h2 : chainStepC t with
      | false => rfl
      | true => exact absurd h2 hC
    obtain ⟨hBrec, hCrec⟩ := chainTrs_succ_B hCf
    refine ⟨1, bStepAt hwB (chainB t), by omega, hBrec, ?_⟩
    intro k' hk'
    by_cases hk0 : k' = 0
    · subst hk0
      exact hCrec
    · simp only [chainTrs, hk0, hk', ↓reduceIte]

end Gabbro.Core.Goal.M1.Session2
