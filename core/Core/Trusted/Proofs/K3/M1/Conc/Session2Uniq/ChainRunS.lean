module

public import Core.Trusted.Proofs.K3.M1.Conc.Session2Uniq.ChainRankS
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session2

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  The system runs of the block schedule on S (assignment K3-W5 r4, NV:161):
  at every global time the schedule traces are a system run over the one
  link with the schedule deliveries, and consecutive times differ by one
  step of one program.
-/

/-- At a `p_sessC` step of the schedule, its trace grows and `p_sessB` stays. -/
theorem chainTrs_succ_C {hwC hwB : S.SHw} {t : Nat} (hC : chainStepC t = true) :
    chainTrs hwC hwB (t + 1) 0 = chainTrs hwC hwB t 0 ++ [cStepAt hwC (chainC t)] ∧
    chainTrs hwC hwB (t + 1) 1 = chainTrs hwC hwB t 1 := by
  have hC1 : chainC (t + 1) = chainC t + 1 := by
    rw [chainC_succ, if_pos hC]
  have hB1 : chainB (t + 1) = chainB t := by
    rw [chainB_succ, if_pos hC, Nat.add_zero]
  constructor
  · simp only [chainTrs, ↓reduceIte, hC1]
    exact cPref_succ _ _
  · simp only [chainTrs, ↓reduceIte, hB1]

/-- At a `p_sessB` step of the schedule, its trace grows and `p_sessC` stays. -/
theorem chainTrs_succ_B {hwC hwB : S.SHw} {t : Nat} (hC : chainStepC t = false) :
    chainTrs hwC hwB (t + 1) 1 = chainTrs hwC hwB t 1 ++ [bStepAt hwB (chainB t)] ∧
    chainTrs hwC hwB (t + 1) 0 = chainTrs hwC hwB t 0 := by
  have hf : ¬ (chainStepC t = true) := by
    rw [hC]
    exact Bool.false_ne_true
  have hB1 : chainB (t + 1) = chainB t + 1 := by
    rw [chainB_succ, if_neg hf]
  have hC1 : chainC (t + 1) = chainC t := by
    rw [chainC_succ, if_neg hf, Nat.add_zero]
  constructor
  · simp only [chainTrs, ↓reduceIte, hB1]
    exact bPref_succ _ _
  · simp only [chainTrs, ↓reduceIte, hC1]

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
        simp only [chainDlv, ↓reduceIte] at hd
        simp only [chainTrs, ↓reduceIte] at hs ⊢
        rcases sendsOn_cPref hs with ⟨rfl, -, rfl⟩ | ⟨rr, rfl, -, rfl⟩
        · by_cases hb : 5 ≤ chainB t
          · simp only [chainDlvC, hb, ↓reduceIte] at hd
            injection hd with hj
            subst hj
            exact recvsOn_bPref4 hb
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
            have hlt : 13 * (rr + 1) + 4 < chainB t := by
              rw [form17B, ← form17]
              exact hb
            rw [form17, ← form17B]
            exact recvsOn_bPref4 hlt
          · simp only [chainDlvC, hi5, h17le, hmod, hb, and_true, true_and,
              ↓reduceIte] at hd
            cases hd
      · intro i i' j' v v' hii' hs hs' hd
        simp only [chainTrs, ↓reduceIte] at hs hs'
        simp only [chainDlv, ↓reduceIte] at hd ⊢
        rcases sendsOn_cPref hs with ⟨rfl, -, rfl⟩ | ⟨a, rfl, -, rfl⟩ <;>
          rcases sendsOn_cPref hs' with ⟨rfl, -, rfl⟩ | ⟨b, rfl, -, rfl⟩
        · exact (Nat.lt_irrefl 5 hii').elim
        · have h17le : 17 ≤ 6 + 13 * b + 11 := by
            rw [form17]
            exact Nat.le_add_right _ _
          have hi5 : ¬ (6 + 13 * b + 11 = 5) := by
            intro h5
            rw [h5] at h17le
            exact (by omega : ¬ (17 : Nat) ≤ 5) h17le
          have hmod : (6 + 13 * b + 11 - 17) % 13 = 0 := by
            have e : 6 + 13 * b + 11 - 17 = 13 * b := by
              rw [form17, Nat.add_sub_cancel_left]
            rw [e, Nat.mul_mod_right]
          by_cases hb : 6 + 13 * b + 11 + 1 ≤ chainB t
          · simp only [chainDlvC, hi5, h17le, hmod, hb, and_true, true_and,
              ↓reduceIte] at hd
            injection hd with hj
            subst hj
            have hb5 : 5 ≤ chainB t :=
              le_trans (le_trans (by omega) h17le) (Nat.le_succ _)
            refine ⟨4, by simp only [chainDlvC, hb5, ↓reduceIte], ?_⟩
            exact Nat.lt_of_lt_of_le (by omega) h17le
          · simp only [chainDlvC, hi5, h17le, hmod, hb, and_true, true_and,
              ↓reduceIte] at hd
            cases hd
        · have h17le : 17 ≤ 6 + 13 * a + 11 := by
            rw [form17]
            exact Nat.le_add_right _ _
          exact absurd (le_trans h17le (Nat.le_of_lt hii')) (by omega)
        · have h17le : 17 ≤ 6 + 13 * a + 11 := by
            rw [form17]
            exact Nat.le_add_right _ _
          have hi5 : ¬ (6 + 13 * a + 11 = 5) := by
            intro h5
            rw [h5] at h17le
            exact (by omega : ¬ (17 : Nat) ≤ 5) h17le
          have hmod : (6 + 13 * a + 11 - 17) % 13 = 0 := by
            have e : 6 + 13 * a + 11 - 17 = 13 * a := by
              rw [form17, Nat.add_sub_cancel_left]
            rw [e, Nat.mul_mod_right]
          have h17le' : 17 ≤ 6 + 13 * b + 11 := by
            rw [form17]
            exact Nat.le_add_right _ _
          have hi5' : ¬ (6 + 13 * b + 11 = 5) := by
            intro h5
            rw [h5] at h17le'
            exact (by omega : ¬ (17 : Nat) ≤ 5) h17le'
          have hmod' : (6 + 13 * b + 11 - 17) % 13 = 0 := by
            have e : 6 + 13 * b + 11 - 17 = 13 * b := by
              rw [form17, Nat.add_sub_cancel_left]
            rw [e, Nat.mul_mod_right]
          by_cases hb : 6 + 13 * b + 11 + 1 ≤ chainB t
          · simp only [chainDlvC, hi5', h17le', hmod', hb, and_true, true_and,
              ↓reduceIte] at hd
            injection hd with hj
            subst hj
            have hb2 : 6 + 13 * a + 11 + 1 ≤ chainB t :=
              le_trans (Nat.succ_le_of_lt hii')
                (le_trans (Nat.le_succ _) hb)
            refine ⟨6 + 13 * a + 11,
              by simp only [chainDlvC, hi5, h17le, hmod, hb2, and_true, true_and,
                ↓reduceIte], hii'⟩
          · simp only [chainDlvC, hi5', h17le', hmod', hb, and_true, true_and,
              ↓reduceIte] at hd
            cases hd
      · intro j v hrec
        obtain ⟨k, l, s, nn, args, r', ps, hi, hv, hin2, -⟩ := hrec
        have hjlt : j < chainB t := by
          by_contra hc
          have hnone : (bPref hwB (chainB t))[j]? = none :=
            List.getElem?_eq_none_iff.mpr (by
              rw [bPref_length]
              exact Nat.not_lt.mp hc)
          simp only [chainTrs, ↓reduceIte] at hi
          rw [hnone] at hi
          cases hi
        simp only [chainTrs, ↓reduceIte] at hrec
        rcases recvsOn_bPref hrec with ⟨rr, rfl, -, rfl⟩
        cases rr with
        | zero =>
          have hb : 5 ≤ chainB t := hjlt
          have hcc : 5 < chainC t := chainB_to_chainC (s := 0) hb
          refine ⟨5, ?_, sendsOn_cPref5 hcc⟩
          simp only [chainDlv, chainDlvC, hb, ↓reduceIte]
        | succ rr =>
          have h17le : 17 ≤ 6 + 13 * rr + 11 := by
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
          have hb : 6 + 13 * rr + 11 + 1 ≤ chainB t := by
            have e : 6 + 13 * rr + 11 + 1 = 13 * (rr + 1) + 4 + 1 := by
              rw [form17, form17B]
            rw [e]
            exact hjlt
          have hlt : 6 + 13 * rr + 11 < chainC t := by
            have hb2 : 13 * (rr + 1) + 5 ≤ chainB t := hjlt
            have hcc := chainB_to_chainC hb2
            have step1 : 6 + 13 * rr + 11 < 13 * (rr + 1) + 6 := by
              rw [form17, Nat.mul_add, Nat.mul_one]
              have e1 : (13 * rr + 13) + 6 = 13 * rr + 19 := by
                rw [Nat.add_assoc, Nat.add_comm (13 * rr) (13 + 6),
                  Nat.add_comm (13 + 6) (13 * rr)]
              rw [e1, Nat.add_comm (13 * rr) 19]
              exact Nat.add_lt_add_right (by omega) _
            exact Nat.lt_of_lt_of_le step1 hcc
          refine ⟨6 + 13 * rr + 11, ?_, sendsOn_cPref11 hlt⟩
          simp only [chainDlv, chainDlvC, hi5, h17le, hmod, hb, and_true, true_and,
            ↓reduceIte]
          rw [form17, form17B]
    · refine ⟨?_, ?_, ?_⟩
      · intro i j v hd hs
        simp only [chainDlv, ↓reduceIte] at hd
        simp only [chainTrs, ↓reduceIte] at hs ⊢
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
      · intro i i' j' v v' hii' hs hs' hd
        simp only [chainTrs, ↓reduceIte] at hs hs'
        simp only [chainDlv, ↓reduceIte] at hd ⊢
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
          exact Nat.add_lt_add_right
            ((Nat.mul_lt_mul_left (show (0 : Nat) < 13 by decide)).mpr
              (by
                by_contra hcon
                have hbale : b ≤ a := Nat.not_le.mp hcon
                have hle1 : 13 * b + 11 ≤ 13 * a + 11 :=
                  Nat.add_le_add_left (Nat.mul_le_mul_left 13 hbale) _
                exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hle1 hii'))) _
        · simp only [chainDlvB, hmod', h11le', hb, and_true, true_and,
            ↓reduceIte] at hd
          cases hd
      · intro j v hrec
        obtain ⟨k, l, s, nn, args, r', ps, hi, hv, hin2, -⟩ := hrec
        have hjlt : j < chainC t := by
          by_contra hc
          have hnone : (cPref hwC (chainC t))[j]? = none :=
            List.getElem?_eq_none_iff.mpr (by
              rw [cPref_length]
              exact Nat.not_lt.mp hc)
          simp only [chainTrs, ↓reduceIte] at hi
          rw [hnone] at hi
          cases hi
        simp only [chainTrs, ↓reduceIte] at hrec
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
        simp only [chainDlv, chainDlvB, hmod, h11le, hb, and_true, true_and,
          ↓reduceIte]
        have e : 13 * rr + 11 - 1 = 6 + 13 * rr + 4 := by
          have e1 : 13 * rr + 11 - 1 = 13 * rr + 10 := rfl
          rw [e1, form10, Nat.add_comm (13 * rr) 10]
        rw [e]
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
      simp only [chainDlv, ↓reduceIte] at hd
      simp only [chainTrs, ↓reduceIte] at hs
      rcases he with rfl | rfl
      · rcases sendsOn_cPref hs with ⟨rfl, -, rfl⟩ | ⟨rr, rfl, -, rfl⟩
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
            rw [form17, ← form17B]
            exact chainRankC11_lt
          · simp only [chainDlvC, hi5, h17le, hmod, hb, and_true, true_and,
              ↓reduceIte] at hd
            cases hd
      · rcases sendsOn_bPref hs with ⟨rr, rfl, -, rfl⟩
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
