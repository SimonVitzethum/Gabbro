module

public import Core.Trusted.Proofs.K3.M1.Conc.Session2Uniq.ChainRunSB
public import Core.Trusted.Proofs.K3.M1.Conc.Session2Uniq.UniqC
public import Core.Trusted.Proofs.K3.M1.Conc.Session2Uniq.UniqB
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Gabbro.Core.Goal.M1.Session2

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Fairness of the block schedule on S (assignment K3-W5 r4, NV:161): a
  repeatedly enabled thread is thread `0`, which the schedule steps again
  and again; no store is buffered and no flush is outstanding, so the drain
  and flush clauses are vacuous.
-/

/-- An enabled extension of a schedule trace at time `t` is by thread `0`. -/
theorem chain_enabled_thread_zero {M : CodeModel} {hwC hwB : S.SHw} {k th t : Nat}
    (hk : k < 2) (hfC : M.srules.forms p_sessC = [p_sessC])
    (htC : M.srules.template p_sessC = sessCTemplate)
    (hfB : M.srules.forms p_sessB = [p_sessB])
    (htB : M.srules.template p_sessB = Session.sessTemplate)
    (hex : S.EnabledSysS (fun k => M.simage (sessCPair.getD k ""))
      (fun _ => S.genericOs) (fun k => if k = 0 then hwC else hwB) 2
      [Session.sessSLink] (chainTrs hwC hwB t) (chainDlv t) k th) :
    th = 0 := by
  obtain ⟨trs', dlv', p, hsys, -, hgrow, -, hthread⟩ := hex
  obtain ⟨⟨send, hrun⟩, -⟩ := hsys.1 k hk
  rw [hgrow] at hrun
  obtain ⟨smid, hpre, hsingle⟩ := srun_append_inv hrun
  interval_cases k
  · have hsmid : smid = cStateAt hwC (chainC t) :=
      cPref_end_unique hfC htC _ smid hpre
    subst hsmid
    cases hsingle with
    | cons hstep hrun2 =>
      cases hrun2
      obtain ⟨tt, htt⟩ := sstep_thread_some hstep hthread
      by_contra hne
      rw [cStateAt_threads_ne hne] at htt
      cases htt
  · have hsmid : smid = bStateAt hwB (chainB t) :=
      bPref_end_unique hfB htB _ smid hpre
    subst hsmid
    cases hsingle with
    | cons hstep hrun2 =>
      cases hrun2
      obtain ⟨tt, htt⟩ := sstep_thread_some hstep hthread
      by_contra hne
      rw [bStateAt_threads_ne hne] at htt
      cases htt

/-- The block schedule is strongly fair on S. -/
theorem chainFairSysS {M : CodeModel} {hwC hwB : S.SHw}
    (hbufC : hwC.bufLimit = some 0) (hbufB : hwB.bufLimit = some 0)
    (hfC : M.srules.forms p_sessC = [p_sessC])
    (htC : M.srules.template p_sessC = sessCTemplate)
    (hfB : M.srules.forms p_sessB = [p_sessB])
    (htB : M.srules.template p_sessB = Session.sessTemplate) :
    S.FairSysS (fun k => M.simage (sessCPair.getD k "")) (fun _ => S.genericOs)
      (fun k => if k = 0 then hwC else hwB) 2 [Session.sessSLink]
      (chainTrs hwC hwB) (chainDlv) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k th hk henabled t
    have hth0 : th = 0 := by
      obtain ⟨u, -, hex⟩ := henabled t
      exact chain_enabled_thread_zero hk hfC htC hfB htB hex
    interval_cases k
    · have hlt : t < 19 + 26 * (t / 26 + 1) := by
        have hmod26 : t % 26 < 26 := Nat.mod_lt _ (by omega)
        calc t = 26 * (t / 26) + t % 26 := (Nat.div_add_mod t 26).symm
          _ < 26 * (t / 26) + 26 :=
              Nat.add_lt_add_right hmod26 _
          _ = 26 * (t / 26 + 1) := by
                rw [Nat.mul_add, Nat.mul_one]
          _ ≤ 19 + 26 * (t / 26 + 1) := Nat.le_add_left _ _
      have hC : chainStepC (19 + 26 * (t / 26 + 1)) = true := by
        have e : (19 + 26 * (t / 26 + 1)) - 6 = 26 * (t / 26 + 1) + 13 := by
          rw [show (19 : Nat) = 6 + 13 from rfl, Nat.add_assoc,
            Nat.add_sub_cancel_left, Nat.add_comm 13 (26 * (t / 26 + 1))]
        simp only [chainStepC, decide_eq_true_eq]
        exact Or.inr (by rw [e, mod26_add (by omega)])
      have hcu : chainC (19 + 26 * (t / 26 + 1)) = 6 + 13 * (t / 26 + 1) + 0 := by
        have e : (19 + 26 * (t / 26 + 1)) - 6 = 26 * (t / 26 + 1) + 13 := by
          rw [show (19 : Nat) = 6 + 13 from rfl, Nat.add_assoc,
            Nat.add_sub_cancel_left, Nat.add_comm 13 (26 * (t / 26 + 1))]
        rw [chainC_eq (le_trans (by omega) (Nat.le_add_right 19 _)), e,
          div26_add (by omega), mod26_add (by omega)]
      have hev : cEvAt hwC (chainC (19 + 26 * (t / 26 + 1))) =
          .exec 0 ((cSegThreadAt hwC (cRoundThread hwC (t / 26 + 1)) 0).rip) := by
        rw [hcu]
        simp only [cEvAt, not_lt6_add, ↓reduceIte,
          div13_sub6 (show (0 : Nat) < 13 by omega),
          mod13_sub6 (show (0 : Nat) < 13 by omega), cSegEvAt]
      refine ⟨19 + 26 * (t / 26 + 1), cStepAt hwC (chainC (19 + 26 * (t / 26 + 1))),
        Nat.le_of_lt hlt, (chainTrs_succ_C hC).1, ?_⟩
      rw [hth0]
      simp only [cStepAt, hev, S.SEv.thread]
    · have hlt : t < 6 + 26 * (t / 26 + 1) := by
        have hmod26 : t % 26 < 26 := Nat.mod_lt _ (by omega)
        calc t = 26 * (t / 26) + t % 26 := (Nat.div_add_mod t 26).symm
          _ < 26 * (t / 26) + 26 :=
              Nat.add_lt_add_right hmod26 _
          _ = 26 * (t / 26 + 1) := by
                rw [Nat.mul_add, Nat.mul_one]
          _ ≤ 6 + 26 * (t / 26 + 1) := Nat.le_add_left _ _
      have hCf : chainStepC (6 + 26 * (t / 26 + 1)) = false := by
        have e : (6 + 26 * (t / 26 + 1)) - 6 = 26 * (t / 26 + 1) := by
          rw [Nat.add_sub_cancel_left]
        simp only [chainStepC, decide_eq_false_iff_not]
        intro h
        cases h with
        | inl hlt6 =>
          exact Nat.lt_irrefl 6
            (Nat.lt_of_le_of_lt (Nat.le_add_right 6 _) hlt6)
        | inr h13 =>
          rw [e, Nat.mul_mod_right] at h13
          exact (by omega : ¬ (13 : Nat) ≤ 0) h13
      have hcu : chainB (6 + 26 * (t / 26 + 1)) = 13 * (t / 26 + 1) + 0 := by
        have e : (6 + 26 * (t / 26 + 1)) - 6 = 26 * (t / 26 + 1) + 0 :=
          (Nat.add_sub_cancel_left 6 _).trans (Nat.add_zero _).symm
        have hm0 : (26 * (t / 26 + 1) + 0) % 26 = 0 := Nat.mul_mod_right 26 _
        rw [chainB_eq (Nat.le_add_right 6 _), e, div26_add (by omega), hm0,
          Nat.min_eq_right (by omega : (0 : Nat) ≤ 13)]
      have hev : bEvAt hwB (chainB (6 + 26 * (t / 26 + 1))) =
          .exec 0 ((bSegThreadAt hwB (bRoundThread hwB (t / 26 + 1)) 0).rip) := by
        rw [hcu]
        simp only [bEvAt, div13_add (show (0 : Nat) < 13 by omega),
          mod13_add (show (0 : Nat) < 13 by omega), bSegEvAt]
      refine ⟨6 + 26 * (t / 26 + 1), bStepAt hwB (chainB (6 + 26 * (t / 26 + 1))),
        Nat.le_of_lt hlt, (chainTrs_succ_B hCf).1, ?_⟩
      rw [hth0]
      simp only [bStepAt, hev, S.SEv.thread]
  · intro k t th hk hprem
    exfalso
    obtain ⟨⟨send, hrun⟩, -⟩ :=
      (chainSysRun hbufC hbufB hfC htC hfB htB t).1 k hk
    obtain ⟨u, hth, hbufne⟩ := hprem send hrun
    interval_cases k
    · have hs : send = cStateAt hwC (chainC t) :=
        cPref_end_unique hfC htC _ send hrun
      rw [hs] at hth
      by_cases h0 : th = 0
      · subst h0
        have hu : cThreadAt hwC (chainC t) = u :=
          Option.some.inj ((cStateAt_threads hwC _).symm.trans hth)
        subst hu
        exact hbufne (cThreadAt_buf hwC _)
      · rw [cStateAt_threads_ne h0] at hth
        cases hth
    · have hs : send = bStateAt hwB (chainB t) :=
        bPref_end_unique hfB htB _ send hrun
      rw [hs] at hth
      by_cases h0 : th = 0
      · subst h0
        have hu : bThreadAt hwB (chainB t) = u :=
          Option.some.inj ((bStateAt_threads hwB _).symm.trans hth)
        subst hu
        exact hbufne (bThreadAt_buf hwB _)
      · rw [bStateAt_threads_ne h0] at hth
        cases hth
  · intro k t th a hk hprem
    exfalso
    obtain ⟨⟨send, hrun⟩, -⟩ :=
      (chainSysRun hbufC hbufB hfC htC hfB htB t).1 k hk
    have hmem : (th, a) ∈ send.flushing := hprem send hrun
    interval_cases k
    · have hs : send = cStateAt hwC (chainC t) :=
        cPref_end_unique hfC htC _ send hrun
      rw [hs, cStateAt_flushing] at hmem
      simp only [List.mem_nil_iff] at hmem
      exact hmem
    · have hs : send = bStateAt hwB (chainB t) :=
        bPref_end_unique hfB htB _ send hrun
      rw [hs, bStateAt_flushing] at hmem
      simp only [List.mem_nil_iff] at hmem
      exact hmem

end Gabbro.Core.Goal.M1.Session2
