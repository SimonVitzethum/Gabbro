module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn.PmSteps
public import Core.Trusted.Proofs.K3.HardwareChoice

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref

/-!
  The opening run of `p_preempt` (assignment K3-W6): `const 2; send; spawn 2; preempt 2;
  const 0; send` fires from the initial state. The `const 0` after the preempt overwrites
  the register the preempt execution labels with the phantom label `1 <<< 64`
  (`Exec.preempt` writes it from the number of handles held by the preempted context),
  so the following send carries label `0` and no down-flow arises on this run. The same
  chain witnesses the `preempt` occurrence for NV:485.
-/

/-- Some hardware satisfies the rows of `p_preempt` under an elaboration pinning: the `p0`
    witness transported along the shared rows `[7, 3, 18]` and generic host contract. -/
theorem pm_rowsHold_witness {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∃ h, M.rowsHold p_preempt h ∧ h.faults = false ∧ h.cpuFaults = false := by
  obtain ⟨h, hh⟩ := p0_rowsHold_witness
  have hos : osOfText p_preempt = 0 := pPreempt_text.2.2.1
  have hos0 : osOfText p0 = 0 := p0_selections.2.1
  have hrows : M.rowsHold p_preempt h := by
    refine ⟨?_, hh.2.1, ?_⟩
    · intro i hi
      rw [pPreempt_rowsOf hE] at hi
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact hh.1 7 (by rw [p0_rowsOf]; exact List.mem_cons_self)
      · exact hh.1 3 (by rw [p0_rowsOf]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      · exact hh.1 18 (by rw [p0_rowsOf]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · rw [hh.2.2, hos, hos0]
  exact ⟨h, hrows, p0_rowsHold_faultfree hh⟩

/-- The step relation of `p_preempt` under an elaboration pinning is the trusted `CStep`. -/
theorem pm_step_of {M : CodeModel} (hE : M.elaborate = elaborateText) (h : Hw) :
    M.step p_preempt h = CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h := by
  show CStep (M.code p_preempt) (M.decl p_preempt) h = _
  rw [pPreempt_code_of hE]
  rfl

/-- The start state of `p_preempt` under an elaboration pinning. -/
theorem pm_init_of {M : CodeModel} (hE : M.elaborate = elaborateText) :
    M.init p_preempt = codeInit (elaborateText p_preempt)
      (domainsOfText p_preempt) none := by
  have hdurable : durableOfText p_preempt = none := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hd⟩ :=
      pPreempt_declAt
    exact hd
  show codeInit (M.code p_preempt) (domainsOfText p_preempt) (durableOfText p_preempt) = _
  rw [pPreempt_code_of hE, hdurable]

/-- The opening run of `p_preempt` up to and including the send after the preempt, with the
    six acting events and the successor states. -/
theorem pm_opening_run {h : Hw} :
    ∃ d1 c1 w1 d2 c2 w2 d3 c3 w3 d4 c4 w4 d5 c5 w5 d6 c6 w6
      v1 v2 v3 v4 v5 v6 shp,
      CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h
          (codeInit (elaborateText p_preempt) (domainsOfText p_preempt) none)
          (some (.act 0 none false d1 c1 w1 false)) v1 ∧
      CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h v1
          (some (.act 0 (some (.send 0 ⟨2, 0, 2⟩ 0 false none)) true d2 c2 w2 false)) v2 ∧
      CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h v2
          (some (.act 0 (some (.spawn 0 2 0)) true d3 c3 w3 false)) v3 ∧
      CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h v3
          (some (.act 0 (some (.preempt 0 2 shp)) true d4 c4 w4 false)) v4 ∧
      CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h v4
          (some (.act 0 none false d5 c5 w5 false)) v5 ∧
      CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h v5
          (some (.act 0 (some (.send 0 ⟨0, 0, 0⟩ 0 false none)) true d6 c6 w6 false)) v6 := by
  set u0 := codeInit (elaborateText p_preempt) (domainsOfText p_preempt) none with hu0
  have hpc0 : (u0.ctl 0).pc = 4 := by
    show (Ctl.init (elaborateText p_preempt) 0).pc = 4
    simp only [Ctl.init, pPreempt_entry_all, show ¬ ((0 : Nat) = 2) by omega, ↓reduceIte]
  have hctl0 : (u0.ctl 0).ctl = [] := rfl
  have hctlLab0 : ((u0.ctl 0).atJoin (elaborateText p_preempt)).ctlLab = 0 := by
    have haj := ctl_atJoin_fields hctl0 (elaborateText p_preempt)
    simp only [Ctl.ctlLab, haj.2.2.2.2.2.2, List.foldl_nil]
  have hst0 : u0.ref.started 0 = true := rfl
  have hend0 : u0.ref.ended 0 = false := rfl
  have hfin0 : ¬ CodeFinal (Decl.ofText p_preempt) u0 :=
    pm_not_codeFinal hst0 hend0 (pPreempt_declAt.1 0)
  have hlocks0 : ∀ lk, u0.ref.locks lk = none := fun _ => rfl
  have htickets0 : ∀ c lk, u0.ref.ticket c lk = none := fun _ _ => rfl
  have hheld0 : ∀ c, u0.ref.held c = [] := fun _ => rfl
  have hdom0 : u0.ref.dom = domainsOfText p_preempt := rfl
  obtain ⟨d1, c1, w1, v1, hs1, hpc1, hreg1, hlab1, hrel1, hctl1, hend1eq, hst1eq, hlocks1eq,
    htickets1eq, hheld1eq, hdom1eq⟩ :=
    pm_const_step (u := u0) hpc0 hctlLab0 hst0 hend0 hfin0 hctl0
  have hst01 : v1.ref.started 0 = true := by rw [hst1eq]; exact hst0
  have hend01 : v1.ref.ended 0 = false := by rw [hend1eq]; exact hend0
  have hfin1 : ¬ CodeFinal (Decl.ofText p_preempt) v1 :=
    pm_not_codeFinal hst01 hend01 (pPreempt_declAt.1 0)
  obtain ⟨d2, c2, w2, v2, hs2, hpc2, hlab2, hend2eq, hst2eq, hlocks2eq, htickets2eq, hheld2eq,
    hdom2eq, hreg2, hctl2⟩ :=
    pm_send_step (u := v1) hpc1 hreg1 hlab1 hrel1 hctl1 hst01 hend01 hfin1
  have hst02 : v2.ref.started 0 = true := by rw [hst2eq]; exact hst01
  have hend02 : v2.ref.ended 0 = false := by rw [hend2eq]; exact hend01
  have hfin2 : ¬ CodeFinal (Decl.ofText p_preempt) v2 :=
    pm_not_codeFinal hst02 hend02 (pPreempt_declAt.1 0)
  have hlocks2 : ∀ lk, v2.ref.locks lk = none := by
    intro lk
    rw [hlocks2eq, hlocks1eq]
    exact hlocks0 lk
  have htickets2 : ∀ c lk, v2.ref.ticket c lk = none := by
    intro c lk
    rw [htickets2eq, htickets1eq]
    exact htickets0 c lk
  have hdom2 : v2.ref.dom 2 = 0 := by
    rw [hdom2eq, hdom1eq, hdom0]
    exact pPreempt_declAt.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 2
  obtain ⟨d3, c3, w3, v3, hs3, hpc3, hreg3, hlab3, hctl3, hst3, hst0eq3, hend3eq, hlocks3,
    htickets3, hheld3, hdom3eq⟩ :=
    pm_spawn_step (u := v2) hpc2 hreg2 hlab2 hctl2 hst02 hend02
      hfin2 hlocks2 htickets2 hdom2
  have hend23 : v3.ref.ended 2 = false :=
    (congrFun (hend3eq.trans (hend2eq.trans hend1eq)) 2).trans rfl
  have hst03 : v3.ref.started 0 = true := by
    rw [hst0eq3, hst2eq, hst1eq]
    exact hst0
  have hend03 : v3.ref.ended 0 = false := by
    have e0 : v3.ref.ended 0 = v2.ref.ended 0 := congrFun hend3eq 0
    rw [e0, hend2eq, hend1eq]
    exact hend0
  have hfin3 : ¬ CodeFinal (Decl.ofText p_preempt) v3 :=
    pm_not_codeFinal hst03 hend03 (pPreempt_declAt.1 0)
  have hheld23 : v3.ref.held 2 = [] :=
    (hheld3 2).trans ((congrFun hheld2eq 2).trans ((congrFun hheld1eq 2).trans rfl))
  obtain ⟨d4, c4, w4, v4, shp4, hs4, hpc4, hreg4, hlab4, hrel4, hctl4, -, -, -, hst04, hend04⟩ :=
    pm_preempt_step (u := v3) hpc3 hreg3 hctl3 hst03 hend03 hfin3 hst3 hend23 hlocks3
      (fun lk => htickets3 2 lk) hheld23
  have hfin4 : ¬ CodeFinal (Decl.ofText p_preempt) v4 :=
    pm_not_codeFinal hst04 hend04 (pPreempt_declAt.1 0)
  have hctlLab4 : ((v4.ctl 0).atJoin (elaborateText p_preempt)).ctlLab = 0 := by
    have haj4 := ctl_atJoin_fields hctl4 (elaborateText p_preempt)
    simp only [Ctl.ctlLab, haj4.2.2.2.2.2.2, List.foldl_nil]
  obtain ⟨d5, c5, w5, v5, hs5, hpc5, hreg5, hlab5, hrel5, hctl5, hend5eq, hst5eq, -, -, -, -⟩ :=
    pm_const0_step (u := v4) hpc4 hctlLab4 hst04 hend04 hfin4 hctl4
  have hst05 : v5.ref.started 0 = true := by
    rw [hst5eq]
    exact hst04
  have hend05 : v5.ref.ended 0 = false := by
    rw [hend5eq]
    exact hend04
  have hfin5 : ¬ CodeFinal (Decl.ofText p_preempt) v5 :=
    pm_not_codeFinal hst05 hend05 (pPreempt_declAt.1 0)
  obtain ⟨d6, c6, w6, v6, hs6, -⟩ :=
    pm_send0_step (u := v5) hpc5 hreg5 hlab5 hrel5 hctl5 hst05 hend05 hfin5
  exact ⟨d1, c1, w1, d2, c2, w2, d3, c3, w3, d4, c4, w4, d5, c5, w5, d6, c6, w6,
    v1, v2, v3, v4, v5, v6, shp4, hs1, hs2, hs3, hs4, hs5, hs6⟩

/-- The preempt occurs at `p_preempt`: the opening run reaches the preempt step. -/
theorem k3m1_nv485_preempt_preempt {M : CodeModel} (hE : M.elaborate = elaborateText) :
    ∃ h, M.rowsHold p_preempt h ∧ ∃ s t d cell w shp,
      Reaches (M.step p_preempt h) (M.init p_preempt) s ∧
      M.step p_preempt h s (some (.act 0 (some (.preempt 0 2 shp)) true d cell w false)) t := by
  obtain ⟨h, hrows, hf, hc⟩ := pm_rowsHold_witness hE
  refine ⟨h, hrows, ?_⟩
  rw [pm_init_of hE, pm_step_of hE]
  obtain ⟨d1, c1, w1, d2, c2, w2, d3, c3, w3, d4, c4, w4, -, -, -, -, -, -, v1, v2, v3, v4, -, -,
    shp4, hs1, hs2, hs3, hs4, -, -⟩ := pm_opening_run (h := h)
  exact ⟨v3, v4, d4, c4, w4, shp4,
    Reaches.cons _ hs1 (Reaches.cons _ hs2 (Reaches.cons _ hs3 (Reaches.refl v3))), hs4⟩

end Gabbro.Core.Goal.M1
