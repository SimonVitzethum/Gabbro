module

public import Core.Trusted.Proofs.K3.M1.Spawn2.ActPcB

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Replay of a run of `p_preempt` across hardware agreeing on crashes (assignment K3-W6):
  the acting steps, answers and crashes are kept under the new choice, transient runs,
  noise and write-backs are dropped, and the addresses of contexts `0` and `2`, the started
  and ended flags of context `2`, the ended flag of context `0` and the spawner of context
  `2` agree throughout.
-/
theorem replay_pm {h h' : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    (hf' : h'.faults = false) (hc' : h'.cpuFaults = false) (hcrashEq : h.crashes = h'.crashes) :
    ∀ {u : CSys} {es : List (Option CEv)} {v : CSys},
      ReachesBy (CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h) u es v → PmInv u →
      ∀ {u' : CSys}, PmInv u' → (u.ctl 0).pc = (u'.ctl 0).pc → (u.ctl 2).pc = (u'.ctl 2).pc →
        u.ref.started 2 = u'.ref.started 2 → u.ref.ended 2 = u'.ref.ended 2 →
        u.ref.ended 0 = u'.ref.ended 0 → u.ref.spawner 2 = u'.ref.spawner 2 →
        ∃ es' v', ReachesBy (CStep (elaborateText p_preempt) (Decl.ofText p_preempt) h')
          u' es' v' ∧ PmInv v' ∧ (v.ctl 0).pc = (v'.ctl 0).pc ∧ (v.ctl 2).pc = (v'.ctl 2).pc ∧
          v.ref.started 2 = v'.ref.started 2 ∧ v.ref.ended 2 = v'.ref.ended 2 ∧
          v.ref.ended 0 = v'.ref.ended 0 ∧ v.ref.spawner 2 = v'.ref.spawner 2 ∧
          PmCorrSteps (emitted CEv.emit es) (emitted CEv.emit es') := by
  intro u es v hr
  induction hr with
  | refl s =>
    intro _ u' hu' hpc0 hpc2 hstartedEq hended2Eq hended0Eq hspwEq
    exact ⟨[], u', ReachesBy.refl u', hu', hpc0, hpc2, hstartedEq, hended2Eq, hended0Eq,
      hspwEq, PmCorrSteps.nil⟩
  | cons e0 hstep hr ih =>
    rename_i s0 v0 u0 tr'
    intro hu u' hu' hpcEq hpc2Eq hstartedEq hended2Eq hended0Eq hspwEq
    obtain ⟨hinvv, hevform, -⟩ := cstep_pm_class hf hc hu hstep
    have hseg : emitted CEv.emit (e0 :: tr') =
        CEv.emit e0 ++ emitted CEv.emit tr' := by
      simp only [emitted, List.flatMap_cons]
    rcases hevform with h1 | hrest
    · -- control-only act of context 0: the two consts
      obtain ⟨d, cell, w, he, hpc⟩ := h1
      subst he
      have hpres0 := pm_act_none_preserved hstep
      rcases hpc with hpc1 | hpc1
      · have hpcval : (v0.ctl 0).pc = 2 := by
          have h2 := pm_act_const_pc hf hc hu hstep (Or.inl hpc1)
          rw [hpc1] at h2
          exact h2
        have hpc'0 : (u'.ctl 0).pc = 1 := by rw [← hpcEq]; exact hpc1
        obtain ⟨d', cell', w', v1', hstep1', hinv1', hpc1', hpc21', hspw1'⟩ :=
          const1_step_pm hf' hc' hu' hpc'0
        obtain ⟨es'', v', hr', hinv', hpcEq', hpc2Eq', hstartedEq', hended2Eq', hended0Eq',
          hspwEq', hcorr⟩ :=
          ih hinvv hinv1' (hpcval.trans hpc1'.symm)
            (by rw [hpres0.2.2.2, hpc21', hpc2Eq])
            (pm_started2_eq_of_pc_eq hinvv hinv1' (hpcval.trans hpc1'.symm))
            (pm_ended2_eq_of_pc_eq hinvv hinv1' (hpcval.trans hpc1'.symm))
            ((pm_ended0_of_pc_ne hinvv (by omega)).trans (pm_ended0_of_pc_ne hinv1' (by omega)).symm)
            (hpres0.2.2.1.trans (hspwEq.trans hspw1'.symm))
        refine ⟨some (.act 0 none false d' cell' w' false) :: es'', v',
          ReachesBy.cons _ hstep1' hr', hinv', hpcEq', hpc2Eq', hstartedEq', hended2Eq',
          hended0Eq', hspwEq', ?_⟩
        have hseg' : emitted CEv.emit
            (some (.act 0 none false d' cell' w' false) :: es'') =
            CEv.emit (some (.act 0 none false d' cell' w' false)) ++
              emitted CEv.emit es'' := by
          simp only [emitted, List.flatMap_cons]
        rw [hseg, hseg']
        apply PmCorrSteps.append _ hcorr
        simp only [CEv.emit, Option.toList_none, List.nil_append]
        exact PmCorrSteps.keep (Or.inr (Or.inl ⟨0, d, d', false, rfl, rfl⟩))
          (PmCorrSteps.keep (Or.inr (Or.inr ⟨0, cell, w, cell', w', rfl, rfl⟩))
            PmCorrSteps.nil)
      · have hpcval : (v0.ctl 0).pc = 6 := by
          have h2 := pm_act_const_pc hf hc hu hstep (Or.inr hpc1)
          rw [hpc1] at h2
          exact h2
        have hpc'0 : (u'.ctl 0).pc = 5 := by rw [← hpcEq]; exact hpc1
        obtain ⟨d', cell', w', v1', hstep1', hinv1', hpc1', hpc21', hspw1'⟩ :=
          const5_step_pm hf' hc' hu' hpc'0
        obtain ⟨es'', v', hr', hinv', hpcEq', hpc2Eq', hstartedEq', hended2Eq', hended0Eq',
          hspwEq', hcorr⟩ :=
          ih hinvv hinv1' (hpcval.trans hpc1'.symm)
            (by rw [hpres0.2.2.2, hpc21', hpc2Eq])
            (pm_started2_eq_of_pc_eq hinvv hinv1' (hpcval.trans hpc1'.symm))
            (pm_ended2_eq_of_pc_eq hinvv hinv1' (hpcval.trans hpc1'.symm))
            ((pm_ended0_of_pc_ne hinvv (by omega)).trans (pm_ended0_of_pc_ne hinv1' (by omega)).symm)
            (by rw [pm_spawner_of_pc_ge4 hinvv (show (v0.ctl 0).pc = 4 ∨ (v0.ctl 0).pc = 5 ∨ (v0.ctl 0).pc = 6 ∨ (v0.ctl 0).pc = 7 from Or.inr (Or.inr (Or.inl hpcval))),
              pm_spawner_of_pc_ge4 hinv1' (show (v1'.ctl 0).pc = 4 ∨ (v1'.ctl 0).pc = 5 ∨ (v1'.ctl 0).pc = 6 ∨ (v1'.ctl 0).pc = 7 from Or.inr (Or.inr (Or.inl hpc1')))])
        refine ⟨some (.act 0 none false d' cell' w' false) :: es'', v',
          ReachesBy.cons _ hstep1' hr', hinv', hpcEq', hpc2Eq', hstartedEq', hended2Eq',
          hended0Eq', hspwEq', ?_⟩
        have hseg' : emitted CEv.emit
            (some (.act 0 none false d' cell' w' false) :: es'') =
            CEv.emit (some (.act 0 none false d' cell' w' false)) ++
              emitted CEv.emit es'' := by
          simp only [emitted, List.flatMap_cons]
        rw [hseg, hseg']
        apply PmCorrSteps.append _ hcorr
        simp only [CEv.emit, Option.toList_none, List.nil_append]
        exact PmCorrSteps.keep (Or.inr (Or.inl ⟨0, d, d', false, rfl, rfl⟩))
          (PmCorrSteps.keep (Or.inr (Or.inr ⟨0, cell, w, cell', w', rfl, rfl⟩))
            PmCorrSteps.nil)
    · rcases hrest with h2 | hrest
      · -- send of context 0 at address 2
        obtain ⟨d, cell, w, he, hpc⟩ := h2
        subst he
        obtain ⟨hpcval, hpc2v, hspwv, hend0v⟩ := pm_act_send2_pc hf hc hu hstep
        have hpc'0 : (u'.ctl 0).pc = 2 := by rw [← hpcEq]; exact hpc
        have htmp2 := send2_step_pm (h := h') hf' hc' hu' hpc'0
        obtain ⟨d', cell', w', v1', hstep1', hinv1', hpc1', hpc21', hspw1'⟩ := htmp2
        obtain ⟨es'', v', hr', hinv', hpcEq', hpc2Eq', hstartedEq', hended2Eq', hended0Eq',
          hspwEq', hcorr⟩ :=
          ih hinvv hinv1' (hpcval.trans hpc1'.symm)
            (hpc2v.trans (hpc2Eq.trans hpc21'.symm))
            (pm_started2_eq_of_pc_eq hinvv hinv1' (hpcval.trans hpc1'.symm))
            (pm_ended2_eq_of_pc_eq hinvv hinv1' (hpcval.trans hpc1'.symm))
            ((pm_ended0_of_pc_ne hinvv (by rw [hpcval]; omega)).trans (pm_ended0_of_pc_ne hinv1' (by rw [hpc1']; omega)).symm)
            (by simp only [hspwv, hspwEq, hspw1'])
        refine ⟨some (.act 0 (some (.send 0 ⟨2, 0, 2⟩ 0 false none)) true d' cell' w' false) :: es'',
          v', ReachesBy.cons _ hstep1' hr', hinv', hpcEq', hpc2Eq', hstartedEq', hended2Eq',
          hended0Eq', hspwEq', ?_⟩
        have hseg' : emitted CEv.emit
            (some (.act 0 (some (.send 0 ⟨2, 0, 2⟩ 0 false none)) true d' cell' w' false) :: es'') =
            CEv.emit (some (.act 0 (some (.send 0 ⟨2, 0, 2⟩ 0 false none)) true d' cell' w' false)) ++
              emitted CEv.emit es'' := by
          simp only [emitted, List.flatMap_cons]
        rw [hseg, hseg']
        apply PmCorrSteps.append _ hcorr
        simp only [CEv.emit, Option.toList_some]
        exact PmCorrSteps.keep (Or.inl rfl)
          (PmCorrSteps.keep (Or.inr (Or.inl ⟨0, d, d', false, rfl, rfl⟩))
            (PmCorrSteps.keep (Or.inr (Or.inr ⟨0, cell, w, cell', w', rfl, rfl⟩))
              PmCorrSteps.nil))
      · rcases hrest with h3 | hrest
        · -- send of context 0 at address 6
          obtain ⟨d, cell, w, he, hpc⟩ := h3
          subst he
          obtain ⟨hpcval, hpc2v, hspwv, hend0v⟩ := pm_act_send6_pc hf hc hu hstep
          have hpc'0 : (u'.ctl 0).pc = 6 := by rw [← hpcEq]; exact hpc
          obtain ⟨d', cell', w', v1', hstep1', hinv1', hpc1', hpc21', hspw1', hend01'⟩ :=
            send6_step_pm hf' hc' hu' hpc'0
          obtain ⟨es'', v', hr', hinv', hpcEq', hpc2Eq', hstartedEq', hended2Eq', hended0Eq',
            hspwEq', hcorr⟩ :=
            ih hinvv hinv1' (hpcval.trans hpc1'.symm)
              (hpc2v.trans (hpc2Eq.trans hpc21'.symm))
              (pm_started2_eq_of_pc_eq hinvv hinv1' (hpcval.trans hpc1'.symm))
              (pm_ended2_eq_of_pc_eq hinvv hinv1' (hpcval.trans hpc1'.symm))
              ((pm_ended0_of_pc_ne hinvv (by rw [hpcval]; omega)).trans (pm_ended0_of_pc_ne hinv1' (by rw [hpc1']; omega)).symm)
              (by rw [pm_spawner_of_pc_ge4 hinvv (show (v0.ctl 0).pc = 4 ∨ (v0.ctl 0).pc = 5 ∨ (v0.ctl 0).pc = 6 ∨ (v0.ctl 0).pc = 7 from Or.inr (Or.inr (Or.inl hpcval))),
                pm_spawner_of_pc_ge4 hinv1' (show (v1'.ctl 0).pc = 4 ∨ (v1'.ctl 0).pc = 5 ∨ (v1'.ctl 0).pc = 6 ∨ (v1'.ctl 0).pc = 7 from Or.inr (Or.inr (Or.inl hpc1')))])
          refine ⟨some (.act 0 (some (.send 0 ⟨0, 0, 0⟩ 0 false none)) true d' cell' w' false) :: es'',
            v', ReachesBy.cons _ hstep1' hr', hinv', hpcEq', hpc2Eq', hstartedEq', hended2Eq',
            hended0Eq', hspwEq', ?_⟩
          have hseg' : emitted CEv.emit
              (some (.act 0 (some (.send 0 ⟨0, 0, 0⟩ 0 false none)) true d' cell' w' false) :: es'') =
              CEv.emit (some (.act 0 (some (.send 0 ⟨0, 0, 0⟩ 0 false none)) true d' cell' w' false)) ++
                emitted CEv.emit es'' := by
            simp only [emitted, List.flatMap_cons]
          rw [hseg, hseg']
          apply PmCorrSteps.append _ hcorr
          simp only [CEv.emit, Option.toList_some]
          exact PmCorrSteps.keep (Or.inl rfl)
            (PmCorrSteps.keep (Or.inr (Or.inl ⟨0, d, d', false, rfl, rfl⟩))
              (PmCorrSteps.keep (Or.inr (Or.inr ⟨0, cell, w, cell', w', rfl, rfl⟩))
                PmCorrSteps.nil))
        · rcases hrest with h4 | hrest
          · -- spawn of context 0
            obtain ⟨d, cell, w, he, hpc3, -⟩ := h4
            subst he
            obtain ⟨hpcval, hpc2v, hspwv⟩ := pm_act_spawn_pc hu hstep
            have hpc'0 : (u'.ctl 0).pc = 3 := by rw [← hpcEq]; exact hpc3
            obtain ⟨d', cell', w', v1', hstep1', hinv1', hpc1', -, hpc21', hspw1'⟩ :=
              spawn_step_pm hf' hc' hu' hpc'0
            obtain ⟨es'', v', hr', hinv', hpcEq', hpc2Eq', hstartedEq', hended2Eq', hended0Eq',
              hspwEq', hcorr⟩ :=
              ih hinvv hinv1' (hpcval.trans hpc1'.symm)
                (hpc2v.trans (hpc2Eq.trans hpc21'.symm))
                (pm_started2_eq_of_pc_eq hinvv hinv1' (hpcval.trans hpc1'.symm))
                (pm_ended2_eq_of_pc_eq hinvv hinv1' (hpcval.trans hpc1'.symm))
                (by rw [pm_ended0_of_pc_ne hinvv (by rw [hpcval]; omega),
                  pm_ended0_of_pc_ne hinv1' (by rw [hpc1']; omega)])
                (by rw [hspwv, hspw1'])
            refine ⟨some (.act 0 (some (.spawn 0 2 0)) true d' cell' w' false) :: es'', v',
              ReachesBy.cons _ hstep1' hr', hinv', hpcEq', hpc2Eq', hstartedEq', hended2Eq',
              hended0Eq', hspwEq', ?_⟩
            have hseg' : emitted CEv.emit
                (some (.act 0 (some (.spawn 0 2 0)) true d' cell' w' false) :: es'') =
                CEv.emit (some (.act 0 (some (.spawn 0 2 0)) true d' cell' w' false)) ++
                  emitted CEv.emit es'' := by
              simp only [emitted, List.flatMap_cons]
            rw [hseg, hseg']
            apply PmCorrSteps.append _ hcorr
            simp only [CEv.emit, Option.toList_some]
            exact PmCorrSteps.keep (Or.inl rfl)
              (PmCorrSteps.keep (Or.inr (Or.inl ⟨0, d, d', false, rfl, rfl⟩))
                (PmCorrSteps.keep (Or.inr (Or.inr ⟨0, cell, w, cell', w', rfl, rfl⟩))
                  PmCorrSteps.nil))
          · rcases hrest with h5 | hrest
            · -- preempt of context 0
              obtain ⟨d, cell, w, he, hpc4, -, -⟩ := h5
              subst he
              have hpcval : (v0.ctl 0).pc = 5 := (pm_act_preempt_pc hf hc hu hstep).1
              have hpc2v : (v0.ctl 2).pc = (s0.ctl 2).pc := (pm_act_preempt_pc hf hc hu hstep).2
              have hpc'0 : (u'.ctl 0).pc = 4 := by rw [← hpcEq]; exact hpc4
              have hst2' : u'.ref.started 2 = true := by
                rw [← hstartedEq]; exact hu.2.2.2.2.2.1 (Or.inl hpc4)
              have hend2' : u'.ref.ended 2 = false := by
                rw [← hended2Eq]; exact hu.2.2.2.2.1 (Or.inr (Or.inr (Or.inr hpc4)))
              obtain ⟨d', cell', w', v1', hstep1', hinv1', hpc1', -, hpc21'⟩ :=
                preempt_step_pm hf' hc' hu' hpc'0 hst2' hend2'
              obtain ⟨es'', v', hr', hinv', hpcEq', hpc2Eq', hstartedEq', hended2Eq', hended0Eq',
                hspwEq', hcorr⟩ :=
                ih hinvv hinv1' (hpcval.trans hpc1'.symm)
                  (hpc2v.trans (hpc2Eq.trans hpc21'.symm))
                  (pm_started2_eq_of_pc_eq hinvv hinv1' (hpcval.trans hpc1'.symm))
                  (pm_ended2_eq_of_pc_eq hinvv hinv1' (hpcval.trans hpc1'.symm))
                  ((pm_ended0_of_pc_ne hinvv (by omega)).trans (pm_ended0_of_pc_ne hinv1' (by omega)).symm)
                  (by rw [pm_spawner_of_pc_ge4 hinvv (show (v0.ctl 0).pc = 4 ∨ (v0.ctl 0).pc = 5 ∨ (v0.ctl 0).pc = 6 ∨ (v0.ctl 0).pc = 7 from Or.inr (Or.inl hpcval)),
                    pm_spawner_of_pc_ge4 hinv1' (show (v1'.ctl 0).pc = 4 ∨ (v1'.ctl 0).pc = 5 ∨ (v1'.ctl 0).pc = 6 ∨ (v1'.ctl 0).pc = 7 from Or.inr (Or.inl hpc1'))])
              refine ⟨some (.act 0 (some (.preempt 0 2)) true d' cell' w' false) :: es'', v',
                ReachesBy.cons _ hstep1' hr', hinv', hpcEq', hpc2Eq', hstartedEq', hended2Eq',
                hended0Eq', hspwEq', ?_⟩
              have hseg' : emitted CEv.emit
                  (some (.act 0 (some (.preempt 0 2)) true d' cell' w' false) :: es'') =
                  CEv.emit (some (.act 0 (some (.preempt 0 2)) true d' cell' w' false)) ++
                    emitted CEv.emit es'' := by
                simp only [emitted, List.flatMap_cons]
              rw [hseg, hseg']
              apply PmCorrSteps.append _ hcorr
              simp only [CEv.emit, Option.toList_some]
              exact PmCorrSteps.keep (Or.inl rfl)
                (PmCorrSteps.keep (Or.inr (Or.inl ⟨0, d, d', false, rfl, rfl⟩))
                  (PmCorrSteps.keep (Or.inr (Or.inr ⟨0, cell, w, cell', w', rfl, rfl⟩))
                    PmCorrSteps.nil))
            · rcases hrest with h6 | hrest
              · -- stop of context 0
                obtain ⟨d, cell, w, he, hpc7⟩ := h6
                subst he
                obtain ⟨hpcval0, hendv, hpc2v⟩ := pm_act_stop0_pc hf hc hu hstep
                have hend0 : s0.ref.ended 0 = false := (pm_stop0_started_ended hstep).2
                have hend0' : u'.ref.ended 0 = false := by
                  rw [← hended0Eq]; exact hend0
                have hpcval : (v0.ctl 0).pc = 7 := by rw [hpcval0]; exact hpc7
                obtain ⟨d', cell', w', v1', hstep1', hinv1', hpc1', hend1', hpc21'⟩ :=
                  stop0_step_pm hf' hc' hu' (by rw [← hpcEq]; exact hpc7) hend0'
                obtain ⟨es'', v', hr', hinv', hpcEq', hpc2Eq', hstartedEq', hended2Eq', hended0Eq',
                  hspwEq', hcorr⟩ :=
                  ih hinvv hinv1' (hpcval.trans hpc1'.symm)
                    (hpc2v.trans (hpc2Eq.trans hpc21'.symm))
                    (pm_started2_eq_of_pc_eq hinvv hinv1' (hpcval.trans hpc1'.symm))
                    (pm_ended2_eq_of_pc_eq hinvv hinv1' (hpcval.trans hpc1'.symm))
                    (by rw [hendv, hend1'])
                    (by rw [pm_spawner_of_pc_ge4 hinvv (Or.inr (Or.inr (Or.inr hpcval))),
                      pm_spawner_of_pc_ge4 hinv1' (Or.inr (Or.inr (Or.inr hpc1')))])
                refine ⟨some (.act 0 (some (.endCtx 0)) true d' cell' w' false) :: es'', v',
                  ReachesBy.cons _ hstep1' hr', hinv', hpcEq', hpc2Eq', hstartedEq', hended2Eq',
                  hended0Eq', hspwEq', ?_⟩
                have hseg' : emitted CEv.emit
                    (some (.act 0 (some (.endCtx 0)) true d' cell' w' false) :: es'') =
                    CEv.emit (some (.act 0 (some (.endCtx 0)) true d' cell' w' false)) ++
                      emitted CEv.emit es'' := by
                  simp only [emitted, List.flatMap_cons]
                rw [hseg, hseg']
                apply PmCorrSteps.append _ hcorr
                simp only [CEv.emit, Option.toList_some]
                exact PmCorrSteps.keep (Or.inl rfl)
                  (PmCorrSteps.keep (Or.inr (Or.inl ⟨0, d, d', false, rfl, rfl⟩))
                    (PmCorrSteps.keep (Or.inr (Or.inr ⟨0, cell, w, cell', w', rfl, rfl⟩))
                      PmCorrSteps.nil))
              · rcases hrest with h7 | hrest
                · -- send of context 2
                  obtain ⟨d, cell, w, he, hpc8⟩ := h7
                  subst he
                  obtain ⟨hpc2val, hpc0v, hspwv, hend0v⟩ := pm_act_send8_pc2 hf hc hu hstep
                  have hst2 : s0.ref.started 2 = true := (pm_act2_started_ended hstep).1
                  have hend2 : s0.ref.ended 2 = false := (pm_act2_started_ended hstep).2
                  have hst2' : u'.ref.started 2 = true := by
                    rw [← hstartedEq]; exact hst2
                  have hend2' : u'.ref.ended 2 = false := by
                    rw [← hended2Eq]; exact hend2
                  obtain ⟨d', cell', w', v1', hstep1', hinv1', hpc21', hpc01', hspw1', hend01'⟩ :=
                    send8_step_pm hf' hc' hu' (by rw [← hpc2Eq]; exact hpc8) hst2' hend2'
                  obtain ⟨es'', v', hr', hinv', hpcEq', hpc2Eq', hstartedEq', hended2Eq',
                    hended0Eq', hspwEq', hcorr⟩ :=
                    ih hinvv hinv1' (hpc0v.trans (hpcEq.trans hpc01'.symm))
                      (hpc2val.trans hpc21'.symm)
                      (pm_started2_eq_of_pc_eq hinvv hinv1' (hpc0v.trans (hpcEq.trans hpc01'.symm)))
                      (pm_ended2_eq_of_pc_eq hinvv hinv1' (hpc0v.trans (hpcEq.trans hpc01'.symm)))
                      ((pm_ended0_of_pc_ne hinvv (by rw [hpcval]; omega)).trans (pm_ended0_of_pc_ne hinv1' (by rw [hpc1']; omega)).symm)
                      (by simp only [hspwv, hspwEq, hspw1'])
                  refine ⟨some (.act 2 (some (.send 2 ⟨0, 0, 0⟩ 0 false none)) true d' cell' w' false) :: es'',
                    v', ReachesBy.cons _ hstep1' hr', hinv', hpcEq', hpc2Eq', hstartedEq',
                    hended2Eq', hended0Eq', hspwEq', ?_⟩
                  have hseg' : emitted CEv.emit
                      (some (.act 2 (some (.send 2 ⟨0, 0, 0⟩ 0 false none)) true d' cell' w' false) :: es'') =
                      CEv.emit (some (.act 2 (some (.send 2 ⟨0, 0, 0⟩ 0 false none)) true d' cell' w' false)) ++
                        emitted CEv.emit es'' := by
                    simp only [emitted, List.flatMap_cons]
                  rw [hseg, hseg']
                  apply PmCorrSteps.append _ hcorr
                  simp only [CEv.emit, Option.toList_some]
                  exact PmCorrSteps.keep (Or.inl rfl)
                    (PmCorrSteps.keep (Or.inr (Or.inl ⟨2, d, d', false, rfl, rfl⟩))
                      (PmCorrSteps.keep (Or.inr (Or.inr ⟨2, cell, w, cell', w', rfl, rfl⟩))
                        PmCorrSteps.nil))
                · rcases hrest with h8 | hrest
                  · -- jump of context 2
                    obtain ⟨d, cell, w, he, hpc9⟩ := h8
                    subst he
                    obtain ⟨hpc2val, hpc0v, hspwv, hend0v⟩ := pm_act_jump2_pc hf hc hu hstep hpc9
                    have hst2 : s0.ref.started 2 = true := (pm_act2_started_ended hstep).1
                    have hend2 : s0.ref.ended 2 = false := (pm_act2_started_ended hstep).2
                    have hst2' : u'.ref.started 2 = true := by
                      rw [← hstartedEq]; exact hst2
                    have hend2' : u'.ref.ended 2 = false := by
                      rw [← hended2Eq]; exact hend2
                    obtain ⟨d', cell', w', v1', hstep1', hinv1', hpc21', -, -, hend01', hpc01', hspw1'⟩ :=
                      jump2_step_pm hf' hc' hu' (by rw [← hpc2Eq]; exact hpc9) hst2' hend2'
                    obtain ⟨es'', v', hr', hinv', hpcEq', hpc2Eq', hstartedEq', hended2Eq',
                      hended0Eq', hspwEq', hcorr⟩ :=
                      ih hinvv hinv1' (hpc0v.trans (hpcEq.trans hpc01'.symm))
                        (hpc2val.trans hpc21'.symm)
                        (pm_started2_eq_of_pc_eq hinvv hinv1' (hpc0v.trans (hpcEq.trans hpc01'.symm)))
                        (pm_ended2_eq_of_pc_eq hinvv hinv1' (hpc0v.trans (hpcEq.trans hpc01'.symm)))
                        ((pm_ended0_of_pc_ne hinvv (by rw [hpcval]; omega)).trans (pm_ended0_of_pc_ne hinv1' (by rw [hpc1']; omega)).symm)
                        (by simp only [hspwv, hspwEq, hspw1'])
                    refine ⟨some (.act 2 none false d' cell' w' false) :: es'', v',
                      ReachesBy.cons _ hstep1' hr', hinv', hpcEq', hpc2Eq', hstartedEq',
                      hended2Eq', hended0Eq', hspwEq', ?_⟩
                    have hseg' : emitted CEv.emit
                        (some (.act 2 none false d' cell' w' false) :: es'') =
                        CEv.emit (some (.act 2 none false d' cell' w' false)) ++
                          emitted CEv.emit es'' := by
                      simp only [emitted, List.flatMap_cons]
                    rw [hseg, hseg']
                    apply PmCorrSteps.append _ hcorr
                    simp only [CEv.emit, Option.toList_none, List.nil_append]
                    exact PmCorrSteps.keep (Or.inr (Or.inl ⟨2, d, d', false, rfl, rfl⟩))
                      (PmCorrSteps.keep (Or.inr (Or.inr ⟨2, cell, w, cell', w', rfl, rfl⟩))
                        PmCorrSteps.nil)
                  · rcases hrest with h9 | hrest
                    · -- answer of the outside
                      obtain ⟨c, m, he, hc02, hlab, hpay⟩ := h9
                      subst he
                      have hstartedc : s0.ref.started c = true := by
                        cases hstep with
                        | env _ hout => exact hout.1
                      have hstartedc' : u'.ref.started c = true := by
                        rcases hc02 with rfl | rfl
                        · exact hu'.1.1
                        · rw [← hstartedEq]; exact hstartedc
                      have hout' : OutsideStep (Decl.ofText p_preempt) h' h'.confined
                          h'.faults h'.crashes u'.ref (.recv c m) :=
                        ⟨hstartedc', by rw [hlab]; exact (pPreempt_declAt.2.1 m.qid).symm, hpay⟩
                      obtain ⟨v1', hstep1'⟩ : ∃ v', CStep (elaborateText p_preempt)
                          (Decl.ofText p_preempt) h' u' (some (.env (.recv c m))) v' :=
                        ⟨_, CStep.env (Or.inr (Or.inr ⟨c, m, rfl⟩)) hout'⟩
                      have hinv1' : PmInv v1' := (cstep_pm_class hf' hc' hu' hstep1').1
                      have hpres1 : v0.ref.started 2 = s0.ref.started 2 ∧
                          v0.ref.ended 2 = s0.ref.ended 2 ∧ v0.ref.ended 0 = s0.ref.ended 0 ∧
                          v0.ref.spawner 2 = s0.ref.spawner 2 := by
                        cases hstep with
                        | env _ _ => exact ⟨rfl, rfl, rfl, rfl⟩
                      have hpres1' : v1'.ref.started 2 = u'.ref.started 2 ∧
                          v1'.ref.ended 2 = u'.ref.ended 2 ∧ v1'.ref.ended 0 = u'.ref.ended 0 ∧
                          v1'.ref.spawner 2 = u'.ref.spawner 2 := by
                        cases hstep1' with
                        | env _ _ => exact ⟨rfl, rfl, rfl, rfl⟩
                      have hpcEq1 : (v0.ctl 0).pc = (v1'.ctl 0).pc := by
                        have hp1 := pm_pc_preserved_zero hf hc hu hstep
                          (fun _ _ _ _ _ _ heq => by cases heq) (fun heq => by cases heq)
                        have hp1' := pm_pc_preserved_zero hf' hc' hu' hstep1'
                          (fun _ _ _ _ _ _ heq => by cases heq) (fun heq => by cases heq)
                        rw [hp1, hp1', hpcEq]
                      have hpc2Eq1 : (v0.ctl 2).pc = (v1'.ctl 2).pc := by
                        have hp2 := pm_pc_preserved_two hf hc hu hstep
                          (fun _ _ _ _ _ _ heq => by cases heq) (fun heq => by cases heq)
                        have hp2' := pm_pc_preserved_two hf' hc' hu' hstep1'
                          (fun _ _ _ _ _ _ heq => by cases heq) (fun heq => by cases heq)
                        rw [hp2, hp2', hpc2Eq]
                      obtain ⟨es'', v', hr', hinv', hpcEq', hpc2Eq', hstartedEq', hended2Eq',
                        hended0Eq', hspwEq', hcorr⟩ :=
                        ih hinvv hinv1' hpcEq1 hpc2Eq1 (by rw [hpres1.1, hpres1'.1, hstartedEq])
                          (by rw [hpres1.2.1, hpres1'.2.1, hended2Eq])
                          (by rw [hpres1.2.2.1, hpres1'.2.2.1, hended0Eq])
                          (by rw [hpres1.2.2.2, hpres1'.2.2.2, hspwEq])
                      refine ⟨some (.env (.recv c m)) :: es'', v',
                        ReachesBy.cons _ hstep1' hr', hinv', hpcEq', hpc2Eq', hstartedEq',
                        hended2Eq', hended0Eq', hspwEq', ?_⟩
                      have hseg' : emitted CEv.emit (some (.env (.recv c m)) :: es'') =
                          CEv.emit (some (.env (.recv c m))) ++ emitted CEv.emit es'' := by
                        simp only [emitted, List.flatMap_cons]
                      rw [hseg, hseg']
                      apply PmCorrSteps.append _ hcorr
                      simp only [CEv.emit]
                      exact PmCorrSteps.keep (Or.inl rfl) PmCorrSteps.nil
                    · rcases hrest with h10 | hrest
                      · -- crash of the outside
                        subst h10
                        have hcrashh : h.crashes = true := by
                          cases hstep with
                          | env _ hout => exact hout
                        have hout' : OutsideStep (Decl.ofText p_preempt) h' h'.confined
                            h'.faults h'.crashes u'.ref .crash :=
                          by rw [← hcrashEq]; exact hcrashh
                        obtain ⟨v1', hstep1'⟩ : ∃ v', CStep (elaborateText p_preempt)
                            (Decl.ofText p_preempt) h' u' (some (.env .crash)) v' :=
                          ⟨_, CStep.env (Or.inr (Or.inl rfl)) hout'⟩
                        have hinv1' : PmInv v1' := (cstep_pm_class hf' hc' hu' hstep1').1
                        have hpcv : (v0.ctl 0).pc = 1 := by
                          cases hstep with
                          | env _ _ =>
                            simp only [afterOutside, Ctl.init, pPreempt_entry_all,
                              show ¬ ((0 : Nat) = 2) by omega, ↓reduceIte]
                        have hpcv' : (v1'.ctl 0).pc = 1 := by
                          cases hstep1' with
                          | env _ _ =>
                            simp only [afterOutside, Ctl.init, pPreempt_entry_all,
                              show ¬ ((0 : Nat) = 2) by omega, ↓reduceIte]
                        have hpc2v : (v0.ctl 2).pc = 8 := by
                          cases hstep with
                          | env _ _ =>
                            simp only [afterOutside, Ctl.init, pPreempt_entry_all, ↓reduceIte]
                        have hpc2v' : (v1'.ctl 2).pc = 8 := by
                          cases hstep1' with
                          | env _ _ =>
                            simp only [afterOutside, Ctl.init, pPreempt_entry_all, ↓reduceIte]
                        obtain ⟨es'', v', hr', hinv', hpcEq', hpc2Eq', hstartedEq', hended2Eq',
                          hended0Eq', hspwEq', hcorr⟩ :=
                          ih hinvv hinv1' (by rw [hpcv, hpcv']) (by rw [hpc2v, hpc2v'])
                            (by cases hstep with | env _ _ =>
                              cases hstep1' with | env _ _ => rfl)
                            (by cases hstep with | env _ _ =>
                              cases hstep1' with | env _ _ => rfl)
                            (by cases hstep with | env _ _ =>
                              cases hstep1' with | env _ _ => rfl)
                            (by cases hstep with | env _ _ =>
                              cases hstep1' with | env _ _ => first | rfl | exact hspwEq)
                        refine ⟨some (.env .crash) :: es'', v',
                          ReachesBy.cons _ hstep1' hr', hinv', hpcEq', hpc2Eq', hstartedEq',
                          hended2Eq', hended0Eq', hspwEq', ?_⟩
                        have hseg' : emitted CEv.emit (some (.env .crash) :: es'') =
                            CEv.emit (some (.env .crash)) ++ emitted CEv.emit es'' := by
                          simp only [emitted, List.flatMap_cons]
                        rw [hseg, hseg']
                        apply PmCorrSteps.append _ hcorr
                        simp only [CEv.emit]
                        exact PmCorrSteps.keep (Or.inl rfl) PmCorrSteps.nil
                      · rcases hrest with h11 | h12
                        · -- write-back of the outside: dropped
                          obtain ⟨l, he⟩ := h11
                          subst he
                          have hpres1 : v0.ref.started 2 = s0.ref.started 2 ∧
                              v0.ref.ended 2 = s0.ref.ended 2 ∧ v0.ref.ended 0 = s0.ref.ended 0 ∧
                              v0.ref.spawner 2 = s0.ref.spawner 2 := by
                            cases hstep with
                            | env _ _ => exact ⟨rfl, rfl, rfl, rfl⟩
                          have hpcEq1 : (v0.ctl 0).pc = (u'.ctl 0).pc := by
                            have hp1 := pm_pc_preserved_zero hf hc hu hstep
                              (fun _ _ _ _ _ _ heq => by cases heq) (fun heq => by cases heq)
                            rw [hp1, hpcEq]
                          have hpc2Eq1 : (v0.ctl 2).pc = (u'.ctl 2).pc := by
                            have hp2 := pm_pc_preserved_two hf hc hu hstep
                              (fun _ _ _ _ _ _ heq => by cases heq) (fun heq => by cases heq)
                            rw [hp2, hpc2Eq]
                          obtain ⟨es'', v', hr', hinv', hpcEq', hpc2Eq', hstartedEq', hended2Eq',
                            hended0Eq', hspwEq', hcorr⟩ :=
                            ih hinvv hu' hpcEq1 hpc2Eq1 (by rw [hpres1.1, hstartedEq])
                              (by rw [hpres1.2.1, hended2Eq])
                              (by rw [hpres1.2.2.1, hended0Eq])
                              (by rw [hpres1.2.2.2, hspwEq])
                          refine ⟨es'', v', hr', hinv', hpcEq', hpc2Eq', hstartedEq',
                            hended2Eq', hended0Eq', hspwEq', ?_⟩
                          rw [hseg]
                          simp only [CEv.emit]
                          exact PmCorrSteps.append
                            (PmCorrSteps.drop (Or.inr (Or.inr ⟨l, rfl⟩)) PmCorrSteps.nil) hcorr
                        · rcases h12 with h12 | h13
                          · -- transient run: dropped
                            obtain ⟨c, pc, n, cell, w, sc, ds, he, -⟩ := h12
                            subst he
                            have hpres1 : v0.ref.started 2 = s0.ref.started 2 ∧
                                v0.ref.ended 2 = s0.ref.ended 2 ∧
                                v0.ref.ended 0 = s0.ref.ended 0 ∧
                                v0.ref.spawner 2 = s0.ref.spawner 2 := by
                              cases hstep with
                              | spec _ _ _ _ _ _ _ => exact ⟨rfl, rfl, rfl, rfl⟩
                            have hpcEq1 : (v0.ctl 0).pc = (u'.ctl 0).pc := by
                              have hp1 := pm_pc_preserved_zero hf hc hu hstep
                                (fun _ _ _ _ _ _ heq => by cases heq) (fun heq => by cases heq)
                              rw [hp1, hpcEq]
                            have hpc2Eq1 : (v0.ctl 2).pc = (u'.ctl 2).pc := by
                              have hp2 := pm_pc_preserved_two hf hc hu hstep
                                (fun _ _ _ _ _ _ heq => by cases heq) (fun heq => by cases heq)
                              rw [hp2, hpc2Eq]
                            obtain ⟨es'', v', hr', hinv', hpcEq', hpc2Eq', hstartedEq',
                              hended2Eq', hended0Eq', hspwEq', hcorr⟩ :=
                              ih hinvv hu' hpcEq1 hpc2Eq1 (by rw [hpres1.1, hstartedEq])
                                (by rw [hpres1.2.1, hended2Eq])
                                (by rw [hpres1.2.2.1, hended0Eq])
                                (by rw [hpres1.2.2.2, hspwEq])
                            refine ⟨es'', v', hr', hinv', hpcEq', hpc2Eq', hstartedEq',
                              hended2Eq', hended0Eq', hspwEq', ?_⟩
                            rw [hseg]
                            simp only [CEv.emit]
                            exact PmCorrSteps.append
                              (PmCorrSteps.drop (Or.inl ⟨c, pc, n, cell, w, sc, ds, rfl⟩)
                                PmCorrSteps.nil) hcorr
                          · -- noise: dropped
                            obtain ⟨cell, w, he⟩ := h13
                            subst he
                            have hpres1 : v0.ref.started 2 = s0.ref.started 2 ∧
                                v0.ref.ended 2 = s0.ref.ended 2 ∧
                                v0.ref.ended 0 = s0.ref.ended 0 ∧
                                v0.ref.spawner 2 = s0.ref.spawner 2 := by
                              cases hstep with
                              | noise _ _ => exact ⟨rfl, rfl, rfl, rfl⟩
                            have hpcEq1 : (v0.ctl 0).pc = (u'.ctl 0).pc := by
                              have hp1 := pm_pc_preserved_zero hf hc hu hstep
                                (fun _ _ _ _ _ _ heq => by cases heq) (fun heq => by cases heq)
                              rw [hp1, hpcEq]
                            have hpc2Eq1 : (v0.ctl 2).pc = (u'.ctl 2).pc := by
                              have hp2 := pm_pc_preserved_two hf hc hu hstep
                                (fun _ _ _ _ _ _ heq => by cases heq) (fun heq => by cases heq)
                              rw [hp2, hpc2Eq]
                            obtain ⟨es'', v', hr', hinv', hpcEq', hpc2Eq', hstartedEq',
                              hended2Eq', hended0Eq', hspwEq', hcorr⟩ :=
                              ih hinvv hu' hpcEq1 hpc2Eq1 (by rw [hpres1.1, hstartedEq])
                                (by rw [hpres1.2.1, hended2Eq])
                                (by rw [hpres1.2.2.1, hended0Eq])
                                (by rw [hpres1.2.2.2, hspwEq])
                            refine ⟨es'', v', hr', hinv', hpcEq', hpc2Eq', hstartedEq',
                              hended2Eq', hended0Eq', hspwEq', ?_⟩
                            rw [hseg]
                            simp only [CEv.emit]
                            exact PmCorrSteps.append
                              (PmCorrSteps.drop (Or.inr (Or.inl ⟨cell, w, rfl⟩))
                                PmCorrSteps.nil) hcorr

/-- Portability over A at `p_preempt`: every run of A under a hardware choice satisfying
    its rows replays under every other such choice agreeing on the rows named in the goal
    conjunct, with the same threads untimed. -/
theorem k3m1_preempt_portableA {M : CodeModel} (hE : M.elaborate = elaborateText) {h h' : Hw}
    (hrows : M.rowsHold p_preempt h) (hrows' : M.rowsHold p_preempt h')
    (_hconf : h.confined = h'.confined) (_hhash : h.hash = h'.hash) (_hmac : h.mac = h'.mac)
    (_hkey : h.keyOf = h'.keyOf) (_hfaults : h.faults = h'.faults)
    (_hcpu : h.cpuFaults = h'.cpuFaults) (hcrashEq : h.crashes = h'.crashes)
    (_hpage : h.pageWords = h'.pageWords) (_hclock : Code.ClockFree (M.code p_preempt)) :
    ∀ x, M.execsA p_preempt h x → ∃ y, M.execsA p_preempt h' y ∧
      SameThreads Ev.untimed x y := by
  obtain ⟨hf, hc⟩ := pPreempt_rowsHold_faultfree hE hrows
  obtain ⟨hf', hc'⟩ := pPreempt_rowsHold_faultfree hE hrows'
  intro x hx
  obtain ⟨es, u, hr, hxeq⟩ := hx
  have hallowed := (pm_a_class_of hE hrows hr).2.2
  rw [pm_step_of_class hE, pm_init_of_class hE] at hr
  obtain ⟨es', u', hr', -, -, -, -, -, -, -, hcorr⟩ :=
    replay_pm hf hc hf' hc' hcrashEq hr pmInv_init pmInv_init rfl rfl rfl rfl rfl rfl
  rw [← pm_step_of_class hE, ← pm_init_of_class hE] at hr'
  refine ⟨Execution.ofList (AB.readRun (M.start p_preempt) [] (emitted CEv.emit es'))
    (M.initDom p_preempt) (durableOfText p_preempt), ⟨es', u', hr', rfl⟩, ?_⟩
  intro c es0
  rw [hxeq, threadIs_ofList_iff, threadIs_ofList_iff,
    threadSurv_corr_pm hcorr (M.start p_preempt) (M.start p_preempt) c rfl hallowed
      (pm_a_class_of hE hrows' hr').2.2]

end Gabbro.Core.Goal.M1
