module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn2.ActPcB
public import Core.Trusted.Proofs.K3.M1.Conc.Spawn2.ActPcC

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
/-- The emitted steps of an acting step with a result step correspond under replay. -/
theorem pm_corr_emit_act_some {c : Ctx} {r : Step} {d cell w d' cell' w' : Nat} :
    PmCorrSteps (CEv.emit (some (.act c (some r) true d cell w false)))
      (CEv.emit (some (.act c (some r) true d' cell' w' false))) := by
  simp only [CEv.emit, Option.toList_some]
  exact PmCorrSteps.keep (Or.inl rfl)
    (PmCorrSteps.keep (Or.inr (Or.inl ⟨c, d, d', false, rfl, rfl⟩))
      (PmCorrSteps.keep (Or.inr (Or.inr ⟨c, cell, w, cell', w', rfl, rfl⟩))
        PmCorrSteps.nil))

/-- The emitted steps of a control-only acting step correspond under replay. -/
theorem pm_corr_emit_act_none {c : Ctx} {d cell w d' cell' w' : Nat} :
    PmCorrSteps (CEv.emit (some (.act c none false d cell w false)))
      (CEv.emit (some (.act c none false d' cell' w' false))) := by
  simp only [CEv.emit, Option.toList_none, List.nil_append]
  exact PmCorrSteps.keep (Or.inr (Or.inl ⟨c, d, d', false, rfl, rfl⟩))
    (PmCorrSteps.keep (Or.inr (Or.inr ⟨c, cell, w, cell', w', rfl, rfl⟩))
      PmCorrSteps.nil)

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
      · have hpcval : (v0.ctl 0).pc = 5 := by
          have h2 := pm_act_const_pc hf hc hu hstep (Or.inl hpc1)
          rw [hpc1] at h2
          exact h2
        have hpc'0 : (u'.ctl 0).pc = 4 := by rw [← hpcEq]; exact hpc1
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
        rw [hseg]
        simp only [emitted, List.flatMap_cons]
        exact PmCorrSteps.append pm_corr_emit_act_none hcorr
      · have hpcval : (v0.ctl 0).pc = 9 := by
          have h2 := pm_act_const_pc hf hc hu hstep (Or.inr hpc1)
          rw [hpc1] at h2
          exact h2
        have hpc'0 : (u'.ctl 0).pc = 8 := by rw [← hpcEq]; exact hpc1
        obtain ⟨d', cell', w', v1', hstep1', hinv1', hpc1', hpc21', hspw1'⟩ :=
          const5_step_pm hf' hc' hu' hpc'0
        obtain ⟨es'', v', hr', hinv', hpcEq', hpc2Eq', hstartedEq', hended2Eq', hended0Eq',
          hspwEq', hcorr⟩ :=
          ih hinvv hinv1' (hpcval.trans hpc1'.symm)
            (by rw [hpres0.2.2.2, hpc21', hpc2Eq])
            (pm_started2_eq_of_pc_eq hinvv hinv1' (hpcval.trans hpc1'.symm))
            (pm_ended2_eq_of_pc_eq hinvv hinv1' (hpcval.trans hpc1'.symm))
            ((pm_ended0_of_pc_ne hinvv (by omega)).trans (pm_ended0_of_pc_ne hinv1' (by omega)).symm)
            (by rw [pm_spawner_of_pc_ge4 hinvv (show (v0.ctl 0).pc = 7 ∨ (v0.ctl 0).pc = 8 ∨ (v0.ctl 0).pc = 9 ∨ (v0.ctl 0).pc = 10 from Or.inr (Or.inr (Or.inl hpcval))),
              pm_spawner_of_pc_ge4 hinv1' (show (v1'.ctl 0).pc = 7 ∨ (v1'.ctl 0).pc = 8 ∨ (v1'.ctl 0).pc = 9 ∨ (v1'.ctl 0).pc = 10 from Or.inr (Or.inr (Or.inl hpc1')))])
        refine ⟨some (.act 0 none false d' cell' w' false) :: es'', v',
          ReachesBy.cons _ hstep1' hr', hinv', hpcEq', hpc2Eq', hstartedEq', hended2Eq',
          hended0Eq', hspwEq', ?_⟩
        rw [hseg]
        simp only [emitted, List.flatMap_cons]
        exact PmCorrSteps.append pm_corr_emit_act_none hcorr
    · rcases hrest with h2 | hrest
      · -- send of context 0 at address 2
        obtain ⟨d, cell, w, he, hpc⟩ := h2
        subst he
        obtain ⟨hpcval, hpc2v, hspwv, hend0v⟩ := pm_act_send2_pc hf hc hu hstep
        have hpc'0 : (u'.ctl 0).pc = 5 := by rw [← hpcEq]; exact hpc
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
        rw [hseg]
        simp only [emitted, List.flatMap_cons]
        exact PmCorrSteps.append pm_corr_emit_act_some hcorr
      · rcases hrest with h3 | hrest
        · -- send of context 0 at address 6
          obtain ⟨d, cell, w, he, hpc⟩ := h3
          subst he
          obtain ⟨hpcval, hpc2v, hspwv, hend0v⟩ := pm_act_send6_pc hf hc hu hstep
          have hpc'0 : (u'.ctl 0).pc = 9 := by rw [← hpcEq]; exact hpc
          obtain ⟨d', cell', w', v1', hstep1', hinv1', hpc1', hpc21', hspw1', hend01'⟩ :=
            send6_step_pm hf' hc' hu' hpc'0
          obtain ⟨es'', v', hr', hinv', hpcEq', hpc2Eq', hstartedEq', hended2Eq', hended0Eq',
            hspwEq', hcorr⟩ :=
            ih hinvv hinv1' (hpcval.trans hpc1'.symm)
              (hpc2v.trans (hpc2Eq.trans hpc21'.symm))
              (pm_started2_eq_of_pc_eq hinvv hinv1' (hpcval.trans hpc1'.symm))
              (pm_ended2_eq_of_pc_eq hinvv hinv1' (hpcval.trans hpc1'.symm))
              (hend0v.trans (hended0Eq.trans hend01'.symm))
              (by rw [pm_spawner_of_pc_ge4 hinvv (show (v0.ctl 0).pc = 7 ∨ (v0.ctl 0).pc = 8 ∨ (v0.ctl 0).pc = 9 ∨ (v0.ctl 0).pc = 10 from Or.inr (Or.inr (Or.inr hpcval))),
                pm_spawner_of_pc_ge4 hinv1' (show (v1'.ctl 0).pc = 7 ∨ (v1'.ctl 0).pc = 8 ∨ (v1'.ctl 0).pc = 9 ∨ (v1'.ctl 0).pc = 10 from Or.inr (Or.inr (Or.inr hpc1')))])
          refine ⟨some (.act 0 (some (.send 0 ⟨0, 0, 0⟩ 0 false none)) true d' cell' w' false) :: es'',
            v', ReachesBy.cons _ hstep1' hr', hinv', hpcEq', hpc2Eq', hstartedEq', hended2Eq',
            hended0Eq', hspwEq', ?_⟩
          rw [hseg]
          simp only [emitted, List.flatMap_cons]
          exact PmCorrSteps.append pm_corr_emit_act_some hcorr
        · rcases hrest with h4 | hrest
          · -- spawn of context 0
            obtain ⟨d, cell, w, he, hpc3, -⟩ := h4
            subst he
            obtain ⟨hpcval, hpc2v, hspwv⟩ := pm_act_spawn_pc hu hstep
            have hpc'0 : (u'.ctl 0).pc = 6 := by rw [← hpcEq]; exact hpc3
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
            rw [hseg]
            simp only [emitted, List.flatMap_cons]
            exact PmCorrSteps.append pm_corr_emit_act_some hcorr
          · rcases hrest with h5 | hrest
            · -- preempt of context 0
              obtain ⟨d, cell, w, shp, he, hpc4, -, -⟩ := h5
              subst he
              have hpcval : (v0.ctl 0).pc = 8 := (pm_act_preempt_pc hf hc hu hstep).1
              have hpc2v : (v0.ctl 2).pc = (s0.ctl 2).pc := (pm_act_preempt_pc hf hc hu hstep).2
              have hpc'0 : (u'.ctl 0).pc = 7 := by rw [← hpcEq]; exact hpc4
              have hst2' : u'.ref.started 2 = true := by
                rw [← hstartedEq]; exact hu.2.2.2.2.2.1 (Or.inl hpc4)
              have hend2' : u'.ref.ended 2 = false := by
                rw [← hended2Eq]; exact hu.2.2.2.2.1 (Or.inr (Or.inr (Or.inr hpc4)))
              obtain ⟨d', cell', w', v1', shp', hstep1', hinv1', hpc1', -, hpc21'⟩ :=
                preempt_step_pm hf' hc' hu' hpc'0 hst2' hend2'
              obtain ⟨es'', v', hr', hinv', hpcEq', hpc2Eq', hstartedEq', hended2Eq', hended0Eq',
                hspwEq', hcorr⟩ :=
                ih hinvv hinv1' (hpcval.trans hpc1'.symm)
                  (hpc2v.trans (hpc2Eq.trans hpc21'.symm))
                  (pm_started2_eq_of_pc_eq hinvv hinv1' (hpcval.trans hpc1'.symm))
                  (pm_ended2_eq_of_pc_eq hinvv hinv1' (hpcval.trans hpc1'.symm))
                  ((pm_ended0_of_pc_ne hinvv (by omega)).trans (pm_ended0_of_pc_ne hinv1' (by omega)).symm)
                  (by rw [pm_spawner_of_pc_ge4 hinvv (show (v0.ctl 0).pc = 7 ∨ (v0.ctl 0).pc = 8 ∨ (v0.ctl 0).pc = 9 ∨ (v0.ctl 0).pc = 10 from Or.inr (Or.inl hpcval)),
                    pm_spawner_of_pc_ge4 hinv1' (show (v1'.ctl 0).pc = 7 ∨ (v1'.ctl 0).pc = 8 ∨ (v1'.ctl 0).pc = 9 ∨ (v1'.ctl 0).pc = 10 from Or.inr (Or.inl hpc1'))])
              have hz : ∀ {hh : Hw} {s : CSys} {shp : Nat} {d cell w : Nat} {v : CSys},
                  PmInv s → (s.ctl 0).pc = 7 →
                  CStep (elaborateText p_preempt) (Decl.ofText p_preempt) hh s
                    (some (.act 0 (some (.preempt 0 2 shp)) true d cell w false)) v → shp = 0 := by
                intro hh s shp d cell w v hsInv hpc7 hs
                have hgen : ∀ {e : Option CEv} {v' : CSys},
                    CStep (elaborateText p_preempt) (Decl.ofText p_preempt) hh s e v' →
                    e = some (.act 0 (some (.preempt 0 2 shp)) true d cell w false) → shp = 0 := by
                  intro e v' hs' hev
                  induction hs' with
                  | act hfin hout hstarted hended hinstr hexec =>
                    simp only [Option.some.injEq, CEv.act.injEq] at hev
                    obtain ⟨hc1eq, hr, -⟩ := hev
                    subst hc1eq
                    rw [hpc7, pPreempt_instr] at hinstr
                    simp only [show ¬ ((7 : Nat) = 4) by omega, show ¬ ((7 : Nat) = 5) by omega,
                      show ¬ ((7 : Nat) = 6) by omega, ↓reduceIte, Option.some.injEq] at hinstr
                    subst hinstr
                    cases hexec
                    injection hr with hr2
                    simp only [Step.preempt.injEq] at hr2
                    rw [← hr2.2.2]
                    have haj := ctl_atJoin_fields (hsInv.2.2.2.2.2.2.2.2.2.1 0 0).2.2.2.2.2.2.2.2
                      (elaborateText p_preempt)
                    have hregA : ((s.ctl 0).atJoin (elaborateText p_preempt)).reg 0 = 2 := by
                      rw [haj.2.1 0, pm_reg_zero hsInv, if_pos (Or.inr (Or.inr hpc7))]
                    have hlabA : ((s.ctl 0).atJoin (elaborateText p_preempt)).lab 0 = 0 := by
                      rw [haj.2.2.1 0, pm_lab_zero hsInv, if_neg (by omega)]
                    have hctlA : ((s.ctl 0).atJoin (elaborateText p_preempt)).ctlLab = 0 := by
                      simp only [Ctl.ctlLab, haj.2.2.2.2.2.2.2, List.foldl_nil]
                    have hheld : s.ref.held 2 = [] :=
                      hsInv.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 2
                    simp only [hregA, hheld, hlabA, hctlA, List.foldl_nil, joinLabel_zero_zero]
                  | env ho => simp only [Option.some.injEq, reduceCtorEq] at hev
                  | spec => simp only [Option.some.injEq, reduceCtorEq] at hev
                  | noise => simp only [Option.some.injEq, reduceCtorEq] at hev
                  | glitch => simp only [Option.some.injEq, reduceCtorEq] at hev
                exact hgen hs rfl
              have hshpeq : shp = shp' := (hz hu hpc4 hstep).trans (hz hu' hpc'0 hstep1').symm
              subst hshpeq
              refine ⟨some (.act 0 (some (.preempt 0 2 shp)) true d' cell' w' false) :: es'', v',
                ReachesBy.cons _ hstep1' hr', hinv', hpcEq', hpc2Eq', hstartedEq', hended2Eq',
                hended0Eq', hspwEq', ?_⟩
              rw [hseg]
              simp only [emitted, List.flatMap_cons]
              exact PmCorrSteps.append pm_corr_emit_act_some hcorr
            · rcases hrest with h6 | hrest
              · -- stop of context 0
                obtain ⟨d, cell, w, shp, he, hpc7⟩ := h6
                subst he
                obtain ⟨hpcval0, hendv, hpc2v⟩ := pm_act_stop0_pc hf hc hu hstep
                have hend0 : s0.ref.ended 0 = false := (pm_stop0_started_ended hstep).2
                have hend0' : u'.ref.ended 0 = false := by
                  rw [← hended0Eq]; exact hend0
                have hpcval : (v0.ctl 0).pc = 10 := by rw [hpcval0]; exact hpc7
                obtain ⟨d', cell', w', v1', shp', hstep1', hinv1', hpc1', hend1', hpc21'⟩ :=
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
                have hz : ∀ {hh : Hw} {s : CSys} {shp : Nat} {d cell w : Nat} {v : CSys},
                    PmInv s → (s.ctl 0).pc = 10 →
                    CStep (elaborateText p_preempt) (Decl.ofText p_preempt) hh s
                      (some (.act 0 (some (.endCtx 0 shp)) true d cell w false)) v → shp = 0 := by
                  intro hh s shp d cell w v hsInv hpc10 hs
                  have hgen : ∀ {e : Option CEv} {v' : CSys},
                      CStep (elaborateText p_preempt) (Decl.ofText p_preempt) hh s e v' →
                      e = some (.act 0 (some (.endCtx 0 shp)) true d cell w false) → shp = 0 := by
                    intro e v' hs' hev
                    induction hs' with
                    | act hfin hout hstarted hended hinstr hexec =>
                      simp only [Option.some.injEq, CEv.act.injEq] at hev
                      obtain ⟨hc1eq, hr, -⟩ := hev
                      subst hc1eq
                      rw [hpc10, pPreempt_instr] at hinstr
                      simp only [show ¬ ((10 : Nat) = 4) by omega, show ¬ ((10 : Nat) = 5) by omega,
                        show ¬ ((10 : Nat) = 6) by omega, show ¬ ((10 : Nat) = 7) by omega,
                        show ¬ ((10 : Nat) = 8) by omega, show ¬ ((10 : Nat) = 9) by omega,
                        ↓reduceIte, Option.some.injEq] at hinstr
                      subst hinstr
                      cases hexec
                      injection hr with hr2
                      simp only [Step.endCtx.injEq] at hr2
                      rw [← hr2.2]
                      have haj := ctl_atJoin_fields (hsInv.2.2.2.2.2.2.2.2.2.1 0 0).2.2.2.2.2.2.2.2
                        (elaborateText p_preempt)
                      simp only [Ctl.ctlLab, haj.2.2.2.2.2.2.2, List.foldl_nil]
                    | env ho => simp only [Option.some.injEq, reduceCtorEq] at hev
                    | spec => simp only [Option.some.injEq, reduceCtorEq] at hev
                    | noise => simp only [Option.some.injEq, reduceCtorEq] at hev
                    | glitch => simp only [Option.some.injEq, reduceCtorEq] at hev
                  exact hgen hs rfl
                have hpc'0 : (u'.ctl 0).pc = 10 := by rw [← hpcEq]; exact hpc7
                have hshpeq : shp = shp' := (hz hu hpc7 hstep).trans (hz hu' hpc'0 hstep1').symm
                subst hshpeq
                refine ⟨some (.act 0 (some (.endCtx 0 shp)) true d' cell' w' false) :: es'', v',
                  ReachesBy.cons _ hstep1' hr', hinv', hpcEq', hpc2Eq', hstartedEq', hended2Eq',
                  hended0Eq', hspwEq', ?_⟩
                rw [hseg]
                simp only [emitted, List.flatMap_cons]
                exact PmCorrSteps.append pm_corr_emit_act_some hcorr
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
                      (hend0v.trans (hended0Eq.trans hend01'.symm))
                      (by simp only [hspwv, hspwEq, hspw1'])
                  refine ⟨some (.act 2 (some (.send 2 ⟨0, 0, 0⟩ 0 false none)) true d' cell' w' false) :: es'',
                    v', ReachesBy.cons _ hstep1' hr', hinv', hpcEq', hpc2Eq', hstartedEq',
                    hended2Eq', hended0Eq', hspwEq', ?_⟩
                  rw [hseg]
                  simp only [emitted, List.flatMap_cons]
                  exact PmCorrSteps.append pm_corr_emit_act_some hcorr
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
                        (hend0v.trans (hended0Eq.trans hend01'.symm))
                        (by simp only [hspwv, hspwEq, hspw1'])
                    refine ⟨some (.act 2 none false d' cell' w' false) :: es'', v',
                      ReachesBy.cons _ hstep1' hr', hinv', hpcEq', hpc2Eq', hstartedEq',
                      hended2Eq', hended0Eq', hspwEq', ?_⟩
                    rw [hseg]
                    simp only [emitted, List.flatMap_cons]
                    exact PmCorrSteps.append pm_corr_emit_act_none hcorr
                  · rcases hrest with h9 | hrest
                    · -- answer of the outside
                      obtain ⟨c, m, he, hc02, hlab, hpay⟩ := h9
                      subst he
                      have hstartedc : s0.ref.started c = true := by
                        cases hstep with
                        | env hout => exact hout.1
                      have hstartedc' : u'.ref.started c = true := by
                        rcases hc02 with rfl | rfl
                        · exact hu'.1.1
                        · rw [← hstartedEq]; exact hstartedc
                      have hout' : OutsideStep (Decl.ofText p_preempt) h' h'.confined
                          h'.faults h'.crashes u'.ref (.recv c m) :=
                        ⟨hstartedc', by rw [hlab]; exact (pPreempt_declAt.2.1 m.qid).symm, hpay⟩
                      obtain ⟨v1', hstep1'⟩ : ∃ v', CStep (elaborateText p_preempt)
                          (Decl.ofText p_preempt) h' u' (some (.env (.recv c m))) v' :=
                        ⟨_, CStep.env hout'⟩
                      have hinv1' : PmInv v1' := (cstep_pm_class hf' hc' hu' hstep1').1
                      have hpres1 : v0.ref.started 2 = s0.ref.started 2 ∧
                          v0.ref.ended 2 = s0.ref.ended 2 ∧ v0.ref.ended 0 = s0.ref.ended 0 ∧
                          v0.ref.spawner 2 = s0.ref.spawner 2 := by
                        cases hstep with
                        | env _ => exact ⟨rfl, rfl, rfl, rfl⟩
                      have hpres1' : v1'.ref.started 2 = u'.ref.started 2 ∧
                          v1'.ref.ended 2 = u'.ref.ended 2 ∧ v1'.ref.ended 0 = u'.ref.ended 0 ∧
                          v1'.ref.spawner 2 = u'.ref.spawner 2 := by
                        cases hstep1' with
                        | env _ => exact ⟨rfl, rfl, rfl, rfl⟩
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
                          | env hout => exact hout
                        have hout' : OutsideStep (Decl.ofText p_preempt) h' h'.confined
                            h'.faults h'.crashes u'.ref .crash :=
                          by rw [← hcrashEq]; exact hcrashh
                        obtain ⟨v1', hstep1'⟩ : ∃ v', CStep (elaborateText p_preempt)
                            (Decl.ofText p_preempt) h' u' (some (.env .crash)) v' :=
                          ⟨_, CStep.env hout'⟩
                        have hinv1' : PmInv v1' := (cstep_pm_class hf' hc' hu' hstep1').1
                        have hpcv : (v0.ctl 0).pc = 4 := by
                          cases hstep with
                          | env _ =>
                            simp only [afterOutside, Ctl.init, pPreempt_entry_all,
                              show ¬ ((0 : Nat) = 2) by omega, ↓reduceIte]
                        have hpcv' : (v1'.ctl 0).pc = 4 := by
                          cases hstep1' with
                          | env _ =>
                            simp only [afterOutside, Ctl.init, pPreempt_entry_all,
                              show ¬ ((0 : Nat) = 2) by omega, ↓reduceIte]
                        have hpc2v : (v0.ctl 2).pc = 11 := by
                          cases hstep with
                          | env _ =>
                            simp only [afterOutside, Ctl.init, pPreempt_entry_all, ↓reduceIte]
                        have hpc2v' : (v1'.ctl 2).pc = 11 := by
                          cases hstep1' with
                          | env _ =>
                            simp only [afterOutside, Ctl.init, pPreempt_entry_all, ↓reduceIte]
                        obtain ⟨es'', v', hr', hinv', hpcEq', hpc2Eq', hstartedEq', hended2Eq',
                          hended0Eq', hspwEq', hcorr⟩ :=
                          ih hinvv hinv1' (by rw [hpcv, hpcv']) (by rw [hpc2v, hpc2v'])
                            (by cases hstep with | env _ =>
                              cases hstep1' with | env _ => rfl)
                            (by cases hstep with | env _ =>
                              cases hstep1' with | env _ => rfl)
                            (by cases hstep with | env _ =>
                              cases hstep1' with | env _ => rfl)
                            (by cases hstep with | env _ =>
                              cases hstep1' with | env _ => first | rfl | exact hspwEq)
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
                            | env _ => exact ⟨rfl, rfl, rfl, rfl⟩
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
                            (PmCorrSteps.drop (Or.inr (Or.inr (Or.inl ⟨l, rfl⟩))) PmCorrSteps.nil) hcorr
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
                          · rcases h13 with ⟨cell, w, he⟩ | ⟨x, he⟩
                            · -- noise: dropped
                              subst he
                              have hpres1 : v0.ref.started 2 = s0.ref.started 2 ∧
                                  v0.ref.ended 2 = s0.ref.ended 2 ∧
                                  v0.ref.ended 0 = s0.ref.ended 0 ∧
                                  v0.ref.spawner 2 = s0.ref.spawner 2 := by
                                cases hstep with
                                | noise _ => exact ⟨rfl, rfl, rfl, rfl⟩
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
                            · -- drain: dropped
                              subst he
                              have hpres1 : v0.ref.started 2 = s0.ref.started 2 ∧
                                  v0.ref.ended 2 = s0.ref.ended 2 ∧
                                  v0.ref.ended 0 = s0.ref.ended 0 ∧
                                  v0.ref.spawner 2 = s0.ref.spawner 2 := by
                                cases hstep with
                                | env _ => exact ⟨rfl, rfl, rfl, rfl⟩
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
                                (PmCorrSteps.drop (Or.inr (Or.inr (Or.inr ⟨x, rfl⟩)))
                                  PmCorrSteps.nil) hcorr

end Gabbro.Core.Goal.M1
