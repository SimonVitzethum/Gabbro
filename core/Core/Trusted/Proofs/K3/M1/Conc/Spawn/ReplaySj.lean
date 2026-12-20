module

public import Core.Trusted.Proofs.K3.M1.Conc.Spawn.PortableA
public import Core.Trusted.Proofs.K3.Goal.Ac.BookA

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-- Replay of a run of `p_spawnjoin` across hardware agreeing on crashes: the acting steps,
    answers and crashes are kept under the new choice, transient runs, noise and write-backs
    are dropped, and the address of context `0` and the started and ended flags of context
    `1` agree throughout. -/
theorem exec_stop_shp {hw : Hw} {s : State} {c : Ctx} {l : Ctl} {d : Nat}
    {tl : List (Ctx × Nat)} {l' : Ctl} {shp : Nat}
    (hexec : Exec hw s c l d tl .stop (some (.endCtx c shp)) l') : shp = l.ctlLab := by
  cases hexec
  rfl

theorem replay_sj {h h' : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    (hf' : h'.faults = false) (hc' : h'.cpuFaults = false) (hcrashEq : h.crashes = h'.crashes) :
    ∀ {u : CSys} {es : List (Option CEv)} {v : CSys},
      ReachesBy (CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h) u es v → SjInv u →
      ∀ {u' : CSys}, SjInv u' → (u.ctl 0).pc = (u'.ctl 0).pc →
        u.ref.started 1 = u'.ref.started 1 → u.ref.ended 1 = u'.ref.ended 1 →
        ∃ es' v', ReachesBy (CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h')
          u' es' v' ∧ SjInv v' ∧ (v.ctl 0).pc = (v'.ctl 0).pc ∧
          v.ref.started 1 = v'.ref.started 1 ∧ v.ref.ended 1 = v'.ref.ended 1 ∧
          SjCorrSteps (emitted CEv.emit es) (emitted CEv.emit es') := by
  intro u es v hr
  induction hr with
  | refl s =>
    intro _ u' hu' hpc hstartedEq hendedEq
    exact ⟨[], u', ReachesBy.refl u', hu', hpc, hstartedEq, hendedEq, SjCorrSteps.nil⟩
  | cons e0 hstep hr ih =>
    rename_i s0 v0 u0 tr'
    intro hu u' hu' hpcEq hstartedEq hendedEq
    obtain ⟨hinvv, hevform, -⟩ := cstep_sj_class hf hc hu hstep
    have hseg : emitted CEv.emit (e0 :: tr') =
        CEv.emit e0 ++ emitted CEv.emit tr' := by
      simp only [emitted, List.flatMap_cons]
    rcases hevform with h1 | hrest
    · -- control-only act of context 0
      obtain ⟨d, cell, w, he, hpc⟩ := h1
      subst he
      rcases hpc with hpc1 | hpc1
      · have hpcval : (v0.ctl 0).pc = 5 := sj_act_const_pc hf hc hu hstep hpc1
        have hendedv : v0.ref.ended 1 = s0.ref.ended 1 := sj_act_none_ended hstep
        have hpc'0 : (u'.ctl 0).pc = 4 := by rw [← hpcEq]; exact hpc1
        obtain ⟨d', cell', w', v1', hstep1', hinv1', hpc1', hended1'⟩ :=
          const_step_sj hf' hc' hu' hpc'0
        obtain ⟨es'', v', hr', hinv', hpcEq', hstartedEq', hendedEq', hcorr⟩ :=
          ih hinvv hinv1' (by rw [hpcval, hpc1'])
            (sj_started1_eq_of_pc_eq hinvv hinv1' (by rw [hpcval, hpc1']))
            (by rw [hendedv, hendedEq, hended1'])
        refine ⟨some (.act 0 none false d' cell' w' false) :: es'', v',
          ReachesBy.cons _ hstep1' hr', hinv', hpcEq', hstartedEq', hendedEq', ?_⟩
        have hseg' : emitted CEv.emit
            (some (.act 0 none false d' cell' w' false) :: es'') =
            CEv.emit (some (.act 0 none false d' cell' w' false)) ++
              emitted CEv.emit es'' := by
          simp only [emitted, List.flatMap_cons]
        rw [hseg, hseg']
        apply SjCorrSteps.append _ hcorr
        simp only [CEv.emit, Option.toList_none, List.nil_append]
        exact SjCorrSteps.keep (Or.inr (Or.inl ⟨0, d, d', false, rfl, rfl⟩))
          (SjCorrSteps.keep (Or.inr (Or.inr ⟨0, cell, w, cell', w', rfl, rfl⟩))
            SjCorrSteps.nil)
      · rcases hpc1 with hpc1 | hpc1
        · have hpcval : (v0.ctl 0).pc = 12 := sj_act_jump_pc hf hc hu hstep (Or.inl hpc1)
          have hendedv : v0.ref.ended 1 = s0.ref.ended 1 := sj_act_none_ended hstep
          have hpc'0 : (u'.ctl 0).pc = 10 ∨ (u'.ctl 0).pc = 13 := by
            rw [← hpcEq]; exact Or.inl hpc1
          obtain ⟨d', cell', w', v1', hstep1', hinv1', hpc1'⟩ :=
            jump_step_sj hf' hc' hu' hpc'0
          obtain ⟨es'', v', hr', hinv', hpcEq', hstartedEq', hendedEq', hcorr⟩ :=
            ih hinvv hinv1' (by rw [hpcval, hpc1'])
              (sj_started1_eq_of_pc_eq hinvv hinv1' (by rw [hpcval, hpc1']))
              (by rw [hinvv.2.2.2.1 (Or.inr (Or.inr (Or.inl hpcval))),
                hinv1'.2.2.2.1 (Or.inr (Or.inr (Or.inl hpc1')))])
          refine ⟨some (.act 0 none false d' cell' w' false) :: es'', v',
            ReachesBy.cons _ hstep1' hr', hinv', hpcEq', hstartedEq', hendedEq', ?_⟩
          have hseg' : emitted CEv.emit
              (some (.act 0 none false d' cell' w' false) :: es'') =
              CEv.emit (some (.act 0 none false d' cell' w' false)) ++
                emitted CEv.emit es'' := by
            simp only [emitted, List.flatMap_cons]
          rw [hseg, hseg']
          apply SjCorrSteps.append _ hcorr
          simp only [CEv.emit, Option.toList_none, List.nil_append]
          exact SjCorrSteps.keep (Or.inr (Or.inl ⟨0, d, d', false, rfl, rfl⟩))
            (SjCorrSteps.keep (Or.inr (Or.inr ⟨0, cell, w, cell', w', rfl, rfl⟩))
              SjCorrSteps.nil)
        · have hpcval : (v0.ctl 0).pc = 12 := sj_act_jump_pc hf hc hu hstep (Or.inr hpc1)
          have hpc'0 : (u'.ctl 0).pc = 10 ∨ (u'.ctl 0).pc = 13 := by
            rw [← hpcEq]; exact Or.inr hpc1
          obtain ⟨d', cell', w', v1', hstep1', hinv1', hpc1'⟩ :=
            jump_step_sj hf' hc' hu' hpc'0
          obtain ⟨es'', v', hr', hinv', hpcEq', hstartedEq', hendedEq', hcorr⟩ :=
            ih hinvv hinv1' (by rw [hpcval, hpc1'])
              (sj_started1_eq_of_pc_eq hinvv hinv1' (by rw [hpcval, hpc1']))
              (by rw [hinvv.2.2.2.1 (Or.inr (Or.inr (Or.inl hpcval))),
                hinv1'.2.2.2.1 (Or.inr (Or.inr (Or.inl hpc1')))])
          refine ⟨some (.act 0 none false d' cell' w' false) :: es'', v',
            ReachesBy.cons _ hstep1' hr', hinv', hpcEq', hstartedEq', hendedEq', ?_⟩
          have hseg' : emitted CEv.emit
              (some (.act 0 none false d' cell' w' false) :: es'') =
              CEv.emit (some (.act 0 none false d' cell' w' false)) ++
                emitted CEv.emit es'' := by
            simp only [emitted, List.flatMap_cons]
          rw [hseg, hseg']
          apply SjCorrSteps.append _ hcorr
          simp only [CEv.emit, Option.toList_none, List.nil_append]
          exact SjCorrSteps.keep (Or.inr (Or.inl ⟨0, d, d', false, rfl, rfl⟩))
            (SjCorrSteps.keep (Or.inr (Or.inr ⟨0, cell, w, cell', w', rfl, rfl⟩))
              SjCorrSteps.nil)
    · rcases hrest with h2 | hrest
      · -- send of context 0
        obtain ⟨d, cell, w, he, hpc⟩ := h2
        subst he
        obtain ⟨hpcval, hendedv⟩ := sj_act_send_pc_ended hu hstep
        have hpc'0 : (u'.ctl 0).pc = 5 ∨ (u'.ctl 0).pc = 7 ∨ (u'.ctl 0).pc = 9 ∨
            (u'.ctl 0).pc = 12 := by
          rw [← hpcEq]; exact hpc
        obtain ⟨d', cell', w', v1', hstep1', hinv1', hpc1', hended1'⟩ :=
          send_step_sj hf' hc' hu' hpc'0
        obtain ⟨es'', v', hr', hinv', hpcEq', hstartedEq', hendedEq', hcorr⟩ :=
          ih hinvv hinv1' (by rw [hpcval, hpc1', ← hpcEq])
            (sj_started1_eq_of_pc_eq hinvv hinv1' (by rw [hpcval, hpc1', ← hpcEq]))
            (by rw [hendedv, hendedEq, hended1'])
        refine ⟨some (.act 0 (some (.send 0 ⟨1, 0, 1⟩ 0 false none)) true d' cell' w' false) ::
            es'', v', ReachesBy.cons _ hstep1' hr', hinv', hpcEq', hstartedEq', hendedEq', ?_⟩
        have hseg' : emitted CEv.emit
            (some (.act 0 (some (.send 0 ⟨1, 0, 1⟩ 0 false none)) true d' cell' w' false) ::
              es'') =
            CEv.emit (some (.act 0 (some (.send 0 ⟨1, 0, 1⟩ 0 false none)) true d' cell' w'
              false)) ++ emitted CEv.emit es'' := by
          simp only [emitted, List.flatMap_cons]
        rw [hseg, hseg']
        apply SjCorrSteps.append _ hcorr
        simp only [CEv.emit, Option.toList_some]
        exact SjCorrSteps.keep (Or.inl rfl)
          (SjCorrSteps.keep (Or.inr (Or.inl ⟨0, d, d', false, rfl, rfl⟩))
            (SjCorrSteps.keep (Or.inr (Or.inr ⟨0, cell, w, cell', w', rfl, rfl⟩))
              SjCorrSteps.nil))
      · rcases hrest with h3 | hrest
        · -- spawn of context 0
          obtain ⟨d, cell, w, he, hpc3, -⟩ := h3
          subst he
          obtain ⟨hpcval, hendedv⟩ := sj_act_spawn_pc_ended hu hstep
          have hpc'0 : (u'.ctl 0).pc = 6 := by rw [← hpcEq]; exact hpc3
          obtain ⟨d', cell', w', v1', hstep1', hinv1', hpc1', -, hended1'⟩ :=
            spawn_step_sj hf' hc' hu' hpc'0
          obtain ⟨es'', v', hr', hinv', hpcEq', hstartedEq', hendedEq', hcorr⟩ :=
            ih hinvv hinv1' (by rw [hpcval, hpc1'])
              (sj_started1_eq_of_pc_eq hinvv hinv1' (by rw [hpcval, hpc1']))
              (by rw [hendedv, hendedEq, hended1'])
          refine ⟨some (.act 0 (some (.spawn 0 1 0)) true d' cell' w' false) :: es'', v',
            ReachesBy.cons _ hstep1' hr', hinv', hpcEq', hstartedEq', hendedEq', ?_⟩
          have hseg' : emitted CEv.emit
              (some (.act 0 (some (.spawn 0 1 0)) true d' cell' w' false) :: es'') =
              CEv.emit (some (.act 0 (some (.spawn 0 1 0)) true d' cell' w' false)) ++
                emitted CEv.emit es'' := by
            simp only [emitted, List.flatMap_cons]
          rw [hseg, hseg']
          apply SjCorrSteps.append _ hcorr
          simp only [CEv.emit, Option.toList_some]
          exact SjCorrSteps.keep (Or.inl rfl)
            (SjCorrSteps.keep (Or.inr (Or.inl ⟨0, d, d', false, rfl, rfl⟩))
              (SjCorrSteps.keep (Or.inr (Or.inr ⟨0, cell, w, cell', w', rfl, rfl⟩))
                SjCorrSteps.nil))
        · rcases hrest with h4 | hrest
          · -- join of context 0
            obtain ⟨d, cell, w, he, hpc5, hended1⟩ := h4
            subst he
            have hpcval : (v0.ctl 0).pc = 9 := sj_act_join_pc hf hc hu hstep
            have hpc'0 : (u'.ctl 0).pc = 8 := by rw [← hpcEq]; exact hpc5
            have hended1' : u'.ref.ended 1 = true := by rw [← hendedEq]; exact hended1
            obtain ⟨d', cell', w', v1', hstep1', hinv1', hpc1'⟩ :=
              join_step_sj hf' hc' hu' hpc'0 hended1'
            obtain ⟨es'', v', hr', hinv', hpcEq', hstartedEq', hendedEq', hcorr⟩ :=
              ih hinvv hinv1' (by rw [hpcval, hpc1'])
                (sj_started1_eq_of_pc_eq hinvv hinv1' (by rw [hpcval, hpc1']))
                (by rw [hinvv.2.2.2.1 (Or.inl hpcval), hinv1'.2.2.2.1 (Or.inl hpc1')])
            refine ⟨some (.act 0 (some (.join 0 1)) true d' cell' w' false) :: es'', v',
              ReachesBy.cons _ hstep1' hr', hinv', hpcEq', hstartedEq', hendedEq', ?_⟩
            have hseg' : emitted CEv.emit
                (some (.act 0 (some (.join 0 1)) true d' cell' w' false) :: es'') =
                CEv.emit (some (.act 0 (some (.join 0 1)) true d' cell' w' false)) ++
                  emitted CEv.emit es'' := by
              simp only [emitted, List.flatMap_cons]
            rw [hseg, hseg']
            apply SjCorrSteps.append _ hcorr
            simp only [CEv.emit, Option.toList_some]
            exact SjCorrSteps.keep (Or.inl rfl)
              (SjCorrSteps.keep (Or.inr (Or.inl ⟨0, d, d', false, rfl, rfl⟩))
                (SjCorrSteps.keep (Or.inr (Or.inr ⟨0, cell, w, cell', w', rfl, rfl⟩))
                  SjCorrSteps.nil))
          · rcases hrest with h5 | hrest
            · -- stop of context 1
              obtain ⟨d, cell, w, shp, he, -⟩ := h5
              subst he
              obtain ⟨hpcval0, hendedv⟩ := sj_act_stop_pc_ended hu hstep
              have hst1 : s0.ref.started 1 = true := (sj_stop_started_ended hstep).1
              have hend1 : s0.ref.ended 1 = false := (sj_stop_started_ended hstep).2
              have hst1' : u'.ref.started 1 = true := by
                rw [← hstartedEq]; exact hst1
              have hend1' : u'.ref.ended 1 = false := by
                rw [← hendedEq]; exact hend1
              obtain ⟨d', cell', w', v1', shp', hstep1', hinv1', -, hended1'', hctl01'⟩ :=
                stop_step_sj hf' hc' hu' hst1' hend1'
              have hpcval1' : (v1'.ctl 0).pc = (u'.ctl 0).pc := by
                rw [hctl01']
              obtain ⟨es'', v', hr', hinv', hpcEq', hstartedEq', hendedEq', hcorr⟩ :=
                ih hinvv hinv1' (by rw [hpcval0, hpcval1', ← hpcEq])
                  (sj_started1_eq_of_pc_eq hinvv hinv1' (by rw [hpcval0, hpcval1', ← hpcEq]))
                  (by rw [hendedv, hended1''])
              have hbook0 : Gabbro.Core.Goal.M1.Ac.CtlBook (s0.ctl 1) := by
                refine ⟨fun r => (hu.2.2.2.2.2.2.2 1 r).2.1,
                  fun r => (hu.2.2.2.2.2.2.2 1 r).2.2.2.2.2.1,
                  fun r => (hu.2.2.2.2.2.2.2 1 r).2.2.2.2.2.2.1,
                  fun r => (hu.2.2.2.2.2.2.2 1 r).2.2.1, ?_,
                  fun r _ => (hu.2.2.2.2.2.2.2 1 r).2.2.2.2.1, ?_⟩
                · intro e he
                  rw [(hu.2.2.2.2.2.2.2 1 0).2.2.2.2.2.2.2.2] at he
                  cases he
                · intro m hm
                  rw [(hu.2.2.2.2.2.2.2 1 1).2.2.2.2.1] at hm
                  cases hm
              have hbook1' : Gabbro.Core.Goal.M1.Ac.CtlBook (u'.ctl 1) := by
                refine ⟨fun r => (hu'.2.2.2.2.2.2.2 1 r).2.1,
                  fun r => (hu'.2.2.2.2.2.2.2 1 r).2.2.2.2.2.1,
                  fun r => (hu'.2.2.2.2.2.2.2 1 r).2.2.2.2.2.2.1,
                  fun r => (hu'.2.2.2.2.2.2.2 1 r).2.2.1, ?_,
                  fun r _ => (hu'.2.2.2.2.2.2.2 1 r).2.2.2.2.1, ?_⟩
                · intro e he
                  rw [(hu'.2.2.2.2.2.2.2 1 0).2.2.2.2.2.2.2.2] at he
                  cases he
                · intro m hm
                  rw [(hu'.2.2.2.2.2.2.2 1 1).2.2.2.2.1] at hm
                  cases hm
              have hshp0 : shp = 0 := by
                have h1 : shp = ((s0.ctl 1).atJoin (elaborateText p_spawnjoin)).ctlLab := by
                  revert hstep
                  generalize hev : (some (.act 1 (some (.endCtx 1 shp)) true d cell w false) :
                    Option CEv) = e0'
                  intro h2
                  induction h2 with
                  | act hfin hout hstarted hended hinstr hexec =>
                    simp only [Option.some.injEq, CEv.act.injEq] at hev
                    obtain ⟨hc1eq, hreq, -⟩ := hev
                    subst hc1eq
                    have hpc1 : (s0.ctl 1).pc = 11 := hu.2.2.2.2.2.1
                    rw [hpc1, pSpawnJoin_instr] at hinstr
                    simp only [show ¬ ((11 : Nat) = 4) by omega, show ¬ ((11 : Nat) = 5) by omega,
                      show ¬ ((11 : Nat) = 6) by omega, show ¬ ((11 : Nat) = 7) by omega,
                      show ¬ ((11 : Nat) = 8) by omega, show ¬ ((11 : Nat) = 9) by omega,
                      show ¬ ((11 : Nat) = 10) by omega, ↓reduceIte, Option.some.injEq] at hinstr
                    subst hinstr
                    cases hexec
                    injection hreq with hr2
                    injection hr2 with hr3
                    exact hr3
                  | env ho =>
                    simp only [Option.some.injEq, reduceCtorEq] at hev
                  | spec =>
                    simp only [Option.some.injEq, reduceCtorEq] at hev
                  | noise =>
                    simp only [Option.some.injEq, reduceCtorEq] at hev
                  | glitch =>
                    simp only [Option.some.injEq, reduceCtorEq] at hev
                rw [h1]
                exact Gabbro.Core.Goal.M1.Ac.ctlLab_atJoin_zero hbook0
              have hshp0' : shp' = 0 := by
                have h1 : shp' = ((u'.ctl 1).atJoin (elaborateText p_spawnjoin)).ctlLab := by
                  revert hstep1'
                  generalize hev : (some (.act 1 (some (.endCtx 1 shp')) true d' cell' w' false) :
                    Option CEv) = e0'
                  intro h2
                  induction h2 with
                  | act hfin hout hstarted hended hinstr hexec =>
                    simp only [Option.some.injEq, CEv.act.injEq] at hev
                    obtain ⟨hc1eq, hreq, -⟩ := hev
                    subst hc1eq
                    have hpc1' : (u'.ctl 1).pc = 11 := hu'.2.2.2.2.2.1
                    rw [hpc1', pSpawnJoin_instr] at hinstr
                    simp only [show ¬ ((11 : Nat) = 4) by omega, show ¬ ((11 : Nat) = 5) by omega,
                      show ¬ ((11 : Nat) = 6) by omega, show ¬ ((11 : Nat) = 7) by omega,
                      show ¬ ((11 : Nat) = 8) by omega, show ¬ ((11 : Nat) = 9) by omega,
                      show ¬ ((11 : Nat) = 10) by omega, ↓reduceIte, Option.some.injEq] at hinstr
                    subst hinstr
                    cases hexec
                    injection hreq with hr2
                    injection hr2 with hr3
                    exact hr3
                  | env ho =>
                    simp only [Option.some.injEq, reduceCtorEq] at hev
                  | spec =>
                    simp only [Option.some.injEq, reduceCtorEq] at hev
                  | noise =>
                    simp only [Option.some.injEq, reduceCtorEq] at hev
                  | glitch =>
                    simp only [Option.some.injEq, reduceCtorEq] at hev
                rw [h1]
                exact Gabbro.Core.Goal.M1.Ac.ctlLab_atJoin_zero hbook1'
              refine ⟨some (.act 1 (some (.endCtx 1 shp')) true d' cell' w' false) :: es'', v',
                ReachesBy.cons _ hstep1' hr', hinv', hpcEq', hstartedEq', hendedEq', ?_⟩
              have hseg' : emitted CEv.emit
                  (some (.act 1 (some (.endCtx 1 shp')) true d' cell' w' false) :: es'') =
                  CEv.emit (some (.act 1 (some (.endCtx 1 shp')) true d' cell' w' false)) ++
                    emitted CEv.emit es'' := by
                simp only [emitted, List.flatMap_cons]
              rw [hseg, hseg']
              apply SjCorrSteps.append _ hcorr
              simp only [CEv.emit, Option.toList_some]
              exact SjCorrSteps.keep (Or.inl (by rw [hshp0, hshp0']))
                (SjCorrSteps.keep (Or.inr (Or.inl ⟨1, d, d', false, rfl, rfl⟩))
                  (SjCorrSteps.keep (Or.inr (Or.inr ⟨1, cell, w, cell', w', rfl, rfl⟩))
                    SjCorrSteps.nil))
            · rcases hrest with h6 | hrest
              · -- answer of the outside
                obtain ⟨c, m, he, hc01, hlab, hpay⟩ := h6
                subst he
                have hstartedc : s0.ref.started c = true := by
                  cases hstep with
                  | env hout => exact hout.1
                have hstartedc' : u'.ref.started c = true := by
                  rcases hc01 with rfl | rfl
                  · exact hu'.1.1
                  · rw [← hstartedEq]; exact hstartedc
                have hout' : OutsideStep (Decl.ofText p_spawnjoin) h' h'.confined
                    h'.faults h'.crashes u'.ref (.recv c m) :=
                  ⟨hstartedc', by rw [hlab]; exact (pSpawnJoin_declAt.2.1 m.qid).symm, hpay⟩
                obtain ⟨v1', hstep1'⟩ : ∃ v', CStep (elaborateText p_spawnjoin)
                    (Decl.ofText p_spawnjoin) h' u' (some (.env (.recv c m))) v' :=
                  ⟨_, CStep.env hout'⟩
                have hinv1' : SjInv v1' := (cstep_sj_class hf' hc' hu' hstep1').1
                have hpres1 : v0.ref.started 1 = s0.ref.started 1 ∧
                    v0.ref.ended 1 = s0.ref.ended 1 := by
                  cases hstep with
                  | env _ => exact ⟨rfl, rfl⟩
                have hpres1' : v1'.ref.started 1 = u'.ref.started 1 ∧
                    v1'.ref.ended 1 = u'.ref.ended 1 := by
                  cases hstep1' with
                  | env _ => exact ⟨rfl, rfl⟩
                have hpcEq1 : (v0.ctl 0).pc = (v1'.ctl 0).pc := by
                  have hp1 := sj_pc_preserved_zero hf hc hu hstep
                    (fun _ _ _ _ _ _ heq => by cases heq) (fun heq => by cases heq)
                  have hp1' := sj_pc_preserved_zero hf' hc' hu' hstep1'
                    (fun _ _ _ _ _ _ heq => by cases heq) (fun heq => by cases heq)
                  rw [hp1, hp1', hpcEq]
                obtain ⟨es'', v', hr', hinv', hpcEq', hstartedEq', hendedEq', hcorr⟩ :=
                  ih hinvv hinv1' hpcEq1 (by rw [hpres1.1, hpres1'.1, hstartedEq])
                    (by rw [hpres1.2, hpres1'.2, hendedEq])
                refine ⟨some (.env (.recv c m)) :: es'', v',
                  ReachesBy.cons _ hstep1' hr', hinv', hpcEq', hstartedEq', hendedEq', ?_⟩
                have hseg' : emitted CEv.emit (some (.env (.recv c m)) :: es'') =
                    CEv.emit (some (.env (.recv c m))) ++ emitted CEv.emit es'' := by
                  simp only [emitted, List.flatMap_cons]
                rw [hseg, hseg']
                apply SjCorrSteps.append _ hcorr
                simp only [CEv.emit]
                exact SjCorrSteps.keep (Or.inl rfl) SjCorrSteps.nil
              · rcases hrest with h7 | hrest
                · -- crash of the outside
                  subst h7
                  have hcrashh : h.crashes = true := by
                    cases hstep with
                    | env hout => exact hout
                  have hout' : OutsideStep (Decl.ofText p_spawnjoin) h' h'.confined
                      h'.faults h'.crashes u'.ref .crash :=
                    by rw [← hcrashEq]; exact hcrashh
                  obtain ⟨v1', hstep1'⟩ : ∃ v', CStep (elaborateText p_spawnjoin)
                      (Decl.ofText p_spawnjoin) h' u' (some (.env .crash)) v' :=
                    ⟨_, CStep.env hout'⟩
                  have hinv1' : SjInv v1' := (cstep_sj_class hf' hc' hu' hstep1').1
                  have hpcv : (v0.ctl 0).pc = 4 := by
                    cases hstep with
                    | env _ =>
                      simp only [afterOutside, Ctl.init, pSpawnJoin_entry_all,
                        show ¬ ((0 : Nat) = 1) by omega, ↓reduceIte]
                  have hpcv' : (v1'.ctl 0).pc = 4 := by
                    cases hstep1' with
                    | env _ =>
                      simp only [afterOutside, Ctl.init, pSpawnJoin_entry_all,
                        show ¬ ((0 : Nat) = 1) by omega, ↓reduceIte]
                  obtain ⟨es'', v', hr', hinv', hpcEq', hstartedEq', hendedEq', hcorr⟩ :=
                    ih hinvv hinv1' (by rw [hpcv, hpcv'])
                      (by cases hstep with | env _ =>
                        cases hstep1' with | env _ => rfl)
                      (by cases hstep with | env _ =>
                        cases hstep1' with | env _ => rfl)
                  refine ⟨some (.env .crash) :: es'', v',
                    ReachesBy.cons _ hstep1' hr', hinv', hpcEq', hstartedEq', hendedEq', ?_⟩
                  have hseg' : emitted CEv.emit (some (.env .crash) :: es'') =
                      CEv.emit (some (.env .crash)) ++ emitted CEv.emit es'' := by
                    simp only [emitted, List.flatMap_cons]
                  rw [hseg, hseg']
                  apply SjCorrSteps.append _ hcorr
                  simp only [CEv.emit]
                  exact SjCorrSteps.keep (Or.inl rfl) SjCorrSteps.nil
                · rcases hrest with h8 | hrest
                  · -- write-back of the outside: dropped
                    obtain ⟨l, he⟩ := h8
                    subst he
                    have hpres1 : v0.ref.started 1 = s0.ref.started 1 ∧
                        v0.ref.ended 1 = s0.ref.ended 1 := by
                      cases hstep with
                      | env _ => exact ⟨rfl, rfl⟩
                    have hpcEq1 : (v0.ctl 0).pc = (u'.ctl 0).pc := by
                      have hp1 := sj_pc_preserved_zero hf hc hu hstep
                        (fun _ _ _ _ _ _ heq => by cases heq) (fun heq => by cases heq)
                      rw [hp1, hpcEq]
                    obtain ⟨es'', v', hr', hinv', hpcEq', hstartedEq', hendedEq', hcorr⟩ :=
                      ih hinvv hu' hpcEq1 (by rw [hpres1.1, hstartedEq])
                        (by rw [hpres1.2, hendedEq])
                    refine ⟨es'', v', hr', hinv', hpcEq', hstartedEq', hendedEq', ?_⟩
                    rw [hseg]
                    simp only [CEv.emit]
                    exact SjCorrSteps.append
                      (SjCorrSteps.drop (Or.inr (Or.inr ⟨l, rfl⟩)) SjCorrSteps.nil) hcorr
                  · rcases hrest with h9 | h10
                    · -- transient run: dropped
                      obtain ⟨c, pc, n, cell, w, sc, ds, he, -⟩ := h9
                      subst he
                      have hpres1 : v0.ref.started 1 = s0.ref.started 1 ∧
                          v0.ref.ended 1 = s0.ref.ended 1 := by
                        cases hstep with
                        | spec _ _ _ _ _ _ _ => exact ⟨rfl, rfl⟩
                      have hpcEq1 : (v0.ctl 0).pc = (u'.ctl 0).pc := by
                        have hp1 := sj_pc_preserved_zero hf hc hu hstep
                          (fun _ _ _ _ _ _ heq => by cases heq) (fun heq => by cases heq)
                        rw [hp1, hpcEq]
                      obtain ⟨es'', v', hr', hinv', hpcEq', hstartedEq', hendedEq', hcorr⟩ :=
                        ih hinvv hu' hpcEq1 (by rw [hpres1.1, hstartedEq])
                          (by rw [hpres1.2, hendedEq])
                      refine ⟨es'', v', hr', hinv', hpcEq', hstartedEq', hendedEq', ?_⟩
                      rw [hseg]
                      simp only [CEv.emit]
                      exact SjCorrSteps.append
                        (SjCorrSteps.drop (Or.inl ⟨c, pc, n, cell, w, sc, ds, rfl⟩)
                          SjCorrSteps.nil) hcorr
                    · -- noise: dropped
                      obtain ⟨cell, w, he⟩ := h10
                      subst he
                      have hpres1 : v0.ref.started 1 = s0.ref.started 1 ∧
                          v0.ref.ended 1 = s0.ref.ended 1 := by
                        cases hstep with
                        | noise _ => exact ⟨rfl, rfl⟩
                      have hpcEq1 : (v0.ctl 0).pc = (u'.ctl 0).pc := by
                        have hp1 := sj_pc_preserved_zero hf hc hu hstep
                          (fun _ _ _ _ _ _ heq => by cases heq) (fun heq => by cases heq)
                        rw [hp1, hpcEq]
                      obtain ⟨es'', v', hr', hinv', hpcEq', hstartedEq', hendedEq', hcorr⟩ :=
                        ih hinvv hu' hpcEq1 (by rw [hpres1.1, hstartedEq])
                          (by rw [hpres1.2, hendedEq])
                      refine ⟨es'', v', hr', hinv', hpcEq', hstartedEq', hendedEq', ?_⟩
                      rw [hseg]
                      simp only [CEv.emit]
                      exact SjCorrSteps.append
                        (SjCorrSteps.drop (Or.inr (Or.inl ⟨cell, w, rfl⟩))
                          SjCorrSteps.nil) hcorr

/-- Portability over A at `p_spawnjoin`: every run of A under a hardware choice satisfying
    its rows replays under every other such choice agreeing on the rows named in the goal
    conjunct, with the same threads untimed. -/
theorem k3m1_spawnjoin_portableA {M : CodeModel} (hE : M.elaborate = elaborateText) {h h' : Hw}
    (hrows : M.rowsHold p_spawnjoin h) (hrows' : M.rowsHold p_spawnjoin h')
    (_hconf : h.confined = h'.confined) (_hhash : h.hash = h'.hash) (_hmac : h.mac = h'.mac)
    (_hkey : h.keyOf = h'.keyOf) (_hfaults : h.faults = h'.faults)
    (_hcpu : h.cpuFaults = h'.cpuFaults) (hcrashEq : h.crashes = h'.crashes)
    (_hpage : h.pageWords = h'.pageWords) (_hclock : Code.ClockFree (M.code p_spawnjoin)) :
    ∀ x, M.execsA p_spawnjoin h x → ∃ y, M.execsA p_spawnjoin h' y ∧
      SameThreads Ev.untimed x y := by
  obtain ⟨hf, hc⟩ := pSpawnJoin_rowsHold_faultfree hE hrows
  obtain ⟨hf', hc'⟩ := pSpawnJoin_rowsHold_faultfree hE hrows'
  intro x hx
  obtain ⟨es, u, hr, hxeq⟩ := hx
  have hallowed := (sj_a_class_of hE hrows hr).2.2
  rw [sj_step_of hE, sj_init_of hE] at hr
  obtain ⟨es', u', hr', -, -, -, -, hcorr⟩ :=
    replay_sj hf hc hf' hc' hcrashEq hr sjInv_init sjInv_init rfl rfl rfl
  rw [← sj_step_of hE, ← sj_init_of hE] at hr'
  refine ⟨Execution.ofList (AB.readRun (M.start p_spawnjoin) [] (emitted CEv.emit es'))
    (M.initDom p_spawnjoin) (durableOfText p_spawnjoin), ⟨es', u', hr', rfl⟩, ?_⟩
  intro c es0
  rw [hxeq, threadIs_ofList_iff, threadIs_ofList_iff,
    threadSurv_corr_sj hcorr (M.start p_spawnjoin) (M.start p_spawnjoin) c hallowed
      (sj_a_class_of hE hrows' hr').2.2]

end Gabbro.Core.Goal.M1
