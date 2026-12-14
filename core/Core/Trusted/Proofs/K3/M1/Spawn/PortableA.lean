module

public import Core.Trusted.Proofs.K3.M1.Spawn.Progresses
public import Core.Trusted.Proofs.K3.A.PortableA
public import Core.Trusted.Proofs.K3.A.ReplayA

@[expose] public section

namespace Gabbro.Core.Goal.M1

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Portability over machine A at `p_spawnjoin` (assignment K3-W6): every run of A under one
  hardware choice satisfying its rows replays under every other such choice agreeing on the
  rows named in the goal conjunct (on crashes in particular, which `p_spawnjoin` reads), with
  the same threads untimed. The replay keeps the acting steps (their ticks and touches ride
  along with the new durations and touches), answers and crashes, and drops transient runs,
  noise and write-backs; the address of context `0` and the started and ended flags of
  context `1` agree throughout.
-/

/-- A reference step a replay of `p_spawnjoin` drops: a transient run of any context, noise,
    or a write-back. -/
def SjDropStep (r : Step) : Prop :=
  (∃ c pc n cell w sc ds, r = .spec c pc n cell w sc ds) ∨ (∃ cell w, r = .noise cell w) ∨
    ∃ l, r = .writeBack l

/-- Correspondence of the steps of a replayed run of `p_spawnjoin`: dropped steps are gone,
    kept steps are kept (ticks up to duration, touches up to cell and value). -/
inductive SjCorrSteps : List Step → List Step → Prop where
  | nil : SjCorrSteps [] []
  | drop {r : Step} {rs rs' : List Step} (hd : SjDropStep r) (h : SjCorrSteps rs rs') :
      SjCorrSteps (r :: rs) rs'
  | keep {r r' : Step} {rs rs' : List Step} (hk : KeepStep r r') (h : SjCorrSteps rs rs') :
      SjCorrSteps (r :: rs) (r' :: rs')

/-- Correspondence appends. -/
theorem SjCorrSteps.append {rs1 rs2 rs1' rs2' : List Step}
    (h1 : SjCorrSteps rs1 rs1') (h2 : SjCorrSteps rs2 rs2') :
    SjCorrSteps (rs1 ++ rs2) (rs1' ++ rs2') := by
  induction h1 with
  | nil => exact h2
  | drop hd _ ih => exact SjCorrSteps.drop hd ih
  | keep hk _ ih => exact SjCorrSteps.keep hk ih

/-- Reading a dropped step of `p_spawnjoin` survives nowhere. -/
theorem threadSurv_readStep_drop_sj {r : Step} (hr : SjDropStep r)
    {σ : State} {evs : List Ev} {c : Ctx} :
    threadSurvEvs [AB.readStep σ evs r] c = [] := by
  have hnone : ∀ e : Ev, e.timing = true ∨ e.ofHw = true → threadSurvEv c e = none := by
    intro e hbad
    show threadSurvEv c e = none
    by_cases htim : e.timing = true
    · simp only [threadSurvEv, htim, Bool.true_eq_false, and_false, ↓reduceIte, ite_false]
    · have hof : e.ofHw = true := hbad.resolve_left htim
      simp only [threadSurvEv, hof, Bool.true_eq_false, false_and, and_false, ↓reduceIte,
        ite_false]
  rcases hr with ⟨c0, pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩
  · simp only [threadSurvEvs,
      hnone (AB.readStep σ evs (.spec c0 pc n cell w sc ds)) (Or.inl rfl),
      List.filterMap_cons, List.filterMap_nil, Option.toList_none, List.nil_append]
  · simp only [threadSurvEvs, hnone (AB.readStep σ evs (.noise cell w)) (Or.inr rfl),
      List.filterMap_cons, List.filterMap_nil, Option.toList_none, List.nil_append]
  · simp only [threadSurvEvs, hnone (AB.readStep σ evs (.writeBack l)) (Or.inr rfl),
      List.filterMap_cons, List.filterMap_nil, Option.toList_none, List.nil_append]

/-- Corresponding runs of `p_spawnjoin` read the same surviving events in every thread. -/
theorem threadSurv_corr_sj {rs rs' : List Step} (hcorr : SjCorrSteps rs rs') :
    ∀ (σ σ' : State) (c : Ctx), (∀ st ∈ rs, SjAllowedStep st) →
      (∀ st ∈ rs', SjAllowedStep st) →
      threadSurvEvs (AB.readRun σ [] rs) c = threadSurvEvs (AB.readRun σ' [] rs') c := by
  induction hcorr with
  | nil =>
    intro σ σ' c _ _
    rfl
  | drop hd _ ih =>
    rename_i r rs0 rs0' hcorr0
    intro σ σ' c hallow0 hallow0'
    have htail : ∀ st ∈ rs0, SjAllowedStep st :=
      fun st hst => hallow0 st (List.mem_cons_of_mem _ hst)
    have h1 : AB.readRun σ [] (r :: rs0) =
        [AB.readStep σ [] r] ++ AB.readRun (r.apply σ) [] rs0 := by
      simp only [AB.readRun, List.nil_append]
      exact sj_readRun_append_allowed htail
    rw [h1, threadSurvEvs_append, threadSurv_readStep_drop_sj hd, List.nil_append]
    exact ih (r.apply σ) σ' c htail hallow0'
  | keep hk _ ih =>
    rename_i r r' rs0 rs0' hcorr0
    intro σ σ' c hallow0 hallow0'
    have htail : ∀ st ∈ rs0, SjAllowedStep st :=
      fun st hst => hallow0 st (List.mem_cons_of_mem _ hst)
    have htail' : ∀ st ∈ rs0', SjAllowedStep st :=
      fun st hst => hallow0' st (List.mem_cons_of_mem _ hst)
    have hhead : SjAllowedStep r := hallow0 r List.mem_cons_self
    have h1 : AB.readRun σ [] (r :: rs0) =
        [AB.readStep σ [] r] ++ AB.readRun (r.apply σ) [] rs0 := by
      simp only [AB.readRun, List.nil_append]
      exact sj_readRun_append_allowed htail
    have h1' : AB.readRun σ' [] (r' :: rs0') =
        [AB.readStep σ' [] r'] ++ AB.readRun (r'.apply σ') [] rs0' := by
      simp only [AB.readRun, List.nil_append]
      exact sj_readRun_append_allowed htail'
    have hsurvHead : threadSurvEvs [AB.readStep σ [] r] c =
        threadSurvEvs [AB.readStep σ' [] r'] c := by
      rcases hk with rfl | ⟨c0, d, d', rd, rfl, rfl⟩ | ⟨c0, x, y, x', y', rfl, rfl⟩
      · rw [sj_readStep_eq_of_allowed hhead σ σ' [] []]
      · exact threadSurv_readStep_tick
      · rw [threadSurv_readStep_touch, threadSurv_readStep_touch]
    rw [h1, h1', threadSurvEvs_append, threadSurvEvs_append, hsurvHead,
      ih (r.apply σ) (r'.apply σ') c htail htail']

/-- The startedness of context `1` of invariant states is read off the shared address of
    context `0`. -/
theorem sj_started1_eq_of_pc_eq {s s' : CSys} (hs : SjInv s) (hs' : SjInv s')
    (hpc : (s.ctl 0).pc = (s'.ctl 0).pc) :
    s.ref.started 1 = s'.ref.started 1 := by
  by_cases hsmall : (s.ctl 0).pc = 1 ∨ (s.ctl 0).pc = 2 ∨ (s.ctl 0).pc = 3
  · rw [hs.2.2.1 hsmall, hs'.2.2.1 (by rw [← hpc]; exact hsmall)]
  · have hmem := hs.2.1
    rw [hs.2.2.2.2.1 (by omega), hs'.2.2.2.2.1 (by omega)]

/-- A control-only acting step of context `0` keeps the endedness of context `1`. -/
theorem sj_act_none_ended {h : Hw} {u v : CSys} {d cell w : Nat} {rd : Bool}
    (hs : CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h u
      (some (.act 0 none false d cell w rd)) v) :
    v.ref.ended 1 = u.ref.ended 1 := by
  cases hs with
  | act _ _ _ _ _ hexec =>
    cases hexec <;> rfl

/-- After a send step of context `0` the address is the next one and context `1` is as ended
    as before. -/
theorem sj_act_send_pc_ended {h : Hw} {u v : CSys} {d cell w : Nat} {rd : Bool}
    (hu : SjInv u)
    (hs : CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h u
      (some (.act 0 (some (.send 0 ⟨1, 0, 1⟩ 0 false none)) true d cell w rd)) v) :
    (v.ctl 0).pc = (u.ctl 0).pc + 1 ∧ v.ref.ended 1 = u.ref.ended 1 := by
  cases hs with
  | act _ _ _ _ hinstr hexec =>
    obtain ⟨-, -, -, -, -, -, -, -, hctl0⟩ := hu.2.2.2.2.2.2.2 0 0
    have haj := ctl_atJoin_fields hctl0 (elaborateText p_spawnjoin)
    obtain (⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ |
      ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩) :=
      pSpawnJoin_instr_cases _ _ hinstr
    · cases hexec
    · cases hexec
      refine ⟨?_, rfl⟩
      simp only [upd, ↓reduceIte]
      show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).pc + 1 = (u.ctl 0).pc + 1
      rw [haj.1]
    · cases hexec
    · cases hexec
      refine ⟨?_, rfl⟩
      simp only [upd, ↓reduceIte]
      show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).pc + 1 = (u.ctl 0).pc + 1
      rw [haj.1]
    · cases hexec
    · cases hexec
      refine ⟨?_, rfl⟩
      simp only [upd, ↓reduceIte]
      show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).pc + 1 = (u.ctl 0).pc + 1
      rw [haj.1]
    · cases hexec
    · cases hexec
    · cases hexec
      refine ⟨?_, rfl⟩
      simp only [upd, ↓reduceIte]
      show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).pc + 1 = (u.ctl 0).pc + 1
      rw [haj.1]
    · cases hexec

/-- After a spawn step of context `0` the address is `4` and context `1` is as ended as
    before. -/
theorem sj_act_spawn_pc_ended {h : Hw} {u v : CSys} {d cell w : Nat} {rd : Bool}
    (hu : SjInv u)
    (hs : CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h u
      (some (.act 0 (some (.spawn 0 1 0)) true d cell w rd)) v) :
    (v.ctl 0).pc = 4 ∧ v.ref.ended 1 = u.ref.ended 1 := by
  cases hs with
  | act _ _ _ _ hinstr hexec =>
    obtain ⟨-, -, -, -, -, -, -, -, hctl0⟩ := hu.2.2.2.2.2.2.2 0 0
    have haj := ctl_atJoin_fields hctl0 (elaborateText p_spawnjoin)
    obtain (⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ |
      ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩) :=
      pSpawnJoin_instr_cases _ _ hinstr
    · cases hexec
    · cases hexec
    · cases hexec
      refine ⟨?_, rfl⟩
      simp only [upd, ↓reduceIte]
      show ((u.ctl 0).atJoin (elaborateText p_spawnjoin)).pc + 1 = 4
      rw [haj.1, hpc']
    · cases hexec
    · cases hexec
    · cases hexec
    · cases hexec
    · cases hexec
    · cases hexec
    · cases hexec

/-- After the ending step of context `1` the address of context `0` is unchanged and context
    `1` has ended. -/
theorem sj_act_stop_pc_ended {h : Hw} {u v : CSys} {d cell w : Nat} {rd : Bool}
    (hu : SjInv u)
    (hs : CStep (elaborateText p_spawnjoin) (Decl.ofText p_spawnjoin) h u
      (some (.act 1 (some (.endCtx 1)) true d cell w rd)) v) :
    (v.ctl 0).pc = (u.ctl 0).pc ∧ v.ref.ended 1 = true := by
  cases hs with
  | act _ _ _ _ hinstr hexec =>
    obtain (⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ |
      ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩ | ⟨hpc', rfl⟩) :=
      pSpawnJoin_instr_cases _ _ hinstr
    · cases hexec
    · cases hexec
    · cases hexec
    · cases hexec
    · cases hexec
    · cases hexec
    · cases hexec
    · cases hexec
      refine ⟨?_, ?_⟩
      · simp only [upd, show ¬ ((0 : Ctx) = 1) from Nat.zero_ne_one, ↓reduceIte]
      · show upd u.ref.ended 1 true 1 = true
        rw [updAtSelf]
    · cases hexec
    · cases hexec

/-- Replay of a run of `p_spawnjoin` across hardware agreeing on crashes: the acting steps,
    answers and crashes are kept under the new choice, transient runs, noise and write-backs
    are dropped, and the address of context `0` and the started and ended flags of context
    `1` agree throughout. -/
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
      rw [he] at hstep
      rcases hpc with hpc1 | hpc1
      · have hpcval : (v0.ctl 0).pc = 2 := sj_act_const_pc hf hc hu hstep hpc1
        have hendedv : v0.ref.ended 1 = u0.ref.ended 1 := sj_act_none_ended hstep
        have hpc'0 : (u'.ctl 0).pc = 1 := by rw [← hpcEq]; exact hpc1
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
        · have hpcval : (v0.ctl 0).pc = 9 := sj_act_jump_pc hf hc hu hstep (Or.inl hpc1)
          have hendedv : v0.ref.ended 1 = u0.ref.ended 1 := sj_act_none_ended hstep
          have hpc'0 : (u'.ctl 0).pc = 7 ∨ (u'.ctl 0).pc = 10 := by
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
        · have hpcval : (v0.ctl 0).pc = 9 := sj_act_jump_pc hf hc hu hstep (Or.inr hpc1)
          have hpc'0 : (u'.ctl 0).pc = 7 ∨ (u'.ctl 0).pc = 10 := by
            rw [← hpcEq]; exact Or.inr hpc1
          obtain ⟨d', cell', w', v1', hstep1', hinv1', hpc1'⟩ :=
            jump_step_sj hf' hc' hu' hpc'0
          obtain ⟨es'', v', hr', hinv', hpcEq', hstartedEq', hendedEq', hcorr⟩ :=
            ih hinvv hinv1' (by rw [hpcval, hpc1'])
              (sj_started1_eq_of_pc_eq hinvv hinv1' (by rw [hpcval, hpc1']))
              (by rw [hinvv.2.2.2.1 (Or.inr (Or.inr (Or.inr hpcval))),
                hinv1'.2.2.2.1 (Or.inr (Or.inr (Or.inr hpc1')))])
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
        rw [he] at hstep
        obtain ⟨hpcval, hendedv⟩ := sj_act_send_pc_ended hu hstep
        have hpc'0 : (u'.ctl 0).pc = 2 ∨ (u'.ctl 0).pc = 4 ∨ (u'.ctl 0).pc = 6 ∨
            (u'.ctl 0).pc = 9 := by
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
          rw [he] at hstep
          obtain ⟨hpcval, hendedv⟩ := sj_act_spawn_pc_ended hu hstep
          have hpc'0 : (u'.ctl 0).pc = 3 := by rw [← hpcEq]; exact hpc3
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
            rw [he] at hstep
            have hpcval : (v0.ctl 0).pc = 6 := sj_act_join_pc hf hc hu hstep
            have hpc'0 : (u'.ctl 0).pc = 5 := by rw [← hpcEq]; exact hpc5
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
              obtain ⟨d, cell, w, he, -⟩ := h5
              rw [he] at hstep
              obtain ⟨hpcval0, hendedv⟩ := sj_act_stop_pc_ended hu hstep
              have hst1 : u0.ref.started 1 = true := by
                cases hstep with
                | act _ _ hs _ _ _ => exact hs
              have hend1 : u0.ref.ended 1 = false := by
                cases hstep with
                | act _ _ _ he _ _ => exact he
              have hst1' : u'.ref.started 1 = true := by
                rw [← hstartedEq]; exact hst1
              have hend1' : u'.ref.ended 1 = false := by
                rw [← hendedEq]; exact hend1
              obtain ⟨d', cell', w', v1', hstep1', hinv1', -, hended1'', hctl01'⟩ :=
                stop_step_sj hf' hc' hu' hst1' hend1'
              have hpcval1' : (v1'.ctl 0).pc = (u'.ctl 0).pc := by
                rw [hctl01']
              obtain ⟨es'', v', hr', hinv', hpcEq', hstartedEq', hendedEq', hcorr⟩ :=
                ih hinvv hinv1' (by rw [hpcval0, hpcval1', ← hpcEq])
                  (sj_started1_eq_of_pc_eq hinvv hinv1' (by rw [hpcval0, hpcval1', ← hpcEq]))
                  (by rw [hendedv, hended1''])
              refine ⟨some (.act 1 (some (.endCtx 1)) true d' cell' w' false) :: es'', v',
                ReachesBy.cons _ hstep1' hr', hinv', hpcEq', hstartedEq', hendedEq', ?_⟩
              have hseg' : emitted CEv.emit
                  (some (.act 1 (some (.endCtx 1)) true d' cell' w' false) :: es'') =
                  CEv.emit (some (.act 1 (some (.endCtx 1)) true d' cell' w' false)) ++
                    emitted CEv.emit es'' := by
                simp only [emitted, List.flatMap_cons]
              rw [hseg, hseg']
              apply SjCorrSteps.append _ hcorr
              simp only [CEv.emit, Option.toList_some]
              exact SjCorrSteps.keep (Or.inl rfl)
                (SjCorrSteps.keep (Or.inr (Or.inl ⟨1, d, d', false, rfl, rfl⟩))
                  (SjCorrSteps.keep (Or.inr (Or.inr ⟨1, cell, w, cell', w', rfl, rfl⟩))
                    SjCorrSteps.nil))
            · rcases hrest with h6 | hrest
              · -- answer of the outside
                obtain ⟨c, m, he, hc01, hlab, hpay⟩ := h6
                rw [he] at hstep
                have hstartedc : u0.ref.started c = true := by
                  cases hstep with
                  | env _ hout => exact hout.1
                have hstartedc' : u'.ref.started c = true := by
                  rcases hc01 with rfl | rfl
                  · exact hu'.1.1
                  · rw [← hstartedEq]; exact hstartedc
                have hout' : OutsideStep (Decl.ofText p_spawnjoin) h' h'.confined
                    h'.faults h'.crashes u'.ref (.recv c m) :=
                  ⟨hstartedc', by rw [hlab]; exact (pSpawnJoin_declAt.2.1 m.qid).symm, hpay⟩
                obtain ⟨v1', hstep1'⟩ : ∃ v', CStep (elaborateText p_spawnjoin)
                    (Decl.ofText p_spawnjoin) h' u' (some (.env (.recv c m))) v' :=
                  ⟨_, CStep.env (Or.inr (Or.inr ⟨c, m, rfl⟩)) hout'⟩
                have hinv1' : SjInv v1' := (cstep_sj_class hf' hc' hu' hstep1').1
                have hpres1 : v0.ref.started 1 = u0.ref.started 1 ∧
                    v0.ref.ended 1 = u0.ref.ended 1 := by
                  cases hstep with
                  | env _ _ => exact ⟨rfl, rfl⟩
                have hpres1' : v1'.ref.started 1 = u'.ref.started 1 ∧
                    v1'.ref.ended 1 = u'.ref.ended 1 := by
                  cases hstep1' with
                  | env _ _ => exact ⟨rfl, rfl⟩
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
                  rw [h7] at hstep
                  have hcrashh : h.crashes = true := by
                    cases hstep with
                    | env _ hout => exact hout
                  have hout' : OutsideStep (Decl.ofText p_spawnjoin) h' h'.confined
                      h'.faults h'.crashes u'.ref .crash :=
                    by rw [← hcrashEq]; exact hcrashh
                  obtain ⟨v1', hstep1'⟩ : ∃ v', CStep (elaborateText p_spawnjoin)
                      (Decl.ofText p_spawnjoin) h' u' (some (.env .crash)) v' :=
                    ⟨_, CStep.env (Or.inr (Or.inl rfl)) hout'⟩
                  have hinv1' : SjInv v1' := (cstep_sj_class hf' hc' hu' hstep1').1
                  have hpcv : (v0.ctl 0).pc = 1 := by
                    cases hstep with
                    | env _ _ =>
                      simp only [afterOutside, Ctl.init, pSpawnJoin_entry_all,
                        show ¬ ((0 : Nat) = 1) by omega, ↓reduceIte]
                  have hpcv' : (v1'.ctl 0).pc = 1 := by
                    cases hstep1' with
                    | env _ _ =>
                      simp only [afterOutside, Ctl.init, pSpawnJoin_entry_all,
                        show ¬ ((0 : Nat) = 1) by omega, ↓reduceIte]
                  obtain ⟨es'', v', hr', hinv', hpcEq', hstartedEq', hendedEq', hcorr⟩ :=
                    ih hinvv hinv1' (by rw [hpcv, hpcv'])
                      (by cases hstep with | env _ _ =>
                        cases hstep1' with | env _ _ => rfl)
                      (by cases hstep with | env _ _ =>
                        cases hstep1' with | env _ _ => rfl)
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
                    rw [he] at hstep
                    have hpres1 : v0.ref.started 1 = u0.ref.started 1 ∧
                        v0.ref.ended 1 = u0.ref.ended 1 := by
                      cases hstep with
                      | env _ _ => exact ⟨rfl, rfl⟩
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
                      rw [he] at hstep
                      have hpres1 : v0.ref.started 1 = u0.ref.started 1 ∧
                          v0.ref.ended 1 = u0.ref.ended 1 := by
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
                      rw [he] at hstep
                      have hpres1 : v0.ref.started 1 = u0.ref.started 1 ∧
                          v0.ref.ended 1 = u0.ref.ended 1 := by
                        cases hstep with
                        | noise _ _ => exact ⟨rfl, rfl⟩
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
