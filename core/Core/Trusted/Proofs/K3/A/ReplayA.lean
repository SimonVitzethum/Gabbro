module

public import Core.Trusted.Proofs.K3.A.PortableA

@[expose] public section

namespace Gabbro.Core.Goal

open Gabbro.Core.Ref
open Gabbro.Core.Axiomatic

/-!
  Portability of machine A for `p0` (assignment K3-A5a): a run under one hardware choice
  replays under another (the rows of `p0` give fault-free hardware on both, and the choices
  agree on crashes) by keeping the send, jump, receive and crash steps -- with the new
  choice's durations -- and dropping the transient runs, noise and write-backs. The kept
  steps read the same untimed in every thread: their `readStep` is independent of the state
  and of the events read so far (the send authorises by nothing), and a tick reads untimed
  whatever its duration.
-/

/-- The send step lands at address `1`. -/
theorem act_send_pc_p0 {h : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    {u v : CSys} (hu : P0Inv u) {d cell w : Nat} {rd : Bool}
    (hs : CStep (M0.code p0) (M0.decl p0) h u
      (some (.act 0 (some (.send 0 ⟨0, 0, 0⟩ 0 false none)) true d cell w rd)) v)
    (hpc : (u.ctl 0).pc = 4) :
    (v.ctl 0).pc = 5 := by
  obtain ⟨-, -, -, -, -, -, -, -, hctl0⟩ := hu.2.2.2 0 0
  have haj := ctl_atJoin_fields hctl0 (M0.code p0)
  obtain ⟨r, vv, d', cell', w', rd', hs', heq⟩ : ∃ (r : Option Step) (vv : Bool) (d' cell' w' : Nat) (rd' : Bool),
      CStep (M0.code p0) (M0.decl p0) h u (some (CEv.act 0 r vv d' cell' w' rd')) v ∧
        (some (CEv.act 0 r vv d' cell' w' rd')) =
          some (CEv.act 0 (some (.send 0 ⟨0, 0, 0⟩ 0 false none)) true d cell w rd) :=
    ⟨_, _, d, cell, w, rd, hs, rfl⟩
  cases hs' with
  | act hfin hout hstarted hended hinstr hexec =>
    obtain (⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩) := p0_code_instr_cases _ _ hinstr
    · cases hexec
      simp only [Option.some.injEq, CEv.act.injEq] at heq
      obtain ⟨-, hr, -, -, -, -, -⟩ := heq
      cases hr
    · cases hexec
      simp only [upd, ↓reduceIte]
      show ((u.ctl 0).atJoin (M0.code p0)).pc + 1 = 5
      rw [haj.1, hpc]
    · cases hexec
      simp only [Option.some.injEq, CEv.act.injEq] at heq
      obtain ⟨-, hr, -, -, -, -, -⟩ := heq
      cases hr

/-- A reference step a replay drops: a transient run, noise, or a write-back. -/
def DropStep (r : Step) : Prop :=
  (∃ pc n cell w sc ds, r = .spec 0 pc n cell w sc ds) ∨ (∃ cell w, r = .noise cell w) ∨
    ∃ l, r = .writeBack l

/-- A reference step a replay keeps: the same step, or a tick of the same context (its
    duration is the new choice's). -/
def KeepStep (r r' : Step) : Prop :=
  r = r' ∨ (∃ c d d' _rd, r = .tick c d _rd ∧ r' = .tick c d' _rd) ∨
    ∃ c x y x' y', r = .touch c x y ∧ r' = .touch c x' y'

/-- The steps of a replayed run correspond to the steps of the original: dropped steps are
    gone, kept steps are kept (ticks up to duration). -/
inductive CorrSteps : List Step → List Step → Prop where
  | nil : CorrSteps [] []
  | drop {r : Step} {rs rs' : List Step} (hd : DropStep r) (h : CorrSteps rs rs') :
      CorrSteps (r :: rs) rs'
  | keep {r r' : Step} {rs rs' : List Step} (hk : KeepStep r r') (h : CorrSteps rs rs') :
      CorrSteps (r :: rs) (r' :: rs')

/-- Correspondence appends. -/
theorem CorrSteps.append {rs1 rs2 rs1' rs2' : List Step}
    (h1 : CorrSteps rs1 rs1') (h2 : CorrSteps rs2 rs2') :
    CorrSteps (rs1 ++ rs2) (rs1' ++ rs2') := by
  induction h1 with
  | nil => exact h2
  | drop hd _ ih => exact CorrSteps.drop hd ih
  | keep hk _ ih => exact CorrSteps.keep hk ih

/-- Reading an allowed step does not depend on the state or on the events read so far. -/
theorem readStep_eq_of_allowed {r : Step} (hr : AllowedStep r)
    (σ σ' : State) (evs evs' : List Ev) :
    AB.readStep σ evs r = AB.readStep σ' evs' r := by
  rcases hr with rfl | ⟨d, _rd, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨m, rfl, -, -⟩ | rfl | ⟨l, rfl⟩ |
    ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ <;> rfl

/-- Reading a run after events already read appends those events. -/
theorem readRun_append_allowed {σ : State} {acc : List Ev} {rs : List Step}
    (hallow : ∀ st ∈ rs, AllowedStep st) :
    AB.readRun σ acc rs = acc ++ AB.readRun σ [] rs := by
  induction rs generalizing σ acc with
  | nil =>
    simp only [AB.readRun, List.append_nil]
  | cons r rs ih =>
    have hr : AllowedStep r := hallow r List.mem_cons_self
    have htail : ∀ st ∈ rs, AllowedStep st :=
      fun st hst => hallow st (List.mem_cons_of_mem _ hst)
    calc AB.readRun σ acc (r :: rs) =
          AB.readRun (r.apply σ) (acc ++ [AB.readStep σ acc r]) rs := rfl
      _ = (acc ++ [AB.readStep σ acc r]) ++ AB.readRun (r.apply σ) [] rs := ih htail
      _ = acc ++ ([AB.readStep σ [] r] ++ AB.readRun (r.apply σ) [] rs) := by
          rw [readStep_eq_of_allowed hr σ σ acc [], List.append_assoc]
      _ = acc ++ AB.readRun σ [] (r :: rs) := by
          simp only [AB.readRun, List.nil_append]
          rw [show AB.readRun (r.apply σ) [AB.readStep σ [] r] rs =
            [AB.readStep σ [] r] ++ AB.readRun (r.apply σ) [] rs from ih htail]

/-- The surviving events of two concatenated lists concatenate. -/
theorem threadSurvEvs_append {l1 l2 : List Ev} {c : Ctx} :
    threadSurvEvs (l1 ++ l2) c = threadSurvEvs l1 c ++ threadSurvEvs l2 c :=
  List.filterMap_append

/-- Reading a tick survives untimed, whatever the duration. -/
theorem threadSurv_readStep_tick {c0 d d' : Nat} {rd : Bool} {σ σ' : State} {evs evs' : List Ev} {c : Ctx} :
    threadSurvEvs [AB.readStep σ evs (.tick c0 d rd)] c =
      threadSurvEvs [AB.readStep σ' evs' (.tick c0 d' rd)] c := by
  by_cases hc : c = c0
  · subst hc
    simp only [threadSurvEvs, threadSurvEv, AB.readStep, Ev.ctx, Ev.ofHw, Ev.timing, Ev.untimed,
      eq_self_iff_true, true_and, and_true, ↓reduceIte, List.filterMap_cons, List.filterMap_nil,
      Option.toList_some, List.append_nil, List.cons_append, List.nil_append]
  · have hc' : ¬ (c0 = c) := fun hh => hc hh.symm
    simp only [threadSurvEvs, threadSurvEv, AB.readStep, Ev.ctx, Ev.ofHw, Ev.timing, hc',
      Bool.false_eq_true, false_and, ↓reduceIte, List.filterMap_cons, List.filterMap_nil,
      Option.toList_none, List.nil_append]

/-- Reading a touch survives nowhere, whatever its cell and state. -/
theorem threadSurv_readStep_touch {c0 x y : Nat} {σ : State} {evs : List Ev} {c : Ctx} :
    threadSurvEvs [AB.readStep σ evs (.touch c0 x y)] c = [] := by
  simp only [threadSurvEvs, threadSurvEv, AB.readStep, Ev.timing, Bool.true_eq_false, and_false,
    ↓reduceIte, List.filterMap_cons, List.filterMap_nil, Option.toList_none, List.nil_append]

/-- Reading a dropped step survives nowhere. -/
theorem threadSurv_readStep_drop {r : Step} (hr : DropStep r)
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
  rcases hr with ⟨pc, n, cell, w, sc, ds, rfl⟩ | ⟨cell, w, rfl⟩ | ⟨l, rfl⟩
  · simp only [threadSurvEvs,
      hnone (AB.readStep σ evs (.spec 0 pc n cell w sc ds)) (Or.inl rfl),
      List.filterMap_cons, List.filterMap_nil, Option.toList_none, List.nil_append]
  · simp only [threadSurvEvs, hnone (AB.readStep σ evs (.noise cell w)) (Or.inr rfl),
      List.filterMap_cons, List.filterMap_nil, Option.toList_none, List.nil_append]
  · simp only [threadSurvEvs, hnone (AB.readStep σ evs (.writeBack l)) (Or.inr rfl),
      List.filterMap_cons, List.filterMap_nil, Option.toList_none, List.nil_append]

/-- Corresponding runs read the same surviving events in every thread. -/
theorem threadSurv_corr {rs rs' : List Step} (hcorr : CorrSteps rs rs') :
    ∀ (σ σ' : State) (c : Ctx), (∀ st ∈ rs, AllowedStep st) →
      (∀ st ∈ rs', AllowedStep st) →
      threadSurvEvs (AB.readRun σ [] rs) c = threadSurvEvs (AB.readRun σ' [] rs') c := by
  induction hcorr with
  | nil =>
    intro σ σ' c _ _
    rfl
  | drop hd _ ih =>
    rename_i r rs0 rs0' hcorr0
    intro σ σ' c hallow0 hallow0'
    have htail : ∀ st ∈ rs0, AllowedStep st :=
      fun st hst => hallow0 st (List.mem_cons_of_mem _ hst)
    have h1 : AB.readRun σ [] (r :: rs0) =
        [AB.readStep σ [] r] ++ AB.readRun (r.apply σ) [] rs0 := by
      simp only [AB.readRun, List.nil_append]
      exact readRun_append_allowed htail
    rw [h1, threadSurvEvs_append, threadSurv_readStep_drop hd, List.nil_append]
    exact ih (r.apply σ) σ' c htail hallow0'
  | keep hk _ ih =>
    rename_i r r' rs0 rs0' hcorr0
    intro σ σ' c hallow0 hallow0'
    have htail : ∀ st ∈ rs0, AllowedStep st :=
      fun st hst => hallow0 st (List.mem_cons_of_mem _ hst)
    have htail' : ∀ st ∈ rs0', AllowedStep st :=
      fun st hst => hallow0' st (List.mem_cons_of_mem _ hst)
    have hhead : AllowedStep r := hallow0 r List.mem_cons_self
    have h1 : AB.readRun σ [] (r :: rs0) =
        [AB.readStep σ [] r] ++ AB.readRun (r.apply σ) [] rs0 := by
      simp only [AB.readRun, List.nil_append]
      exact readRun_append_allowed htail
    have h1' : AB.readRun σ' [] (r' :: rs0') =
        [AB.readStep σ' [] r'] ++ AB.readRun (r'.apply σ') [] rs0' := by
      simp only [AB.readRun, List.nil_append]
      exact readRun_append_allowed htail'
    have hsurvHead : threadSurvEvs [AB.readStep σ [] r] c =
        threadSurvEvs [AB.readStep σ' [] r'] c := by
      rcases hk with rfl | ⟨c0, d, d', _rd, rfl, rfl⟩ | ⟨c0, x, y, x', y', rfl, rfl⟩
      · rw [readStep_eq_of_allowed hhead σ σ' [] []]
      · exact threadSurv_readStep_tick
      · rw [threadSurv_readStep_touch, threadSurv_readStep_touch]
    rw [h1, h1', threadSurvEvs_append, threadSurvEvs_append, hsurvHead,
      ih (r.apply σ) (r'.apply σ') c htail htail']

/-- Replay of a run of `p0` across hardware agreeing on crashes: the send, jump, receive and
    crash steps are kept under the new choice, transient runs, noise and write-backs are
    dropped, and the address of context `0` agrees throughout. -/
theorem replay_p0 {h h' : Hw} (hf : h.faults = false) (hc : h.cpuFaults = false)
    (hf' : h'.faults = false) (hc' : h'.cpuFaults = false) (hcrashEq : h.crashes = h'.crashes) :
    ∀ {u : CSys} {es : List (Option CEv)} {v : CSys},
      ReachesBy (CStep (M0.code p0) (M0.decl p0) h) u es v → P0Inv u →
      ∀ {u' : CSys}, P0Inv u' → (u.ctl 0).pc = (u'.ctl 0).pc →
        ∃ es' v', ReachesBy (CStep (M0.code p0) (M0.decl p0) h') u' es' v' ∧ P0Inv v' ∧
          (v.ctl 0).pc = (v'.ctl 0).pc ∧
          CorrSteps (emitted CEv.emit es) (emitted CEv.emit es') := by
  intro u es v hr
  induction hr with
  | refl s =>
    intro _ u' hu' hpc
    exact ⟨[], u', ReachesBy.refl u', hu', hpc, CorrSteps.nil⟩
  | cons e0 hstep hr ih =>
    rename_i s0 v0 u0 tr'
    intro hu u' hu' hpcEq
    obtain ⟨hinvv, hevform, -⟩ := cstep_p0_class hf hc hu hstep
    have hseg : emitted CEv.emit (e0 :: tr') =
        CEv.emit e0 ++ emitted CEv.emit tr' := by
      simp only [emitted, List.flatMap_cons]
    rcases hevform with ⟨d, cell, w, rfl, hpc0⟩ | ⟨d, cell, w, rfl, hpcC⟩ |
      ⟨d, cell, w, rfl, hpc1⟩ |
      ⟨m, rfl, hlab, hpay⟩ | rfl | ⟨l, rfl⟩ | ⟨pc, n, cell, w, sc, ds, rfl, -⟩ | ⟨cell, w, rfl⟩
    · have hpcval : (v0.ctl 0).pc = 5 := act_send_pc_p0 hf hc hu hstep hpc0
      have hpc'0 : (u'.ctl 0).pc = 4 := by
        rw [← hpcEq]
        exact hpc0
      obtain ⟨d', cell', w', v1', hstep1', hinv1', hpc1'⟩ := send_step_p0 hf' hc' hu' hpc'0
      obtain ⟨es'', v', hr', hinv', hpcEq', hcorr⟩ :=
        ih hinvv hinv1' (by rw [hpcval, hpc1'])
      refine ⟨some (.act 0 (some (.send 0 ⟨0, 0, 0⟩ 0 false none)) true d' cell' w' false) :: es'', v',
        ReachesBy.cons _ hstep1' hr', hinv', hpcEq', ?_⟩
      have hseg' : emitted CEv.emit
          (some (.act 0 (some (.send 0 ⟨0, 0, 0⟩ 0 false none)) true d' cell' w' false) :: es'') =
          CEv.emit (some (.act 0 (some (.send 0 ⟨0, 0, 0⟩ 0 false none)) true d' cell' w' false)) ++
            emitted CEv.emit es'' := by
        simp only [emitted, List.flatMap_cons]
      rw [hseg, hseg']
      apply CorrSteps.append _ hcorr
      simp only [CEv.emit, Option.toList_some]
      exact CorrSteps.keep (Or.inl rfl)
        (CorrSteps.keep (Or.inr (Or.inl ⟨0, d, d', false, rfl, rfl⟩))
          (CorrSteps.keep (Or.inr (Or.inr ⟨0, cell, w, cell', w', rfl, rfl⟩)) CorrSteps.nil))
    · have hpcval : (v0.ctl 0).pc = 4 := act_const_pc_p0 hf hc hu hpcC hstep
      have hpc'C : (u'.ctl 0).pc = 3 := by
        rw [← hpcEq]
        exact hpcC
      obtain ⟨d', cell', w', v1', hstep1', hinv1', hpc1'⟩ := const_step_p0 hf' hc' hu' hpc'C
      obtain ⟨es'', v', hr', hinv', hpcEq', hcorr⟩ :=
        ih hinvv hinv1' (by rw [hpcval, hpc1'])
      refine ⟨some (.act 0 none false d' cell' w' false) :: es'', v',
        ReachesBy.cons _ hstep1' hr', hinv', hpcEq', ?_⟩
      have hseg' : emitted CEv.emit (some (.act 0 none false d' cell' w' false) :: es'') =
          CEv.emit (some (.act 0 none false d' cell' w' false)) ++ emitted CEv.emit es'' := by
        simp only [emitted, List.flatMap_cons]
      rw [hseg, hseg']
      apply CorrSteps.append _ hcorr
      simp only [CEv.emit, Option.toList_none, List.nil_append]
      exact CorrSteps.keep (Or.inr (Or.inl ⟨0, d, d', false, rfl, rfl⟩))
        (CorrSteps.keep (Or.inr (Or.inr ⟨0, cell, w, cell', w', rfl, rfl⟩)) CorrSteps.nil)
    · have hpcval : (v0.ctl 0).pc = 3 := act_jump_pc_p0 hf hc hu hpc1 hstep
      have hpc'1 : (u'.ctl 0).pc = 5 := by
        rw [← hpcEq]
        exact hpc1
      obtain ⟨d', cell', w', v1', hstep1', hinv1', hpc1'⟩ := jump_step_p0 hf' hc' hu' hpc'1
      obtain ⟨es'', v', hr', hinv', hpcEq', hcorr⟩ :=
        ih hinvv hinv1' (by rw [hpcval, hpc1'])
      refine ⟨some (.act 0 none false d' cell' w' false) :: es'', v',
        ReachesBy.cons _ hstep1' hr', hinv', hpcEq', ?_⟩
      have hseg' : emitted CEv.emit (some (.act 0 none false d' cell' w' false) :: es'') =
          CEv.emit (some (.act 0 none false d' cell' w' false)) ++ emitted CEv.emit es'' := by
        simp only [emitted, List.flatMap_cons]
      rw [hseg, hseg']
      apply CorrSteps.append _ hcorr
      simp only [CEv.emit, Option.toList_none, List.nil_append]
      exact CorrSteps.keep (Or.inr (Or.inl ⟨0, d, d', false, rfl, rfl⟩))
        (CorrSteps.keep (Or.inr (Or.inr ⟨0, cell, w, cell', w', rfl, rfl⟩)) CorrSteps.nil)
    · have hout' : OutsideStep (M0.decl p0) h' h'.confined h'.faults h'.crashes u'.ref
          (.recv 0 m) :=
        ⟨p0_started_zero hu', by rw [hlab]; exact (p0_declAt.2.1 m.qid).symm, hpay⟩
      obtain ⟨v1', hstep1'⟩ : ∃ v', CStep (M0.code p0) (M0.decl p0) h' u'
          (some (.env (.recv 0 m))) v' :=
        ⟨_, CStep.env hout'⟩
      have hinv1' : P0Inv v1' := (cstep_p0_class hf' hc' hu' hstep1').1
      have hpcEq1 : (v0.ctl 0).pc = (v1'.ctl 0).pc := by
        have hp1 := pc_preserved_p0 hf hc hu hstep (fun _ _ _ _ _ _ heq => by cases heq)
          (fun heq => by cases heq)
        have hp1' := pc_preserved_p0 hf' hc' hu' hstep1' (fun _ _ _ _ _ _ heq => by cases heq)
          (fun heq => by cases heq)
        rw [hp1, hp1', hpcEq]
      obtain ⟨es'', v', hr', hinv', hpcEq', hcorr⟩ := ih hinvv hinv1' hpcEq1
      refine ⟨some (.env (.recv 0 m)) :: es'', v', ReachesBy.cons _ hstep1' hr', hinv', hpcEq', ?_⟩
      have hseg' : emitted CEv.emit (some (.env (.recv 0 m)) :: es'') =
          CEv.emit (some (.env (.recv 0 m))) ++ emitted CEv.emit es'' := by
        simp only [emitted, List.flatMap_cons]
      rw [hseg, hseg']
      apply CorrSteps.append _ hcorr
      simp only [CEv.emit]
      exact CorrSteps.keep (Or.inl rfl) CorrSteps.nil
    · have hcrashh : h.crashes = true := by
        cases hstep with
        | env hout => exact hout
      have hout' : OutsideStep (M0.decl p0) h' h'.confined h'.faults h'.crashes u'.ref .crash :=
        by rw [← hcrashEq]; exact hcrashh
      obtain ⟨v1', hstep1'⟩ : ∃ v', CStep (M0.code p0) (M0.decl p0) h' u'
          (some (.env .crash)) v' :=
        ⟨_, CStep.env hout'⟩
      have hinv1' : P0Inv v1' := (cstep_p0_class hf' hc' hu' hstep1').1
      have hpc1 : (v0.ctl 0).pc = 3 := by
        cases hstep with
        | env _ =>
          simp only [afterOutside, Ctl.init, p0_code_entry]
      have hpc1' : (v1'.ctl 0).pc = 3 := by
        cases hstep1' with
        | env _ =>
          simp only [afterOutside, Ctl.init, p0_code_entry]
      obtain ⟨es'', v', hr', hinv', hpcEq', hcorr⟩ :=
        ih hinvv hinv1' (by rw [hpc1, hpc1'])
      refine ⟨some (.env .crash) :: es'', v', ReachesBy.cons _ hstep1' hr', hinv', hpcEq', ?_⟩
      have hseg' : emitted CEv.emit (some (.env .crash) :: es'') =
          CEv.emit (some (.env .crash)) ++ emitted CEv.emit es'' := by
        simp only [emitted, List.flatMap_cons]
      rw [hseg, hseg']
      apply CorrSteps.append _ hcorr
      simp only [CEv.emit]
      exact CorrSteps.keep (Or.inl rfl) CorrSteps.nil
    · have hpcEq1 : (v0.ctl 0).pc = (u'.ctl 0).pc := by
        have hp1 := pc_preserved_p0 hf hc hu hstep (fun _ _ _ _ _ _ heq => by cases heq)
          (fun heq => by cases heq)
        rw [hp1, hpcEq]
      obtain ⟨es'', v', hr', hinv', hpcEq', hcorr⟩ := ih hinvv hu' hpcEq1
      refine ⟨es'', v', hr', hinv', hpcEq', ?_⟩
      rw [hseg]
      simp only [CEv.emit]
      exact CorrSteps.append (CorrSteps.drop (Or.inr (Or.inr ⟨l, rfl⟩)) CorrSteps.nil) hcorr
    · have hpcEq1 : (v0.ctl 0).pc = (u'.ctl 0).pc := by
        have hp1 := pc_preserved_p0 hf hc hu hstep (fun _ _ _ _ _ _ heq => by cases heq)
          (fun heq => by cases heq)
        rw [hp1, hpcEq]
      obtain ⟨es'', v', hr', hinv', hpcEq', hcorr⟩ := ih hinvv hu' hpcEq1
      refine ⟨es'', v', hr', hinv', hpcEq', ?_⟩
      rw [hseg]
      simp only [CEv.emit]
      exact CorrSteps.append
        (CorrSteps.drop (Or.inl ⟨pc, n, cell, w, sc, ds, rfl⟩) CorrSteps.nil) hcorr
    · have hpcEq1 : (v0.ctl 0).pc = (u'.ctl 0).pc := by
        have hp1 := pc_preserved_p0 hf hc hu hstep (fun _ _ _ _ _ _ heq => by cases heq)
          (fun heq => by cases heq)
        rw [hp1, hpcEq]
      obtain ⟨es'', v', hr', hinv', hpcEq', hcorr⟩ := ih hinvv hu' hpcEq1
      refine ⟨es'', v', hr', hinv', hpcEq', ?_⟩
      rw [hseg]
      simp only [CEv.emit]
      exact CorrSteps.append
        (CorrSteps.drop (Or.inr (Or.inl ⟨cell, w, rfl⟩)) CorrSteps.nil) hcorr

/-- Portability over A for `p0`: every run of A under a hardware choice satisfying the rows
    of `p0` replays under every other such choice agreeing on crashes (and on the remaining
    rows of the conjunct, which `p0` does not read: its code holds no clock, hash, keyed
    operation or allocation), with the same threads untimed. -/
theorem k3_portableA {h h' : Hw} (hrows : M0.rowsHold p0 h) (hrows' : M0.rowsHold p0 h')
    (_hconf : h.confined = h'.confined) (_hhash : h.hash = h'.hash) (_hmac : h.mac = h'.mac)
    (_hkey : h.keyOf = h'.keyOf) (_hfaults : h.faults = h'.faults)
    (_hcpu : h.cpuFaults = h'.cpuFaults) (hcrashEq : h.crashes = h'.crashes)
    (_hpage : h.pageWords = h'.pageWords) (_hclock : Code.ClockFree (M0.code p0)) :
    ∀ x, M0.execsA p0 h x → ∃ y, M0.execsA p0 h' y ∧ SameThreads Ev.untimed x y := by
  obtain ⟨hf, hc⟩ := p0_rowsHold_faultfree hrows
  obtain ⟨hf', hc'⟩ := p0_rowsHold_faultfree hrows'
  intro x hx
  obtain ⟨es, u, hr, hxeq⟩ := hx
  obtain ⟨es', u', hr', -, -, hcorr⟩ :=
    replay_p0 hf hc hf' hc' hcrashEq hr p0Inv_init p0Inv_init rfl
  refine ⟨Execution.ofList (AB.readRun (M0.start p0) [] (emitted CEv.emit es'))
    (M0.initDom p0) (durableOfText p0), ⟨es', u', hr', rfl⟩, ?_⟩
  intro c es0
  rw [hxeq, threadIs_ofList_iff, threadIs_ofList_iff,
    threadSurv_corr hcorr (M0.start p0) (M0.start p0) c (a_class_p0 hrows hr).2.2
      (a_class_p0 hrows' hr').2.2]

end Gabbro.Core.Goal
